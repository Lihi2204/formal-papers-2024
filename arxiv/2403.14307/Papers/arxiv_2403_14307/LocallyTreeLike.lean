module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14307.KRegularExistence

/-!
# Two-Switch Bounds and Locally Tree-Like Property of Random `k`-Regular Graphs

Establishes 2-switch double-counting inclusion bounds on $\mathbf{k}$-regular graphs containing
given edge sets, characterizes non-tree closed balls via lassos, and proves that closed vertex
and edge balls of fixed radius $t$ are trees with probability tending to $1$.

## Main declarations
- Two-switch bounds: `kRegularGraphsContaining`, `card_kRegularGraphsContaining_insert_le`,
  `kMax`, `card_kRegularGraphsContaining_le`.
- Locally tree-like property: `lassoEdges`, `card_lassoEdges`,
  `exists_lasso_of_not_ballGraph_isTree`, `prob_not_ballGraph_isTree_le`,
  `tendsto_prob_ball_isTree`, `prob_not_edgeBallGraph_isTree_le`, `tendsto_prob_edgeBall_isTree`.

## Source correspondence
In `Draft2.tex` (`arXiv:2403.14307v1`):
- Section 4 (`Draft2.tex:1077-1105`, `1154-1164`): locally tree-like
  convergence of closed vertex balls and edge-conditioned closed edge balls.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix Set SimpleGraph
open scoped ENNReal Topology

/-! ### 1. Two-Switch Double-Counting Bounds -/

section TwoSwitch

variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}

/-- Finite set of all $\mathbf{k}$-regular simple graphs on `VertexSet α N` containing every
edge in `S`. -/
noncomputable def kRegularGraphsContaining (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ) (N : ℕ)
    (S : Finset (Sym2 (VertexSet α N))) : Finset (SimpleGraph (VertexSet α N)) := by
  classical exact (kRegularGraphs k α N).filter fun G ↦ ∀ e ∈ S, e ∈ G.edgeSet
@[simp] theorem mem_kRegularGraphsContaining {S : Finset (Sym2 (VertexSet α N))}
    {G : SimpleGraph (VertexSet α N)} :
    G ∈ kRegularGraphsContaining k α N S ↔ IsKRegularGraph k α N G ∧ ∀ e ∈ S, e ∈ G.edgeSet := by
  classical simp [kRegularGraphsContaining]
@[simp] theorem kRegularGraphsContaining_empty (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ)
    (N : ℕ) : kRegularGraphsContaining k α N ∅ = kRegularGraphs k α N := by ext G; simp
@[simp] theorem kRegularGraphsContaining_singleton (k : Matrix (Fin n) (Fin n) ℕ) (α : Fin n → ℚ)
    (N : ℕ) (u v : VertexSet α N) :
    kRegularGraphsContaining k α N {s(u, v)} = kRegularGraphsWithEdge k α N u v := by
  ext G; simp [SimpleGraph.mem_edgeSet]

private def twoSwitch {V : Type*} (G : SimpleGraph V) (u v x y : V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(x, y)}) ∪ {s(u, y), s(x, v)})

private lemma edgeSet_twoSwitch {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (huy : u ≠ y) (hxv : x ≠ v) :
    (twoSwitch G u v x y).edgeSet = (G.edgeSet \ {s(u, v), s(x, y)}) ∪ {s(u, y), s(x, v)} := by
  rw [twoSwitch, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro e (⟨heG, _⟩ | rfl | rfl) hdiag
  · exact G.not_isDiag_of_mem_edgeSet heG hdiag
  · exact huy (Sym2.mk_isDiag_iff.mp hdiag)
  · exact hxv (Sym2.mk_isDiag_iff.mp hdiag)

private lemma twoSwitch_adj_iff {V : Type*} {G : SimpleGraph V} {u v x y p q : V}
    (huy : u ≠ y) (hxv : x ≠ v) :
    (twoSwitch G u v x y).Adj p q ↔
      (G.Adj p q ∧ s(p, q) ≠ s(u, v) ∧ s(p, q) ≠ s(x, y)) ∨
        s(p, q) = s(u, y) ∨ s(p, q) = s(x, v) := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_twoSwitch huy hxv]
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    SimpleGraph.mem_edgeSet]

private lemma twoSwitch_inv {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (huv : G.Adj u v) (hxy : G.Adj x y) (huy : ¬ G.Adj u y) (hvx : ¬ G.Adj v x)
    (huy_ne : u ≠ y) (hxv_ne : x ≠ v) :
    twoSwitch (twoSwitch G u v x y) u y x v = G := by
  apply SimpleGraph.edgeSet_inj.mp
  rw [edgeSet_twoSwitch (G.ne_of_adj huv) (G.ne_of_adj hxy), edgeSet_twoSwitch huy_ne hxv_ne]
  ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro (⟨⟨heG, _, _⟩ | rfl | rfl, h1, h2⟩ | rfl | rfl)
    · exact heG
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact huv
    · exact hxy
  · intro heG
    by_cases h1 : e = s(u, v)
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : e = s(x, y)
      · exact Or.inr (Or.inr h2)
      · refine Or.inl ⟨Or.inl ⟨heG, h1, h2⟩, fun h ↦ huy ?_, fun h ↦ hvx ?_⟩
        · rw [← SimpleGraph.mem_edgeSet, ← h]; exact heG
        · rw [← SimpleGraph.mem_edgeSet, Sym2.eq_swap, ← h]; exact heG

private lemma sym2_eq_left {V : Type*} {a b z : V} : s(a, z) = s(a, b) ↔ z = b := by
  rw [Sym2.eq_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl, fun h ↦ Or.inl ⟨rfl, h⟩⟩

private lemma sym2_eq_false {V : Type*} {w a b : V} (z : V) (ha : w ≠ a) (hb : w ≠ b) :
    (s(w, z) = s(a, b)) = False := eq_false <| by
  rw [Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
  · exact ha rfl
  · exact hb rfl

private lemma card_class_neighbors_replace {G G' : SimpleGraph (VertexSet α N)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {w p q : VertexSet α N}
    (hp : G.Adj w p) (hq : ¬ G.Adj w q) (hpq : p.1 = q.1)
    (hiff : ∀ z, G'.Adj w z ↔ (G.Adj w z ∧ z ≠ p) ∨ z = q) (c : Fin n) :
    (Finset.univ.filter fun z : VertexSet α N ↦ z.1 = c ∧ G'.Adj w z).card =
      (Finset.univ.filter fun z : VertexSet α N ↦ z.1 = c ∧ G.Adj w z).card := by
  classical
  let N_old := Finset.univ.filter fun z : VertexSet α N ↦ z.1 = c ∧ G.Adj w z
  let N_new := Finset.univ.filter fun z : VertexSet α N ↦ z.1 = c ∧ G'.Adj w z
  by_cases hc : p.1 = c
  · have hp' : p ∈ N_old := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hp⟩
    have hq' : q ∉ N_old.erase p := fun h ↦
      hq (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2.2
    change N_new.card = N_old.card
    rw [show N_new = insert q (N_old.erase p) by
        ext z; simp only [N_new, N_old, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase, hiff]
        exact ⟨fun ⟨hz, h⟩ ↦ h.elim (fun ⟨hadj, hzp⟩ ↦ Or.inr ⟨hzp, hz, hadj⟩) Or.inl,
          fun h ↦ h.elim (fun hzq ↦ ⟨hzq ▸ hpq.symm.trans hc, Or.inr hzq⟩)
            (fun ⟨hzp, hz, hadj⟩ ↦ ⟨hz, Or.inl ⟨hadj, hzp⟩⟩)⟩,
      Finset.card_insert_of_notMem hq', Finset.card_erase_of_mem hp',
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hp'⟩)]
  · congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, h.elim And.left fun hzq ↦ absurd (hpq.trans (hzq ▸ hz)) hc⟩,
      fun ⟨hz, hadj⟩ ↦ ⟨hz, Or.inl ⟨hadj, fun h ↦ hc (h ▸ hz)⟩⟩⟩

private lemma twoSwitch_isKRegular {G : SimpleGraph (VertexSet α N)} {u v x y : VertexSet α N}
    (hGreg : IsKRegularGraph k α N G) (huv : G.Adj u v) (hxy : G.Adj x y)
    (huy : ¬ G.Adj u y) (hvx : ¬ G.Adj v x) (hxa : x.1 = u.1) (hyb : y.1 = v.1)
    (hux : u ≠ x) (huy_ne : u ≠ y) (hvx_ne : v ≠ x) (hvy : v ≠ y) :
    IsKRegularGraph k α N (twoSwitch G u v x y) := by
  classical
  have hxv_ne : x ≠ v := Ne.symm hvx_ne
  rw [isKRegularGraph_iff_card] at hGreg ⊢; intro w c; rw [← hGreg w c]
  by_cases hwu : w = u
  · rcases hwu.symm with rfl; refine card_class_neighbors_replace huv huy hyb.symm (fun z ↦ ?_) c
    rw [twoSwitch_adj_iff huy_ne hxv_ne]
    simp only [ne_eq, sym2_eq_left, sym2_eq_false z hux huy_ne,
      sym2_eq_false z hux (G.ne_of_adj huv), not_false_eq_true, and_true, or_false]
  · by_cases hwv : w = v
    · rcases hwv.symm with rfl
      refine card_class_neighbors_replace huv.symm hvx hxa.symm (fun z ↦ ?_) c
      rw [twoSwitch_adj_iff huy_ne hxv_ne, Sym2.eq_swap (a := u) (b := v),
        Sym2.eq_swap (a := x) (b := v)]
      simp only [ne_eq, sym2_eq_left, sym2_eq_false z hvx_ne hvy,
        sym2_eq_false z (G.ne_of_adj huv).symm hvy, not_false_eq_true, and_true, false_or]
    · by_cases hwx : w = x
      · rcases hwx.symm with rfl
        refine card_class_neighbors_replace hxy (fun h ↦ hvx h.symm) hyb (fun z ↦ ?_) c
        rw [twoSwitch_adj_iff huy_ne hxv_ne]
        simp only [ne_eq, sym2_eq_left, sym2_eq_false z hux.symm hxv_ne,
          sym2_eq_false z hux.symm (G.ne_of_adj hxy), not_false_eq_true, true_and, false_or]
      · by_cases hwy : w = y
        · rcases hwy.symm with rfl
          refine card_class_neighbors_replace hxy.symm (fun h ↦ huy h.symm) hxa (fun z ↦ ?_) c
          rw [twoSwitch_adj_iff huy_ne hxv_ne, Sym2.eq_swap (a := x) (b := y),
            Sym2.eq_swap (a := u) (b := y)]
          simp only [ne_eq, sym2_eq_left, sym2_eq_false z huy_ne.symm hvy.symm,
            sym2_eq_false z (G.ne_of_adj hxy).symm hvy.symm, not_false_eq_true, true_and, or_false]
        · congr 1; ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoSwitch_adj_iff huy_ne hxv_ne,
            ne_eq, sym2_eq_false z hwu hwv, sym2_eq_false z hwx hwy, sym2_eq_false z hwu hwy,
            sym2_eq_false z hwx hwv, not_false_eq_true, and_true, or_false]

private lemma card_adj_pairs_filter_left {G : SimpleGraph (VertexSet α N)} [DecidableRel G.Adj]
    (hG : IsKRegularGraph k α N G) (T : Finset (VertexSet α N)) (a b : Fin n) :
    (Finset.univ.filter fun p : VertexSet α N × VertexSet α N ↦
      p.1.1 = a ∧ p.2.1 = b ∧ G.Adj p.1 p.2 ∧ p.1 ∈ T).card ≤ T.card * k a b := by
  have hsub : (Finset.univ.filter fun p : VertexSet α N × VertexSet α N ↦
      p.1.1 = a ∧ p.2.1 = b ∧ G.Adj p.1 p.2 ∧ p.1 ∈ T) ⊆
      (T.filter fun x ↦ x.1 = a).biUnion fun x ↦
        (Finset.univ.filter fun y : VertexSet α N ↦ y.1 = b ∧ G.Adj x y).image (x, ·) := by
    intro ⟨x, y⟩ hp; obtain ⟨_, hx, hy, hadj, hxT⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hxT, hx⟩,
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hadj⟩, rfl⟩⟩
  refine ((Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
    Finset.sum_le_sum fun x hx ↦ Finset.card_image_le.trans_eq
      (by rw [isKRegularGraph_iff_card.mp hG x b, (Finset.mem_filter.mp hx).2])).trans ?_
  rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

private lemma card_adj_pairs_filter_right {G : SimpleGraph (VertexSet α N)} [DecidableRel G.Adj]
    (hG : IsKRegularGraph k α N G) (T : Finset (VertexSet α N)) (a b : Fin n) :
    (Finset.univ.filter fun p : VertexSet α N × VertexSet α N ↦
      p.1.1 = a ∧ p.2.1 = b ∧ G.Adj p.1 p.2 ∧ p.2 ∈ T).card ≤ T.card * k b a := by
  refine (Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by obtain ⟨_, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hp
                   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, h3.symm, h4⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun p hp ↦ by obtain ⟨_, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hp
                   exact ⟨(p.2, p.1), Finset.mem_filter.mpr
                     ⟨Finset.mem_univ _, h2, h1, h3.symm, h4⟩, rfl⟩)
    ).trans_le (card_adj_pairs_filter_left hG T b a)

/-- Single-edge 2-switch double-counting bound on the number of $\mathbf{k}$-regular graphs
containing `insert s(u, v) S`. -/
theorem card_kRegularGraphsContaining_insert_le (S : Finset (Sym2 (VertexSet α N)))
    (u v : VertexSet α N) (he : s(u, v) ∉ S) :
    (kRegularGraphsContaining k α N (insert s(u, v) S)).card *
        (classCard α N u.1 * k u.1 v.1 -
          (2 * (S.card + 1) * (k u.1 v.1 + k v.1 u.1) + 2 * k u.1 v.1 * k v.1 u.1)) ≤
      (kRegularGraphsContaining k α N S).card * (k u.1 v.1 * k v.1 u.1) := by
  classical
  set a := u.1; set b := v.1; set C := 2 * (S.card + 1) * (k a b + k b a) + 2 * k a b * k b a
  let VS : Finset (VertexSet α N) := (insert s(u, v) S).biUnion Sym2.toFinset
  have hVS_card : VS.card ≤ 2 * (S.card + 1) :=
    (Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun e _ ↦
      (show e.toFinset.card ≤ 2 by rw [Sym2.card_toFinset]; split_ifs <;> omega)).trans_eq <| by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_insert_of_notMem he]; ring
  have huVS : u ∈ VS := Finset.mem_biUnion.mpr
    ⟨s(u, v), Finset.mem_insert_self _ _, Sym2.mem_toFinset.mpr (by simp)⟩
  have hvVS : v ∈ VS := Finset.mem_biUnion.mpr
    ⟨s(u, v), Finset.mem_insert_self _ _, Sym2.mem_toFinset.mpr (by simp)⟩
  let Good : SimpleGraph (VertexSet α N) → Finset (VertexSet α N × VertexSet α N) := fun G ↦
    Finset.univ.filter fun p ↦ p.1.1 = a ∧ p.2.1 = b ∧ G.Adj p.1 p.2 ∧
      p.1 ∉ VS ∧ p.2 ∉ VS ∧ ¬ G.Adj u p.2 ∧ ¬ G.Adj v p.1
  have hGood_lb : ∀ G ∈ kRegularGraphsContaining k α N (insert s(u, v) S),
      classCard α N a * k a b - C ≤ (Good G).card := fun G hG ↦ by
    have hGreg := (mem_kRegularGraphsContaining.mp hG).1
    let fP (Q : VertexSet α N × VertexSet α N → Prop) [DecidablePred Q] :=
      Finset.univ.filter fun p : VertexSet α N × VertexSet α N ↦
        p.1.1 = a ∧ p.2.1 = b ∧ G.Adj p.1 p.2 ∧ Q p
    let Nu := Finset.univ.filter fun y : VertexSet α N ↦ y.1 = b ∧ G.Adj u y
    let Nv := Finset.univ.filter fun x : VertexSet α N ↦ x.1 = a ∧ G.Adj v x
    let B₁ := fP (·.1 ∈ VS); let B₂ := fP (·.2 ∈ VS)
    let B₃ := fP (·.2 ∈ Nu); let B₄ := fP (·.1 ∈ Nv)
    have hcov : (Finset.univ.filter fun p : VertexSet α N × VertexSet α N ↦
        p.1.1 = a ∧ p.2.1 = b ∧ G.Adj p.1 p.2) ⊆ Good G ∪ (B₁ ∪ B₂ ∪ B₃ ∪ B₄) := fun p hp ↦ by
      simp only [Good, B₁, B₂, B₃, B₄, fP, Nu, Nv, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢; tauto
    have hAll := card_adj_pairs_eq hGreg a b
    have hB₁ := (card_adj_pairs_filter_left hGreg VS a b).trans (Nat.mul_le_mul_right _ hVS_card)
    have hB₂ := (card_adj_pairs_filter_right hGreg VS a b).trans (Nat.mul_le_mul_right _ hVS_card)
    have hB₃ : B₃.card ≤ k a b * k b a := (card_adj_pairs_filter_right hGreg Nu a b).trans
      (by rw [isKRegularGraph_iff_card.mp hGreg u b])
    have hB₄ : B₄.card ≤ k b a * k a b := (card_adj_pairs_filter_left hGreg Nv a b).trans
      (by rw [isKRegularGraph_iff_card.mp hGreg v a])
    have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
    have := Finset.card_union_le (B₁ ∪ B₂) B₃; have := Finset.card_union_le B₁ B₂
    have hC : B₁.card + B₂.card + B₃.card + B₄.card ≤ C := by dsimp only [C]; nlinarith
    omega
  let Pairs := (kRegularGraphsContaining k α N (insert s(u, v) S)).sigma Good
  let Target := (kRegularGraphsContaining k α N S).sigma fun G' ↦
    (Finset.univ.filter fun x : VertexSet α N ↦ x.1 = a ∧ G'.Adj v x) ×ˢ
    (Finset.univ.filter fun y : VertexSet α N ↦ y.1 = b ∧ G'.Adj u y)
  let Φ : (Σ _ : SimpleGraph (VertexSet α N), VertexSet α N × VertexSet α N) →
      (Σ _ : SimpleGraph (VertexSet α N), VertexSet α N × VertexSet α N) :=
    fun ⟨G, p⟩ ↦ ⟨twoSwitch G u v p.1 p.2, p⟩
  have hΦ_maps : ∀ q ∈ Pairs, Φ q ∈ Target := fun ⟨G, ⟨x, y⟩⟩ hq ↦ by
    obtain ⟨hG, hxy⟩ := Finset.mem_sigma.mp hq; dsimp only at hG hxy
    obtain ⟨hGreg, hGS⟩ := mem_kRegularGraphsContaining.mp hG
    obtain ⟨_, hxa, hyb, hadjxy, hxVS, hyVS, huy, hvx⟩ := Finset.mem_filter.mp hxy
    have hux : u ≠ x := fun h ↦ hxVS (h ▸ huVS); have huy_ne : u ≠ y := fun h ↦ hyVS (h ▸ huVS)
    have hvx_ne : v ≠ x := fun h ↦ hxVS (h ▸ hvVS); have hvy : v ≠ y := fun h ↦ hyVS (h ▸ hvVS)
    have hxv_ne : x ≠ v := Ne.symm hvx_ne
    refine Finset.mem_sigma.mpr ⟨mem_kRegularGraphsContaining.mpr
      ⟨twoSwitch_isKRegular hGreg (hGS _ (Finset.mem_insert_self _ _)) hadjxy huy hvx hxa hyb
        hux huy_ne hvx_ne hvy, fun e heS ↦ ?_⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa,
          (twoSwitch_adj_iff huy_ne hxv_ne).mpr (Or.inr (Or.inr Sym2.eq_swap))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb,
          (twoSwitch_adj_iff huy_ne hxv_ne).mpr (Or.inr (Or.inl rfl))⟩⟩⟩
    rw [edgeSet_twoSwitch huy_ne hxv_ne]
    refine Or.inl ⟨hGS e (Finset.mem_insert_of_mem heS), ?_⟩
    rintro (rfl | rfl)
    · exact he heS
    · exact hxVS (Finset.mem_biUnion.mpr ⟨s(x, y), Finset.mem_insert_of_mem heS,
        Sym2.mem_toFinset.mpr (by simp)⟩)
  have hΦ_inj : Set.InjOn Φ (Pairs : Set _) := by
    rintro ⟨G₁, ⟨x₁, y₁⟩⟩ hq₁ ⟨G₂, ⟨x₂, y₂⟩⟩ hq₂ heq
    rcases Prod.mk.inj (congrArg Sigma.snd heq) with ⟨rfl, rfl⟩
    have hGeq : twoSwitch G₁ u v x₁ y₁ = twoSwitch G₂ u v x₁ y₁ := congrArg Sigma.fst heq
    obtain ⟨hG₁, hxy₁⟩ := Finset.mem_sigma.mp hq₁; obtain ⟨hG₂, hxy₂⟩ := Finset.mem_sigma.mp hq₂
    dsimp only at hG₁ hxy₁ hG₂ hxy₂
    obtain ⟨_, hGS₁⟩ := mem_kRegularGraphsContaining.mp hG₁
    obtain ⟨_, hGS₂⟩ := mem_kRegularGraphsContaining.mp hG₂
    obtain ⟨_, _, _, hadj₁, hxVS, hyVS, huy₁, hvx₁⟩ := Finset.mem_filter.mp hxy₁
    obtain ⟨_, _, _, hadj₂, _, _, huy₂, hvx₂⟩ := Finset.mem_filter.mp hxy₂
    have huy_ne : u ≠ y₁ := fun h ↦ hyVS (h ▸ huVS)
    have hxv_ne : x₁ ≠ v := fun h ↦ hxVS (h.symm ▸ hvVS)
    have hG : G₁ = G₂ := by
      rw [← twoSwitch_inv (hGS₁ _ (Finset.mem_insert_self _ _)) hadj₁ huy₁ hvx₁ huy_ne hxv_ne,
        hGeq, twoSwitch_inv (hGS₂ _ (Finset.mem_insert_self _ _)) hadj₂ huy₂ hvx₂ huy_ne hxv_ne]
    subst hG; rfl
  calc _ ≤ Pairs.card := by
        rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hGood_lb
    _ ≤ Target.card := (Finset.card_image_of_injOn hΦ_inj).symm.le.trans
        (Finset.card_le_card (Finset.image_subset_iff.mpr hΦ_maps))
    _ = _ := by
        rw [Finset.card_sigma, Finset.sum_congr rfl fun G' hG' ↦ by
          have hGreg' := (mem_kRegularGraphsContaining.mp hG').1
          rw [Finset.card_product, isKRegularGraph_iff_card.mp hGreg' v a,
            isKRegularGraph_iff_card.mp hGreg' u b, mul_comm], Finset.sum_const, smul_eq_mul]

/-- Maximum entry `kMax k = max_{a, b} k_{ab}` of the degree matrix `k`. -/
def kMax (k : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin n ↦ k p.1 p.2
theorem kMax_def (k : Matrix (Fin n) (Fin n) ℕ) :
    kMax k = Finset.univ.sup fun p : Fin n × Fin n ↦ k p.1 p.2 := rfl
theorem le_kMax (k : Matrix (Fin n) (Fin n) ℕ) (a b : Fin n) : k a b ≤ kMax k :=
  Finset.le_sup (f := fun p : Fin n × Fin n ↦ k p.1 p.2) (Finset.mem_univ (a, b))

/-- Iterated 2-switch cardinality bound for adding a disjoint edge set `T` to `S₀`, given a
uniform positive lower bound `M` on all class cardinalities. -/
theorem card_kRegularGraphsContaining_le {S₀ T : Finset (Sym2 (VertexSet α N))} {M : ℝ}
    (hdisj : Disjoint S₀ T) (hMpos : 0 < M) (hMle : ∀ a : Fin n, M ≤ (classCard α N a : ℝ))
    (hbig : ∀ a : Fin n,
      2 * (4 * (S₀.card + T.card + 1) * kMax k + 2 * (kMax k) ^ 2) ≤ classCard α N a) :
    ((kRegularGraphsContaining k α N (S₀ ∪ T)).card : ℝ) ≤
      ((kRegularGraphsContaining k α N S₀).card : ℝ) * ((2 * (kMax k : ℝ)) / M) ^ T.card := by
  classical
  have hbase_nn : 0 ≤ (2 * (kMax k : ℝ)) / M := div_nonneg (by positivity) hMpos.le
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T heT ih =>
    have hdisj' := Disjoint.mono_right (Finset.subset_insert e T) hdisj
    have hbig' : ∀ a, 2 * (4 * (S₀.card + T.card + 1) * kMax k + 2 * (kMax k) ^ 2) ≤
        classCard α N a := fun a ↦ le_trans (by
      have := Finset.card_le_card (Finset.subset_insert e T); nlinarith) (hbig a)
    have heST : e ∉ S₀ ∪ T := by
      simp [Finset.disjoint_right.mp hdisj (Finset.mem_insert_self e T), heT]
    rw [Finset.card_insert_of_notMem heT, pow_succ, ← mul_assoc,
      show S₀ ∪ insert e T = insert e (S₀ ∪ T) by ext x; simp]
    suffices hstep : ((kRegularGraphsContaining k α N (insert e (S₀ ∪ T))).card : ℝ) ≤
        ((kRegularGraphsContaining k α N (S₀ ∪ T)).card : ℝ) * ((2 * (kMax k : ℝ)) / M) by
      exact hstep.trans (mul_le_mul_of_nonneg_right (ih hdisj' hbig') hbase_nn)
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hkab : k u.1 v.1 = 0
      · rw [show kRegularGraphsContaining k α N (insert s(u, v) (S₀ ∪ T)) = ∅ from
          Finset.eq_empty_iff_forall_notMem.mpr fun G hG ↦ by
            obtain ⟨hGreg, hGS⟩ := mem_kRegularGraphsContaining.mp hG
            have hcard := isKRegularGraph_iff_card.mp hGreg u v.1; rw [hkab] at hcard
            have hpos : 0 < (Finset.univ.filter fun w : VertexSet α N ↦
                w.1 = v.1 ∧ G.Adj u w).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, rfl,
                  G.mem_edgeSet.mp (hGS _ (Finset.mem_insert_self _ _))⟩⟩
            omega,
          Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hbase_nn
      · have hkab_pos : 1 ≤ k u.1 v.1 := Nat.pos_of_ne_zero hkab
        have hST_card : (S₀ ∪ T).card ≤ S₀.card + (insert s(u, v) T).card :=
          (Finset.card_union_le S₀ T).trans
            (Nat.add_le_add_left (Finset.card_le_card (Finset.subset_insert _ _)) _)
        set C := 2 * ((S₀ ∪ T).card + 1) * (k u.1 v.1 + k v.1 u.1) + 2 * k u.1 v.1 * k v.1 u.1
        have hC_le : 2 * C ≤ classCard α N u.1 := by
          have hk1 := le_kMax k u.1 v.1; have hk2 := le_kMax k v.1 u.1
          have hprod : k u.1 v.1 * k v.1 u.1 ≤ (kMax k) ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul hk1 hk2
          have hmul : 2 * ((S₀ ∪ T).card + 1) * (k u.1 v.1 + k v.1 u.1) ≤
              4 * (S₀.card + (insert s(u, v) T).card + 1) * kMax k :=
            (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hST_card 1))
              (show k u.1 v.1 + k v.1 u.1 ≤ 2 * kMax k by omega)).trans_eq (by ring)
          exact (Nat.mul_le_mul_left 2 (show C ≤ _ by dsimp only [C]; linarith)).trans (hbig u.1)
        have hC_le_mul := hC_le.trans (Nat.le_mul_of_pos_right _ hkab_pos)
        have hmainR : ((kRegularGraphsContaining k α N (insert s(u, v) (S₀ ∪ T))).card : ℝ) *
            ((classCard α N u.1 * k u.1 v.1 - C : ℕ) : ℝ) ≤
            ((kRegularGraphsContaining k α N (S₀ ∪ T)).card : ℝ) *
              ((k u.1 v.1 : ℝ) * (k v.1 u.1 : ℝ)) := by
          exact_mod_cast card_kRegularGraphsContaining_insert_le (S₀ ∪ T) u v heST
        have hsubR : (classCard α N u.1 : ℝ) * (k u.1 v.1 : ℝ) / 2 ≤
            ((classCard α N u.1 * k u.1 v.1 - C : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul]
          have : (2 : ℝ) * (C : ℝ) ≤ (classCard α N u.1 : ℝ) * (k u.1 v.1 : ℝ) := by
            exact_mod_cast hC_le_mul
          linarith
        have h1 := (mul_le_mul_of_nonneg_left hsubR (Nat.cast_nonneg _)).trans hmainR
        have hkabR : (0 : ℝ) < (k u.1 v.1 : ℝ) := Nat.cast_pos.mpr hkab_pos
        have h2 : ((kRegularGraphsContaining k α N (insert s(u, v) (S₀ ∪ T))).card : ℝ) *
            ((classCard α N u.1 : ℝ) / 2) ≤
            ((kRegularGraphsContaining k α N (S₀ ∪ T)).card : ℝ) * (k v.1 u.1 : ℝ) := by nlinarith
        have h3 : ((kRegularGraphsContaining k α N (insert s(u, v) (S₀ ∪ T))).card : ℝ) *
            (M / 2) ≤ ((kRegularGraphsContaining k α N (S₀ ∪ T)).card : ℝ) * (kMax k : ℝ) :=
          (mul_le_mul_of_nonneg_left (by linarith [hMle u.1]) (Nat.cast_nonneg _)).trans
            (h2.trans (mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (le_kMax k v.1 u.1)) (Nat.cast_nonneg _)))
        rw [mul_div_assoc', le_div_iff₀ hMpos]; linarith

end TwoSwitch

/-! ### 2. Lasso Characterization and Locally Tree-Like Convergence -/

section LocallyTreeLike

/-- Edge set of a lasso of handle length `r` and cycle length `L` traced by `z : Fin (r + L) → V`.
-/
noncomputable def lassoEdges {V : Type*} (r L : ℕ) (z : Fin (r + L) → V) : Finset (Sym2 V) := by
  classical
  exact (Finset.univ : Finset (Fin (r + L))).image fun i ↦
    if h : i.1 + 1 < r + L then s(z i, z ⟨i.1 + 1, h⟩)
    else if hr : r < r + L then s(z i, z ⟨r, hr⟩)
    else s(z i, z i)
theorem lassoEdges_def {V : Type*} [DecidableEq V] (r L : ℕ) (z : Fin (r + L) → V) :
    lassoEdges r L z = (Finset.univ : Finset (Fin (r + L))).image fun i ↦
      if h : i.1 + 1 < r + L then s(z i, z ⟨i.1 + 1, h⟩)
      else if hr : r < r + L then s(z i, z ⟨r, hr⟩)
      else s(z i, z i) := by classical ext e; simp [lassoEdges]

/-- An injective lasso with cycle length `L ≥ 3` contains exactly `r + L` distinct edges. -/
theorem card_lassoEdges {V : Type*} {r L : ℕ} (hL : 3 ≤ L) {z : Fin (r + L) → V}
    (hz : Function.Injective z) : (lassoEdges r L z).card = r + L := by
  classical
  rw [lassoEdges_def, Finset.card_image_of_injective]
  · simp
  · intro i j hij; have hr : r < r + L := by omega
    by_cases hi : i.1 + 1 < r + L <;> by_cases hj : j.1 + 1 < r + L
    · simp only [hi, hj, ↓reduceDIte, Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hz h1
      · have a1 := Fin.ext_iff.mp (hz h1); have a2 := Fin.ext_iff.mp (hz h2); dsimp at a1 a2; omega
    · simp only [hi, hj, hr, ↓reduceDIte, Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have a1 := Fin.ext_iff.mp (hz h1); omega
      · have a1 := Fin.ext_iff.mp (hz h1); have a2 := Fin.ext_iff.mp (hz h2); dsimp at a1 a2; omega
    · simp only [hi, hj, hr, ↓reduceDIte, Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have a1 := Fin.ext_iff.mp (hz h1); omega
      · have a1 := Fin.ext_iff.mp (hz h1); have a2 := Fin.ext_iff.mp (hz h2); dsimp at a1 a2; omega
    · exact Fin.ext (by omega)

private lemma mem_lassoEdges_endpoint {V : Type*} {r L : ℕ} (hL : 3 ≤ L) {z : Fin (r + L) → V}
    (hz : Function.Injective z) {u v : V} (hu : z ⟨0, by omega⟩ = u)
    (hmem : s(u, v) ∈ lassoEdges r L z) :
    z ⟨1, by omega⟩ = v ∨ z ⟨r + L - 1, by omega⟩ = v := by
  classical
  rw [lassoEdges_def, Finset.mem_image] at hmem; rcases hmem with ⟨i, _, hi⟩
  have hr : r < r + L := by omega
  by_cases h : i.1 + 1 < r + L
  · simp only [h, ↓reduceDIte, ← hu, Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨_, h2⟩
    · have hi0 : i.1 = 0 := by simpa using Fin.ext_iff.mp (hz h1)
      left; rwa [← show (⟨i.1 + 1, h⟩ : Fin (r + L)) = ⟨1, by omega⟩ from
        Fin.ext (show i.1 + 1 = 1 by omega)]
    · have : i.1 + 1 = 0 := by simpa using Fin.ext_iff.mp (hz h2)
      omega
  · simp only [h, hr, ↓reduceDIte, ← hu, Sym2.eq_iff] at hi
    rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : i.1 = 0 := by simpa using Fin.ext_iff.mp (hz h1)
      omega
    · right; rwa [← show i = ⟨r + L - 1, by omega⟩ from Fin.ext (show i.1 = r + L - 1 by omega)]

private lemma exists_adj_of_walk_pos {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk v u) (hp : 0 < p.length) :
    ∃ (y : V) (q : G.Walk y u), G.Adj v y ∧ q.length + 1 = p.length := by
  cases p with
  | nil => exact absurd hp (lt_irrefl 0)
  | cons hadj q => exact ⟨_, q, hadj, rfl⟩

private lemma ballVerts_reachable {V : Type*} [Fintype V] {G : SimpleGraph V} {u : V} {R : ℕ}
    (w : ballVerts G u R) : G.Reachable u w.1 :=
  G.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) (mem_ballVerts.mp w.2))

private lemma ballVerts_dist_le {V : Type*} [Fintype V] {G : SimpleGraph V} {u : V} {R : ℕ}
    (w : ballVerts G u R) : G.dist u w.1 ≤ R := by
  have hle := mem_ballVerts.mp w.2; rw [← (ballVerts_reachable w).coe_dist_eq_edist] at hle
  exact Nat.cast_le.mp hle

private lemma exists_bfs_parent_and_nontree_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {R : ℕ} (hnot : ¬ (ballGraph G u R).IsTree) :
    ∃ (par : ballVerts G u R → ballVerts G u R) (x y : ballVerts G u R),
      (∀ w, w ≠ ⟨u, self_mem_ballVerts G u R⟩ →
        G.Adj (par w).1 w.1 ∧ G.dist u (par w).1 + 1 = G.dist u w.1) ∧
      G.Adj x.1 y.1 ∧
      ¬ ((x ≠ ⟨u, self_mem_ballVerts G u R⟩ ∧ par x = y) ∨
          (y ≠ ⟨u, self_mem_ballVerts G u R⟩ ∧ par y = x)) := by
  classical
  let u₀ : ballVerts G u R := ⟨u, self_mem_ballVerts G u R⟩
  have hex_par : ∀ w : ballVerts G u R, w ≠ u₀ →
      ∃ y : ballVerts G u R, G.Adj y.1 w.1 ∧ G.dist u y.1 + 1 = G.dist u w.1 := fun w hne ↦ by
    have hpos := (ballVerts_reachable w).pos_dist_of_ne (fun h ↦ hne (Subtype.ext h.symm))
    obtain ⟨p, hp⟩ := (ballVerts_reachable w).exists_walk_length_eq_dist
    obtain ⟨y, q, hadj, hqlen⟩ :=
      exists_adj_of_walk_pos p.reverse (by rw [Walk.length_reverse, hp]; exact hpos)
    rw [Walk.length_reverse, hp] at hqlen
    have hy_edist : G.edist u y ≤ R := (G.edist_le q.reverse).trans <| by
      rw [Walk.length_reverse]; exact Nat.cast_le.mpr (by have := ballVerts_dist_le w; omega)
    let y' : ballVerts G u R := ⟨y, mem_ballVerts.mpr hy_edist⟩
    have hy_le : G.dist u y ≤ q.length := by simpa [Walk.length_reverse] using G.dist_le q.reverse
    have hw_le : G.dist u w.1 ≤ G.dist u y + 1 := by
      have htri : G.edist u w.1 ≤ G.edist u y + G.edist y w.1 := G.edist_triangle
      rw [← (ballVerts_reachable w).coe_dist_eq_edist, ← (ballVerts_reachable y').coe_dist_eq_edist,
        G.edist_eq_one_iff_adj.mpr hadj.symm] at htri
      exact Nat.cast_le.mp (by simpa [Nat.cast_add] using htri)
    exact ⟨y', hadj.symm, show G.dist u y + 1 = G.dist u w.1 by omega⟩
  let par : ballVerts G u R → ballVerts G u R := fun w ↦
    if hw : w = u₀ then u₀ else (hex_par w hw).choose
  have hpar : ∀ w, w ≠ u₀ → G.Adj (par w).1 w.1 ∧ G.dist u (par w).1 + 1 = G.dist u w.1 :=
    fun w hw ↦ by simp only [par, hw, ↓reduceDIte]; exact (hex_par w hw).choose_spec
  let T : SimpleGraph (ballVerts G u R) :=
    { Adj := fun x y ↦ (x ≠ u₀ ∧ par x = y) ∨ (y ≠ u₀ ∧ par y = x)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
        · have := (hpar x hne).2; rw [heq] at this; omega⟩ }
  have hT_acyc : T.IsAcyclic := fun v c hc ↦ by
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset
      (fun w : ballVerts G u R ↦ G.dist u w.1) ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    have hm : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' := c.rotate m hm
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hm).mpr hc
    have hsub : ∀ z ∈ c'.support, z ∈ c.support := fun z hz ↦ by
      rcases List.eq_or_mem_of_mem_cons (List.cons_head_tail c'.support_ne_nil ▸ hz) with rfl | ht
      · rw [c'.head_support]; exact hm
      · exact List.mem_of_mem_tail ((Walk.support_rotate c m hm).perm.subset ht)
    have hpar_of_le : ∀ w, T.Adj m w → G.dist u w.1 ≤ G.dist u m.1 → par m = w := fun w h hle ↦ by
      rcases h with ⟨_, heq⟩ | ⟨hw, heq⟩
      · exact heq
      · have := (hpar w hw).2; rw [heq] at this; omega
    have h1 := hpar_of_le c'.snd (c'.adj_snd hc'.not_nil)
      (hm_max _ (List.mem_toFinset.mpr (hsub _ (Walk.getVert_mem_support c' 1))))
    have h2 := hpar_of_le c'.penultimate (c'.adj_penultimate hc'.not_nil).symm
      (hm_max _ (List.mem_toFinset.mpr (hsub _ (Walk.getVert_mem_support c' (c'.length - 1)))))
    exact hc'.snd_ne_penultimate (h1.symm.trans h2)
  have hnot_le : ¬ ballGraph G u R ≤ T := fun hle ↦
    hnot ⟨ballGraph_connected G u R, hT_acyc.anti hle⟩
  have hex : ∃ x y : ballVerts G u R, G.Adj x.1 y.1 ∧ ¬ T.Adj x y := by
    by_contra h; push Not at h; exact hnot_le fun x y hadj ↦ h x y hadj
  obtain ⟨x, y, hxy, hnotT⟩ := hex; exact ⟨par, x, y, hpar, hxy, hnotT⟩

/-- If the closed ball `ballGraph G u R` is not a tree, then `G` contains a lasso starting at `u`
with handle length `r ≤ R` and cycle length `3 ≤ L ≤ 2 * R + 1`. -/
theorem exists_lasso_of_not_ballGraph_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {R : ℕ} (hnot : ¬ (ballGraph G u R).IsTree) :
    ∃ r ≤ R, ∃ L, 3 ≤ L ∧ L ≤ 2 * R + 1 ∧
      ∃ z : Fin (r + L) → V, Function.Injective z ∧ (∀ h0 : 0 < r + L, z ⟨0, h0⟩ = u) ∧
        ∀ e ∈ lassoEdges r L z, e ∈ G.edgeSet := by
  classical
  let u₀ : ballVerts G u R := ⟨u, self_mem_ballVerts G u R⟩
  obtain ⟨par, x, y, hpar, hxy_adj, hxy_notT⟩ := exists_bfs_parent_and_nontree_edge hnot
  have hanc_dist : ∀ (w : ballVerts G u R) (t : ℕ), t ≤ G.dist u w.1 →
      G.dist u (par^[t] w).1 + t = G.dist u w.1 := fun w t ↦ by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; have hprev := ih (Nat.le_of_succ_le ht)
      have hne : par^[t] w ≠ u₀ := fun h ↦ by
        have : G.dist u (par^[t] w).1 = 0 := by rw [h]; exact G.dist_self
        omega
      rw [Function.iterate_succ_apply']; have := (hpar (par^[t] w) hne).2; omega
  let P (w : ballVerts G u R) (i : ℕ) : ballVerts G u R := par^[G.dist u w.1 - i] w
  have hP_dist : ∀ w i, i ≤ G.dist u w.1 → G.dist u (P w i).1 = i := fun w i hi ↦ by
    dsimp only [P]; have := hanc_dist w (G.dist u w.1 - i) (Nat.sub_le _ _); omega
  have hP0 : ∀ w, P w 0 = u₀ := fun w ↦ Subtype.ext
    ((ballVerts_reachable (P w 0)).dist_eq_zero_iff.mp (hP_dist w 0 (Nat.zero_le _))).symm
  have hP_adj : ∀ w i, i < G.dist u w.1 → G.Adj (P w i).1 (P w (i + 1)).1 := fun w i hi ↦ by
    dsimp only [P]; rw [show G.dist u w.1 - i = (G.dist u w.1 - (i + 1)) + 1 by omega,
      Function.iterate_succ_apply']
    have hprev := hanc_dist w (G.dist u w.1 - (i + 1)) (by omega)
    have hne : par^[G.dist u w.1 - (i + 1)] w ≠ u₀ := fun h ↦ by
      have : G.dist u (par^[G.dist u w.1 - (i + 1)] w).1 = 0 := by rw [h]; exact G.dist_self
      omega
    exact (hpar _ hne).1
  let a := G.dist u x.1; let b := G.dist u y.1
  have hXa : P x a = x := by simp [P, a]
  have hYb : P y b = y := by simp [P, b]
  let Mset : Finset ℕ := (Finset.Icc 0 (min a b)).filter fun i ↦ P x i = P y i
  have h0M : 0 ∈ Mset :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, (hP0 x).trans (hP0 y).symm⟩
  let r : ℕ := Mset.max' ⟨0, h0M⟩
  have hrM : r ∈ Mset := Finset.max'_mem Mset ⟨0, h0M⟩
  have hra : r ≤ a := le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hrM).1).2 (min_le_left a b)
  have hrb : r ≤ b := le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hrM).1).2 (min_le_right a b)
  have hXrYr : P x r = P y r := (Finset.mem_filter.mp hrM).2
  have hr_max : ∀ i, r < i → i ≤ a → i ≤ b → P x i ≠ P y i := fun i hri hia hib heq ↦ by
    have := Finset.le_max' Mset i
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_min hia hib⟩, heq⟩)
    omega
  let L : ℕ := (a - r) + (b - r) + 1
  have hL_ge : 3 ≤ L := by
    by_contra hlt
    by_cases h1 : a = r ∧ b = r
    · exact G.loopless.irrefl x.1 ((by rw [← hXa, ← hYb, h1.1, h1.2, hXrYr] : x = y) ▸ hxy_adj)
    · by_cases h2 : a = r + 1 ∧ b = r
      · have hxne : x ≠ u₀ := fun h ↦ by
          have : a = 0 := by dsimp only [a]; rw [h]; exact G.dist_self
          omega
        exact hxy_notT (Or.inl ⟨hxne, by
          have : P x r = par x := by dsimp only [P]; rw [show G.dist u x.1 - r = 1 by omega]; rfl
          rw [← this, hXrYr, ← h2.2, hYb]⟩)
      · have hyne : y ≠ u₀ := fun h ↦ by
          have : b = 0 := by dsimp only [b]; rw [h]; exact G.dist_self
          omega
        exact hxy_notT (Or.inr ⟨hyne, by
          have : P y r = par y := by dsimp only [P]; rw [show G.dist u y.1 - r = 1 by omega]; rfl
          rw [← this, ← hXrYr, show r = a by omega, hXa]⟩)
  have hL_le : L ≤ 2 * R + 1 := by
    have := ballVerts_dist_le x; have := ballVerts_dist_le y; dsimp only [L]; omega
  let z : Fin (r + L) → V := fun i ↦ if i.1 ≤ a then (P x i.1).1 else (P y (b - (i.1 - (a + 1)))).1
  have hz_dist : ∀ i : Fin (r + L),
      G.dist u (z i) = if i.1 ≤ a then i.1 else b - (i.1 - (a + 1)) := fun i ↦ by
    dsimp only [z]; split_ifs with h
    · exact hP_dist x i.1 h
    · exact hP_dist y _ (Nat.sub_le _ _)
  have hcross : ∀ (i j : Fin (r + L)), i.1 ≤ a → ¬ j.1 ≤ a → z i ≠ z j := fun i j hi hj hij ↦ by
    have hd := congrArg (G.dist u) hij; rw [hz_dist i, hz_dist j] at hd
    simp only [hi, hj, ↓reduceIte] at hd
    have hXY : P x i.1 = P y i.1 := Subtype.ext (by
      have := hij; simp only [z, hi, hj, ↓reduceIte] at this; rwa [← hd] at this)
    exact hr_max i.1 (by omega) hi (by omega) hXY
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    by_cases hi : i.1 ≤ a <;> by_cases hj : j.1 ≤ a
    · have hd := congrArg (G.dist u) hij; rw [hz_dist i, hz_dist j] at hd
      simp only [hi, hj, ↓reduceIte] at hd; exact Fin.ext hd
    · exact absurd hij (hcross i j hi hj)
    · exact absurd hij.symm (hcross j i hj hi)
    · have hd := congrArg (G.dist u) hij; rw [hz_dist i, hz_dist j] at hd
      simp only [hi, hj, ↓reduceIte] at hd; exact Fin.ext (by omega)
  refine ⟨r, hra.trans (ballVerts_dist_le x), L, hL_ge, hL_le, z, hz_inj,
    fun _ ↦ by simp only [z, Nat.zero_le, ↓reduceIte, hP0]; rfl, ?_⟩
  intro e he; rw [lassoEdges_def, Finset.mem_image] at he; rcases he with ⟨i, _, rfl⟩
  have hrl : r < r + L := by omega
  by_cases hi : i.1 + 1 < r + L
  · simp only [hi, ↓reduceDIte, SimpleGraph.mem_edgeSet]
    by_cases h1 : i.1 < a
    · simp only [z, h1.le, show i.1 + 1 ≤ a from h1, ↓reduceIte]; exact hP_adj x i.1 h1
    · by_cases h2 : i.1 = a
      · have hnot1 : ¬ (a + 1 ≤ a) := by omega
        simp only [z, h2, le_rfl, hnot1, ↓reduceIte, Nat.sub_self, Nat.sub_zero, hXa, hYb]
        exact hxy_adj
      · simp only [z, show ¬ (i.1 ≤ a) by omega, show ¬ (i.1 + 1 ≤ a) by omega, ↓reduceIte]
        rw [show b - (i.1 - (a + 1)) = (b - (i.1 + 1 - (a + 1))) + 1 by omega]
        exact (hP_adj y _ (by omega)).symm
  · simp only [hi, hrl, ↓reduceDIte, SimpleGraph.mem_edgeSet]
    by_cases hbr : b = r
    · have hia : i.1 = a := by omega
      have hYr : P y r = y := hbr ▸ hYb
      simp only [z, hia, le_rfl, hra, ↓reduceIte, hXa, hXrYr, hYr]; exact hxy_adj
    · have hnoti : ¬ (i.1 ≤ a) := by omega
      simp only [z, hnoti, hra, ↓reduceIte, show b - (i.1 - (a + 1)) = r + 1 by omega, hXrYr]
      exact (hP_adj y r (by omega)).symm

private lemma card_filter_eqOn_le {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (A : Finset (Fin m)) (g : Fin m → V) :
    (Finset.univ.filter fun z : Fin m → V ↦ ∀ i ∈ A, z i = g i).card ≤
      (Fintype.card V) ^ (m - A.card) := by
  classical
  let φ : (Fin m → V) → ({i : Fin m // i ∉ A} → V) := fun z j ↦ z j.1
  have hinj : Set.InjOn φ
      ((Finset.univ.filter fun z : Fin m → V ↦ ∀ i ∈ A, z i = g i) : Set _) := fun z₁ h₁ z₂ h₂ h ↦
    funext fun i ↦ if hi : i ∈ A
      then ((Finset.mem_filter.mp h₁).2 i hi).trans ((Finset.mem_filter.mp h₂).2 i hi).symm
      else congrFun h ⟨i, hi⟩
  exact (Finset.card_image_of_injOn hinj).symm.le.trans <| (Finset.card_le_univ _).trans_eq <| by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma minAlpha_pos {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    (hfeas : IsFeasibleMultiregular k α) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ a : Fin n, α₀ ≤ (α a : ℝ) := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ (fun a : Fin n ↦ (α a : ℝ))
    (Finset.univ_nonempty_iff.mpr hfeas.nonempty_fin)
  exact ⟨(α a₀ : ℝ), by exact_mod_cast hfeas.alpha_pos a₀, fun a ↦ ha₀ a (Finset.mem_univ a)⟩

private lemma uniformFinsetMeasure_toReal_compl {Ω : Type*} {S : Finset Ω} (hS : S.Nonempty)
    (P : Ω → Prop) :
    (uniformFinsetMeasure S {x | P x}).toReal =
      1 - (uniformFinsetMeasure S {x | ¬ P x}).toReal := by
  classical
  rw [uniformFinsetMeasure_apply, uniformFinsetMeasure_apply, ENNReal.toReal_div,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum : (((S.filter (· ∈ {x | P x})).card : ℝ)) +
      (((S.filter (· ∈ {x | ¬ P x})).card : ℝ)) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (p := P)
  field_simp [hSpos.ne']; linarith

private lemma uniformFinsetMeasure_toReal_le_one {Ω : Type*} {S : Finset Ω} (hS : S.Nonempty)
    (A : Set Ω) : (uniformFinsetMeasure S A).toReal ≤ 1 := by
  have _ := isProbabilityMeasure_uniformFinsetMeasure hS
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using MeasureTheory.prob_le_one)

private lemma tendsto_one_sub_div_admissible {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} (C : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ 1 - C / (N : ℝ)) (admissibleFilter k α) (nhds 1) := by
  simpa using tendsto_const_nhds.sub
    ((tendsto_const_div_atTop_nhds_zero_nat C).mono_left (admissibleFilter_le_atTop k α))

private lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι}
    {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma sum_lasso_slice_le {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {N d m : ℕ} (Zp : Finset (Fin d → VertexSet α N))
    {S₀ : Finset (Sym2 (VertexSet α N))}
    {T : (Fin d → VertexSet α N) → Finset (Sym2 (VertexSet α N))} {α₀ : ℝ}
    (hNpos : 0 < N) (hm : 1 ≤ m) (hα₀pos : 0 < α₀) (hVcard : Fintype.card (VertexSet α N) = N)
    (hMle : ∀ a : Fin n, α₀ * (N : ℝ) ≤ (classCard α N a : ℝ))
    (A : Finset (Fin d)) (g : Fin d → VertexSet α N) (hAm : d - A.card = m - 1)
    (hZfix : ∀ z ∈ Zp, ∀ i ∈ A, z i = g i)
    (hT : ∀ z ∈ Zp, Disjoint S₀ (T z) ∧ (T z).card = m ∧
      ∀ a : Fin n, 2 * (4 * (S₀.card + m + 1) * kMax k + 2 * (kMax k) ^ 2) ≤ classCard α N a) :
    ∑ z ∈ Zp, ((kRegularGraphsContaining k α N (S₀ ∪ T z)).card : ℝ) ≤
      (((2 * (kMax k : ℝ)) / α₀) ^ m / (N : ℝ)) *
        ((kRegularGraphsContaining k α N S₀).card : ℝ) := by
  classical
  set B : ℝ := (2 * (kMax k : ℝ)) / α₀
  have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hZpcard : (Zp.card : ℝ) ≤ (N : ℝ) ^ (m - 1) := by
    have hnat := (Finset.card_le_card fun z hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZfix z hz⟩).trans (card_filter_eqOn_le A g)
    rw [hVcard, hAm] at hnat; exact_mod_cast hnat
  have hterm : ∀ z ∈ Zp, ((kRegularGraphsContaining k α N (S₀ ∪ T z)).card : ℝ) ≤
      ((kRegularGraphsContaining k α N S₀).card : ℝ) * (B / (N : ℝ)) ^ m := fun z hz ↦ by
    obtain ⟨hdisj, hcard, hbig⟩ := hT z hz
    have hb := card_kRegularGraphsContaining_le hdisj (mul_pos hα₀pos hNRpos) hMle
      (fun a ↦ by rw [hcard]; exact hbig a)
    rwa [hcard, show (2 * (kMax k : ℝ)) / (α₀ * (N : ℝ)) = B / (N : ℝ) by dsimp [B]; rw [div_div]]
      at hb
  have hpow : (N : ℝ) ^ (m - 1) * (B / (N : ℝ)) ^ m = B ^ m / (N : ℝ) := by
    rw [div_pow, show (N : ℝ) ^ m = (N : ℝ) ^ (m - 1) * (N : ℝ) by
      rw [← pow_succ, show m - 1 + 1 = m by omega]]
    field_simp [hNRpos.ne', pow_ne_zero (m - 1) hNRpos.ne']
  calc _ ≤ (Zp.card : ℝ) * (((kRegularGraphsContaining k α N S₀).card : ℝ) * (B / (N : ℝ)) ^ m) :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (N : ℝ) ^ (m - 1) * (((kRegularGraphsContaining k α N S₀).card : ℝ) * (B / (N : ℝ)) ^ m) :=
        mul_le_mul_of_nonneg_right hZpcard
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
    _ = (B ^ m / (N : ℝ)) * ((kRegularGraphsContaining k α N S₀).card : ℝ) := by rw [← hpow]; ring

private lemma card_triple_biUnion_le_real {α₁ β : Type*} [DecidableEq β] {R : ℕ}
    {Z : (r L : ℕ) → Finset (Fin (r + L) → α₁)}
    {F : (r L : ℕ) → (Fin (r + L) → α₁) → Finset β} {Bad : Finset β}
    (hsub : Bad ⊆ (Finset.Icc 0 R).biUnion fun r ↦
      (Finset.Icc 3 (2 * R + 1)).biUnion fun L ↦ (Z r L).biUnion (F r L)) :
    (Bad.card : ℝ) ≤ ∑ r ∈ Finset.Icc 0 R, ∑ L ∈ Finset.Icc 3 (2 * R + 1),
      ∑ z ∈ Z r L, ((F r L z).card : ℝ) := by
  exact_mod_cast (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
    Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le.trans <|
      Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le

variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}

/-- Uniform $O(1/N)$ upper bound on the probability that the closed ball `ballGraph G u t` fails
to be a tree under `randomKRegularMeasure k α N`. -/
theorem prob_not_ballGraph_isTree_le (hfeas : IsFeasibleMultiregular k α) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in admissibleFilter k α, ∀ u : VertexSet α N,
      (randomKRegularMeasure k α N {G | ¬ (ballGraph G u t).IsTree}).toReal ≤ C / (N : ℝ) := by
  classical
  obtain ⟨α₀, hα₀pos, hα₀le⟩ := minAlpha_pos hfeas
  let B : ℝ := (2 * (kMax k : ℝ)) / α₀
  let C : ℝ := ∑ r ∈ Finset.Icc 0 t, ∑ L ∈ Finset.Icc 3 (2 * t + 1), B ^ (r + L)
  let thresh : ℕ := 2 * (4 * (3 * t + 2) * kMax k + 2 * (kMax k) ^ 2)
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  filter_upwards [eventually_admissibleFilter k α, eventually_nonempty_kRegularGraphs hfeas,
    eventually_lt_classCard hfeas thresh] with N hN hΩne hthresh u
  have hNpos : 0 < N := ((isAdmissibleN_def k α N).mp hN).1
  have hVcard := card_vertexSet hN (fun a ↦ (hfeas.alpha_pos a).le) hfeas.sum_alpha
  have hMle : ∀ a : Fin n, α₀ * (N : ℝ) ≤ (classCard α N a : ℝ) := fun a ↦ by
    rw [hN.classCard_cast_real (hfeas.alpha_pos a).le]
    exact mul_le_mul_of_nonneg_right (hα₀le a) (Nat.cast_nonneg N)
  rw [randomKRegularMeasure_def, uniformFinsetMeasure_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_le_iff₀ (Nat.cast_pos.mpr hΩne.card_pos)]
  let Bad := (kRegularGraphs k α N).filter fun G ↦ ¬ (ballGraph G u t).IsTree
  let Zall : (r L : ℕ) → Finset (Fin (r + L) → VertexSet α N) := fun r L ↦
    Finset.univ.filter fun z ↦ Function.Injective z ∧ ∀ h0 : 0 < r + L, z ⟨0, h0⟩ = u
  have hBad_sub : Bad ⊆ (Finset.Icc 0 t).biUnion fun r ↦
      (Finset.Icc 3 (2 * t + 1)).biUnion fun L ↦ (Zall r L).biUnion fun z ↦
        kRegularGraphsContaining k α N (∅ ∪ lassoEdges r L z) := fun G hG ↦ by
    obtain ⟨hGmem, hnot⟩ := Finset.mem_filter.mp hG
    obtain ⟨r, hrt, L, hL3, hLt, z, hzinj, hz0, hzedges⟩ :=
      exists_lasso_of_not_ballGraph_isTree hnot
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hrt⟩,
      Finset.mem_biUnion.mpr ⟨L, Finset.mem_Icc.mpr ⟨hL3, hLt⟩,
        Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzinj, hz0⟩, ?_⟩⟩⟩
    rw [Finset.empty_union]
    exact mem_kRegularGraphsContaining.mpr ⟨mem_kRegularGraphs.mp hGmem, hzedges⟩
  calc (Bad.card : ℝ)
      ≤ ∑ r ∈ Finset.Icc 0 t, ∑ L ∈ Finset.Icc 3 (2 * t + 1),
          ∑ z ∈ Zall r L, ((kRegularGraphsContaining k α N (∅ ∪ lassoEdges r L z)).card : ℝ) :=
        card_triple_biUnion_le_real hBad_sub
    _ ≤ ∑ r ∈ Finset.Icc 0 t, ∑ L ∈ Finset.Icc 3 (2 * t + 1),
          (B ^ (r + L) / (N : ℝ)) * ((kRegularGraphs k α N).card : ℝ) := by
        refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun L hL ↦ ?_
        have hrt := (Finset.mem_Icc.mp hr).2
        have hL3 := (Finset.mem_Icc.mp hL).1; have hLt := (Finset.mem_Icc.mp hL).2
        have hslice := sum_lasso_slice_le (Zall r L) (S₀ := ∅) (T := lassoEdges r L) (m := r + L)
          hNpos (by omega) hα₀pos hVcard hMle {⟨0, by omega⟩} (fun _ ↦ u) (by simp)
          (fun z hz i hi ↦ by
            rw [Finset.mem_singleton.mp hi]; exact (Finset.mem_filter.mp hz).2.2 _)
          fun z hz ↦ ⟨Finset.disjoint_empty_left _,
            card_lassoEdges hL3 (Finset.mem_filter.mp hz).2.1, fun a ↦ by
              have hle : r + L + 1 ≤ 3 * t + 2 := by omega
              exact (show _ ≤ thresh by
                simp only [Finset.card_empty, zero_add, thresh]; nlinarith).trans (hthresh a).le⟩
        rwa [kRegularGraphsContaining_empty] at hslice
    _ = C / (N : ℝ) * ((kRegularGraphs k α N).card : ℝ) := by
        simp only [C, Finset.sum_div, Finset.sum_mul]

/-- Closed balls `ballGraph G i t` of fixed radius `t` centered at a vertex of class `a` are trees
with probability tending to `1` along `admissibleFilter k α`. -/
theorem tendsto_prob_ball_isTree (hfeas : IsFeasibleMultiregular k α) (a : Fin n) (idx t : ℕ) :
    Filter.Tendsto
      (fun N ↦ (randomKRegularMeasure k α N
        {G | ∃ hi : idx < classCard α N a, (ballGraph G ⟨a, ⟨idx, hi⟩⟩ t).IsTree}).toReal)
      (admissibleFilter k α) (nhds 1) := by
  obtain ⟨C, _, hbound⟩ := prob_not_ballGraph_isTree_le hfeas t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_div_admissible C)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_nonempty_kRegularGraphs hfeas, eventually_lt_classCard hfeas idx,
      hbound] with N hΩne hlt hNbound
    let u : VertexSet α N := ⟨a, ⟨idx, hlt a⟩⟩
    have hset : ({G : SimpleGraph (VertexSet α N) |
        ∃ hi : idx < classCard α N a, (ballGraph G ⟨a, ⟨idx, hi⟩⟩ t).IsTree} : Set _) =
        {G | (ballGraph G u t).IsTree} := by ext G; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hlt a, h⟩⟩
    rw [hset, randomKRegularMeasure_def, uniformFinsetMeasure_toReal_compl hΩne]
    have h1 := hNbound u; rw [randomKRegularMeasure_def] at h1; linarith
  · filter_upwards [eventually_nonempty_kRegularGraphs hfeas] with N hΩne
    rw [randomKRegularMeasure_def]; exact uniformFinsetMeasure_toReal_le_one hΩne _

/-- Uniform $O(1/N)$ upper bound on the conditional probability under `randomKRegularEdgeMeasure`
that the closed edge ball `edgeBallGraph G u v t` fails to be a tree. -/
theorem prob_not_edgeBallGraph_isTree_le (hfeas : IsFeasibleMultiregular k α) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in admissibleFilter k α, ∀ u v : VertexSet α N,
      u ≠ v → k u.1 v.1 ≠ 0 →
      (randomKRegularEdgeMeasure k α N u v {G | ¬ (edgeBallGraph G u v t).IsTree}).toReal ≤
        C / (N : ℝ) := by
  classical
  obtain ⟨α₀, hα₀pos, hα₀le⟩ := minAlpha_pos hfeas
  let B : ℝ := (2 * (kMax k : ℝ)) / α₀; let R := t + 1
  let C : ℝ := ∑ r ∈ Finset.Icc 0 R, ∑ L ∈ Finset.Icc 3 (2 * R + 1),
    (B ^ (r + L) + 2 * B ^ (r + L - 1))
  let thresh : ℕ := 2 * (4 * (3 * R + 3) * kMax k + 2 * (kMax k) ^ 2)
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  filter_upwards [eventually_admissibleFilter k α, eventually_nonempty_kRegularGraphs hfeas,
    eventually_lt_classCard hfeas thresh] with N hN hΩne hthresh u v huv hk
  have hNpos : 0 < N := ((isAdmissibleN_def k α N).mp hN).1
  have hVcard := card_vertexSet hN (fun a ↦ (hfeas.alpha_pos a).le) hfeas.sum_alpha
  have hMle : ∀ a : Fin n, α₀ * (N : ℝ) ≤ (classCard α N a : ℝ) := fun a ↦ by
    rw [hN.classCard_cast_real (hfeas.alpha_pos a).le]
    exact mul_le_mul_of_nonneg_right (hα₀le a) (Nat.cast_nonneg N)
  have hΩene := nonempty_kRegularGraphsWithEdge_of_nonempty hΩne huv hk
  rw [randomKRegularEdgeMeasure_def, uniformFinsetMeasure_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_le_iff₀ (Nat.cast_pos.mpr hΩene.card_pos)]
  let Bad := (kRegularGraphsWithEdge k α N u v).filter fun G ↦ ¬ (edgeBallGraph G u v t).IsTree
  let Zall : (r L : ℕ) → Finset (Fin (r + L) → VertexSet α N) := fun r L ↦
    Finset.univ.filter fun z ↦ Function.Injective z ∧ ∀ h0 : 0 < r + L, z ⟨0, h0⟩ = u
  let S₀ : Finset (Sym2 (VertexSet α N)) := {s(u, v)}
  have hBad_sub : Bad ⊆ (Finset.Icc 0 R).biUnion fun r ↦
      (Finset.Icc 3 (2 * R + 1)).biUnion fun L ↦ (Zall r L).biUnion fun z ↦
        kRegularGraphsContaining k α N (S₀ ∪ (lassoEdges r L z).erase s(u, v)) := fun G hG ↦ by
    obtain ⟨hGmem, hnot_eb⟩ := Finset.mem_filter.mp hG
    obtain ⟨hGreg, hadjuv⟩ := mem_kRegularGraphsWithEdge.mp hGmem
    obtain ⟨r, hrR, L, hL3, hLR, z, hzinj, hz0, hzedges⟩ := exists_lasso_of_not_ballGraph_isTree
      (fun htree ↦ hnot_eb (edgeBallGraph_isTree_of_ballGraph hadjuv htree))
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hrR⟩,
      Finset.mem_biUnion.mpr ⟨L, Finset.mem_Icc.mpr ⟨hL3, hLR⟩,
        Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzinj, hz0⟩, ?_⟩⟩⟩
    rw [show S₀ ∪ (lassoEdges r L z).erase s(u, v) = insert s(u, v) (lassoEdges r L z) by
      ext e; simp [S₀], mem_kRegularGraphsContaining]
    exact ⟨hGreg, fun e he ↦ (Finset.mem_insert.mp he).elim (· ▸ hadjuv) (hzedges e)⟩
  calc (Bad.card : ℝ)
      ≤ ∑ r ∈ Finset.Icc 0 R, ∑ L ∈ Finset.Icc 3 (2 * R + 1), ∑ z ∈ Zall r L,
          ((kRegularGraphsContaining k α N (S₀ ∪ (lassoEdges r L z).erase s(u, v))).card : ℝ) :=
        card_triple_biUnion_le_real hBad_sub
    _ ≤ ∑ r ∈ Finset.Icc 0 R, ∑ L ∈ Finset.Icc 3 (2 * R + 1),
          ((B ^ (r + L) + 2 * B ^ (r + L - 1)) / (N : ℝ)) *
            ((kRegularGraphsWithEdge k α N u v).card : ℝ) := by
        refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun L hL ↦ ?_
        have hrR := (Finset.mem_Icc.mp hr).2
        have hL3 := (Finset.mem_Icc.mp hL).1; have hLR := (Finset.mem_Icc.mp hL).2
        let Z₀ := (Zall r L).filter fun z ↦ s(u, v) ∉ lassoEdges r L z
        let Z₁ := (Zall r L).filter fun z ↦ s(u, v) ∈ lassoEdges r L z ∧ z ⟨1, by omega⟩ = v
        let Z₂ := (Zall r L).filter fun z ↦
          s(u, v) ∈ lassoEdges r L z ∧ z ⟨r + L - 1, by omega⟩ = v
        have hZcov : Zall r L ⊆ Z₀ ∪ (Z₁ ∪ Z₂) := fun z hz ↦ by
          by_cases hmem : s(u, v) ∈ lassoEdges r L z
          · obtain ⟨_, hzinj, hz0⟩ := Finset.mem_filter.mp hz
            rcases mem_lassoEdges_endpoint hL3 hzinj (hz0 (by omega)) hmem with h1 | h2
            · exact Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hmem, h1⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hmem, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hmem⟩)
        let fz : (Fin (r + L) → VertexSet α N) → ℝ := fun z ↦
          ((kRegularGraphsContaining k α N (S₀ ∪ (lassoEdges r L z).erase s(u, v))).card : ℝ)
        have hnn : ∀ z, 0 ≤ fz z := fun _ ↦ Nat.cast_nonneg _
        have hsplit : ∑ z ∈ Zall r L, fz z ≤
            (∑ z ∈ Z₀, fz z) + (∑ z ∈ Z₁, fz z) + ∑ z ∈ Z₂, fz z := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hZcov (fun z _ _ ↦ hnn z)
          have h2 := sum_union_le_of_nonneg (s₁ := Z₀) (s₂ := Z₁ ∪ Z₂) hnn
          have h3 := sum_union_le_of_nonneg (s₁ := Z₁) (s₂ := Z₂) hnn; linarith
        have hS₀_le : ∑ z ∈ Z₀, fz z ≤
            (B ^ (r + L) / (N : ℝ)) * ((kRegularGraphsWithEdge k α N u v).card : ℝ) := by
          have h := sum_lasso_slice_le Z₀ (S₀ := S₀)
            (T := fun z ↦ (lassoEdges r L z).erase s(u, v)) (m := r + L) hNpos (by omega) hα₀pos
            hVcard hMle {⟨0, by omega⟩} (fun _ ↦ u) (by simp)
            (fun z hz i hi ↦ by
              rw [Finset.mem_singleton.mp hi]
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2 _)
            fun z hz ↦ by
              obtain ⟨hzall, hnot⟩ := Finset.mem_filter.mp hz
              refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _),
                by rw [Finset.erase_eq_of_notMem hnot,
                  card_lassoEdges hL3 (Finset.mem_filter.mp hzall).2.1], fun a ↦ ?_⟩
              have hle : 1 + (r + L) + 1 ≤ 3 * R + 3 := by omega
              exact (show _ ≤ thresh by
                simp only [S₀, Finset.card_singleton, thresh]; nlinarith).trans (hthresh a).le
          rwa [kRegularGraphsContaining_singleton] at h
        have hSp : ∀ (p : Fin (r + L)), p ≠ ⟨0, by omega⟩ →
            ∀ Zp : Finset (Fin (r + L) → VertexSet α N),
              (∀ z ∈ Zp, z ∈ Zall r L ∧ s(u, v) ∈ lassoEdges r L z ∧ z p = v) →
              ∑ z ∈ Zp, fz z ≤
                (B ^ (r + L - 1) / (N : ℝ)) * ((kRegularGraphsWithEdge k α N u v).card : ℝ) :=
          fun p hp Zp hZp ↦ by
            let g : Fin (r + L) → VertexSet α N := fun i ↦ if i = ⟨0, by omega⟩ then u else v
            have h := sum_lasso_slice_le Zp (S₀ := S₀)
              (T := fun z ↦ (lassoEdges r L z).erase s(u, v)) (m := r + L - 1) hNpos (by omega)
              hα₀pos hVcard hMle {⟨0, by omega⟩, p} g (by rw [Finset.card_pair hp.symm]; omega)
              (fun z hz i hi ↦ by
                obtain ⟨hzall, _, hzp⟩ := hZp z hz
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · simp only [g, ↓reduceIte]; exact (Finset.mem_filter.mp hzall).2.2 _
                · rw [Finset.mem_singleton.mp hi']; simp only [g, hp, ↓reduceIte]; exact hzp)
              fun z hz ↦ by
                obtain ⟨hzall, hmem, _⟩ := hZp z hz
                refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _),
                  by rw [Finset.card_erase_of_mem hmem,
                    card_lassoEdges hL3 (Finset.mem_filter.mp hzall).2.1], fun a ↦ ?_⟩
                have hle : 1 + (r + L - 1) + 1 ≤ 3 * R + 3 := by omega
                exact (show _ ≤ thresh by
                  simp only [S₀, Finset.card_singleton, thresh]; nlinarith).trans (hthresh a).le
            rwa [kRegularGraphsContaining_singleton] at h
        have hS₁ := hSp ⟨1, by omega⟩ (by simp [Fin.ext_iff]) Z₁
          (fun z hz ↦ by obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hz; exact ⟨h1, h2, h3⟩)
        have hS₂ := hSp ⟨r + L - 1, by omega⟩ (by simp [Fin.ext_iff]; omega) Z₂
          (fun z hz ↦ by obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hz; exact ⟨h1, h2, h3⟩)
        have hcomb : ((B ^ (r + L) + 2 * B ^ (r + L - 1)) / (N : ℝ)) *
            ((kRegularGraphsWithEdge k α N u v).card : ℝ) =
            (B ^ (r + L) / (N : ℝ)) * ((kRegularGraphsWithEdge k α N u v).card : ℝ) +
            (B ^ (r + L - 1) / (N : ℝ)) * ((kRegularGraphsWithEdge k α N u v).card : ℝ) +
            (B ^ (r + L - 1) / (N : ℝ)) * ((kRegularGraphsWithEdge k α N u v).card : ℝ) := by ring
        linarith
    _ = C / (N : ℝ) * ((kRegularGraphsWithEdge k α N u v).card : ℝ) := by
        simp only [C, Finset.sum_div, Finset.sum_mul]

/-- Edge-centered closed balls `edgeBallGraph G u v t` of fixed radius `t` are trees with
conditional probability tending to `1` under `randomKRegularEdgeMeasure` along
`admissibleFilter k α`. -/
theorem tendsto_prob_edgeBall_isTree (hfeas : IsFeasibleMultiregular k α) (e : EdgeIdx k)
    (idx₁ idx₂ : ℕ) (hne : e.1.1 = e.1.2 → idx₁ ≠ idx₂) (t : ℕ) :
    Filter.Tendsto
      (fun N ↦
        if h : idx₁ < classCard α N e.1.1 ∧ idx₂ < classCard α N e.1.2 then
          (randomKRegularEdgeMeasure k α N ⟨e.1.1, ⟨idx₁, h.1⟩⟩ ⟨e.1.2, ⟨idx₂, h.2⟩⟩
            {G | (edgeBallGraph G ⟨e.1.1, ⟨idx₁, h.1⟩⟩ ⟨e.1.2, ⟨idx₂, h.2⟩⟩ t).IsTree}).toReal
        else 0)
      (admissibleFilter k α) (nhds 1) := by
  obtain ⟨C, _, hbound⟩ := prob_not_edgeBallGraph_isTree_le hfeas t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_div_admissible C)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_nonempty_kRegularGraphs hfeas,
      eventually_lt_classCard hfeas (max idx₁ idx₂), hbound] with N hΩne hlt hNbound
    have h₁ : idx₁ < classCard α N e.1.1 := lt_of_le_of_lt (le_max_left _ _) (hlt e.1.1)
    have h₂ : idx₂ < classCard α N e.1.2 := lt_of_le_of_lt (le_max_right _ _) (hlt e.1.2)
    split_ifs with hpair
    · have huv := edgeIdx_vertex_ne hne h₁ h₂
      have hne' := nonempty_kRegularGraphsWithEdge_of_nonempty hΩne huv e.2
      rw [randomKRegularEdgeMeasure_def, uniformFinsetMeasure_toReal_compl hne']
      have h1 := hNbound ⟨e.1.1, ⟨idx₁, h₁⟩⟩ ⟨e.1.2, ⟨idx₂, h₂⟩⟩ huv e.2
      rw [randomKRegularEdgeMeasure_def] at h1; linarith
    · exact absurd ⟨h₁, h₂⟩ hpair
  · filter_upwards [eventually_nonempty_kRegularGraphs hfeas,
      eventually_lt_classCard hfeas (max idx₁ idx₂)] with N hΩne hlt
    have h₁ : idx₁ < classCard α N e.1.1 := lt_of_le_of_lt (le_max_left _ _) (hlt e.1.1)
    have h₂ : idx₂ < classCard α N e.1.2 := lt_of_le_of_lt (le_max_right _ _) (hlt e.1.2)
    split_ifs with hpair
    · rw [randomKRegularEdgeMeasure_def]
      exact uniformFinsetMeasure_toReal_le_one
        (nonempty_kRegularGraphsWithEdge_of_nonempty hΩne (edgeIdx_vertex_ne hne h₁ h₂) e.2) _
    · exact absurd ⟨h₁, h₂⟩ hpair

end LocallyTreeLike

end Papers.arxiv_2403_14307
