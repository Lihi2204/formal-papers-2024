module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Jakob Zimmermann, "Induced
   Tur\'an problem in bipartite graphs", arXiv:2401.11296, https://arxiv.org/abs/2401.11296v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11296.Preliminaries

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Tactic.Positivity
import Papers.arxiv_2401_11296.HedgehogPropositionHelpers

/-!
# Induced Hedgehogs in Dense $K_{t, t}$-Free Bipartite Graphs

This module formalizes the dense bipartite hedgehog embedding theorem of
*"Induced Turán problem in bipartite graphs"* by Maria Axenovich and Jakob Zimmermann
(`arXiv:2401.11296`, Section 3), together with a counterexample demonstrating that the hypothesis
$d \ge 2$ is necessary:

1. **Induced hedgehog existence (`2 ≤ d`)**: for integers `2 ≤ d ≤ k`, `1 ≤ t`, `1 ≤ s`, and real
   `η > 0`, there exist constants `ξ > 0`, `κ > 0`, and `n₀ > 0` such that every `K_{t, t}`-free
   bipartite graph `G ≤ completeBipartiteGraph A B` with `|B| ≥ n₀`, `|A| ≤ ξ |B|^{s / d}`,
   `|E(G)| ≥ ξ η |B|^{(d + s - 1) / d}`, and right-part degrees bounded by `κ |A|` contains a
   side-respecting induced copy (and hence an induced copy with body in `A`) of the hedgehog
   `H(k, d, s)`.
2. **Necessity of `d ≥ 2` (`d = 1` counterexample)**: at `(k, d, t, s, η) = (2, 1, 2, 2, 1 / 2)`,
   for every `ξ > 0`, `κ > 0`, and `n₀ : ℕ`, there exist `m, n : ℕ` and a `K_{2, 2}`-free bipartite
   graph `G ≤ completeBipartiteGraph (Fin m) (Fin n)` satisfying `n ≥ n₀`, `m ≤ ξ n^2`,
   `|E(G)| ≥ (ξ / 2) n^2`, and right-part degrees at most `κ m`, in which every vertex of `Fin m`
   has degree `1` and hence no induced copy of `H(2, 1, 2)` with body in `Fin m` exists.

## Main declarations

* `exists_hedgehog_sideRespectingInducedCopy_of_bipartite_dense`: existence of a
  side-respecting induced copy of `hedgehogGraph k d s` in dense `K_{t, t}`-free bipartite graphs
  for `2 ≤ d ≤ k`.
* `exists_hedgehog_inducedCopy_of_bipartite_dense`: existence of an induced copy of
  `hedgehogGraph k d s` with body in the left part for `2 ≤ d ≤ k`.
* `exists_counterexample_prop_d_eq_one`: disproof of the unamended `d = 1` case at
  `(k, d, t, s, η) = (2, 1, 2, 2, 1 / 2)`.

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 2 and Section 3:
*  (item 3): greedy exact-neighborhood embedding helper in
  `HedgehogPropositionHelpers`.
* : `exists_hedgehog_sideRespectingInducedCopy_of_bipartite_dense`,
  `exists_hedgehog_inducedCopy_of_bipartite_dense`.

## Formalization Notes

Statement discrepancy at $d = 1$ in `arXiv:2401.11296`, Proposition 1: the source
states $k, d, t, s \ge 1$ with $d \le k$, whereas the proof invokes the Hypergraph Removal Lemma
(requiring $d \ge 2$) and uses $|E(G)| / |A| \ge \eta |B|^{1 - 1 / d}$ to exceed $s - 1$. When
$d = 1$ and $s \ge 2$, $|E(G)|$ and $|A|$ both scale as $\Theta(|B|^s)$, allowing average left
degree $\le 1$: taking $m = \lfloor \xi n^2 \rfloor$ and connecting each $i \in [m]$ solely to
$i \bmod n \in [n]$ yields a $K_{2, 2}$-free bipartite graph satisfying every hypothesis at
$(k, d, t, s, \eta) = (2, 1, 2, 2, 1 / 2)$ for arbitrary $\xi, \kappa > 0$ while forbidding
$H(2, 1, 2)$ (`exists_counterexample_prop_d_eq_one`). Strengthening $d \ge 1$ to $d \ge 2$ repairs
Proposition 1 without affecting downstream results (all applications in Section 3 satisfy
$d \ge r + 2 \ge 2$).
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. Blue hypergraph `q`-clique upper and lower bounds -/

section BlueCliques

private lemma card_blue_cliqueFinsets_lt
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {k d s q : ℕ}
    (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hkq : k ≤ q) (hdq : d ≤ q)
    {ξ η C κ : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (hC : 0 < C) (hκ_pos : 0 < κ)
    (hξ_2q : 2 * (q : ℝ) / η ≤ ξ)
    (hκ_def : κ = C / (2 * ((2 * q * (q - 1).choose d * (q - 1) : ℕ) : ℝ) + 2))
    (hG : G ≤ completeBipartiteGraph A B) (hn1 : 1 ≤ Fintype.card B)
    (hE_lb : ξ * η * (Fintype.card B : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤
      (#G.edgeFinset : ℝ))
    (hdegB : ∀ b : B, (G.degree (Sum.inr b) : ℝ) ≤ κ * (Fintype.card A : ℝ))
    (hno : ¬ HasSideRespectingInducedCopy G (hedgehogGraph k d s)) :
    (#(cliqueFinsets (blueHypergraph G d s q) q) : ℝ) <
      C * ((Fintype.card A).choose q : ℝ) := by
  classical
  let ℋ_blue := blueHypergraph G d s q
  set m : ℕ := Fintype.card A
  have hq1 : 1 ≤ q := hd1.trans hdq
  have hm2q : 2 * q ≤ m := two_mul_le_card_left_of_dense hd1 hs1 hξ hη hξ_2q hG hn1 hE_lb
  have hcover : cliqueFinsets ℋ_blue q ⊆
      ((Finset.univ : Finset A).powersetCard (q - 1)).biUnion fun Q' ↦
        (Q'.powersetCard d ∩ ℋ_blue.edges).biUnion fun X₁ ↦
          (bipartiteRightNeighbors G X₁).biUnion fun b ↦
            (bipartiteLeftNeighbors G {b}).image fun a ↦ insert a Q' := by
    intro Q hQ
    obtain ⟨hQcard, hQedges⟩ := mem_cliqueFinsets.mp hQ
    have hex_pair : ∃ X₁ ∈ Q.powersetCard d, ∃ X₂ ∈ Q.powersetCard d,
        X₁ ≠ X₂ ∧ ¬ Disjoint (bipartiteRightNeighbors G X₁) (bipartiteRightNeighbors G X₂) := by
      by_contra hall; push Not at hall
      exact hno (hasSideRespectingInducedCopy_hedgehogGraph_of_disjoint_neighbors hd1 hkq hQcard
        (fun X hX ↦ (Finset.mem_filter.mp (hQedges hX)).2.1) hall)
    obtain ⟨X₁, hX₁Q, X₂, hX₂Q, hne, hndisj⟩ := hex_pair
    obtain ⟨b, hb₁, hb₂⟩ := Finset.not_disjoint_iff.mp hndisj
    obtain ⟨hX₁_sub, hX₁_c⟩ := Finset.mem_powersetCard.mp hX₁Q
    obtain ⟨hX₂_sub, hX₂_c⟩ := Finset.mem_powersetCard.mp hX₂Q
    obtain ⟨a, ha₂, ha₁⟩ := Finset.not_subset.mp fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have haQ : a ∈ Q := hX₂_sub ha₂
    let Q' : Finset A := Q.erase a
    refine Finset.mem_biUnion.mpr ⟨Q', Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem haQ, hQcard]⟩,
      Finset.mem_biUnion.mpr ⟨X₁, Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨fun z hz ↦ Finset.mem_erase.mpr ⟨fun hza ↦ ha₁ (hza ▸ hz), hX₁_sub hz⟩, hX₁_c⟩,
        hQedges hX₁Q⟩, Finset.mem_biUnion.mpr ⟨b, hb₁, Finset.mem_image.mpr ⟨a,
          mem_bipartiteLeftNeighbors.mpr fun z hz ↦ by
            rw [Finset.mem_singleton.mp hz]
            exact (mem_bipartiteRightNeighbors.mp hb₂) a ha₂, Finset.insert_erase haQ⟩⟩⟩⟩
  have hnat : #(cliqueFinsets ℋ_blue q) ≤
      ∑ Q' ∈ (Finset.univ : Finset A).powersetCard (q - 1),
        ∑ X₁ ∈ Q'.powersetCard d ∩ ℋ_blue.edges,
          ∑ b ∈ bipartiteRightNeighbors G X₁, G.degree (Sum.inr b) := by
    refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le.trans ?_
    exact Finset.sum_le_sum fun b _ ↦
      Finset.card_image_le.trans_eq (card_bipartiteLeftNeighbors_singleton_eq_degree hG b)
  have hcliques_ub : (#(cliqueFinsets ℋ_blue q) : ℝ) ≤
      (m.choose (q - 1) : ℝ) * ((q - 1).choose d : ℝ) * ((q - 1 : ℕ) : ℝ) * (κ * (m : ℝ)) := by
    have hreal : (#(cliqueFinsets ℋ_blue q) : ℝ) ≤
        ∑ Q' ∈ (Finset.univ : Finset A).powersetCard (q - 1),
          ∑ X₁ ∈ Q'.powersetCard d ∩ ℋ_blue.edges,
            ∑ b ∈ bipartiteRightNeighbors G X₁, (G.degree (Sum.inr b) : ℝ) := by
      exact_mod_cast hnat
    refine hreal.trans ((Finset.sum_le_sum
      (g := fun _ ↦ ((q - 1).choose d : ℝ) * ((q - 1 : ℕ) : ℝ) * (κ * (m : ℝ)))
      fun Q' hQ' ↦ ?_).trans_eq ?_)
    · have hQ'c : #Q' = q - 1 := (Finset.mem_powersetCard.mp hQ').2
      have hmid : ∑ X₁ ∈ Q'.powersetCard d ∩ ℋ_blue.edges,
            ∑ b ∈ bipartiteRightNeighbors G X₁, (G.degree (Sum.inr b) : ℝ) ≤
          (#(Q'.powersetCard d ∩ ℋ_blue.edges) : ℝ) * (((q - 1 : ℕ) : ℝ) * (κ * (m : ℝ))) := by
        refine (Finset.sum_le_sum fun X₁ hX₁ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
        have hlt_q := (Finset.mem_filter.mp (Finset.mem_inter.mp hX₁).2).2.2
        have hle_q1 : (#(bipartiteRightNeighbors G X₁) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : #(bipartiteRightNeighbors G X₁) ≤ q - 1)
        refine (Finset.sum_le_sum fun b _ ↦ hdegB b).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hle_q1 (by positivity)
      have hcard_inter : (#(Q'.powersetCard d ∩ ℋ_blue.edges) : ℝ) ≤ ((q - 1).choose d : ℝ) := by
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq
          (by rw [Finset.card_powersetCard, hQ'c])
      exact (hmid.trans (mul_le_mul_of_nonneg_right hcard_inter (by positivity))).trans_eq (by ring)
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]; ring
  let K_const : ℝ := ((2 * q * (q - 1).choose d * (q - 1) : ℕ) : ℝ)
  have hK_nn : 0 ≤ K_const := Nat.cast_nonneg _
  have hbinomR : (m.choose (q - 1) : ℝ) * (m : ℝ) ≤ ((2 * q : ℕ) : ℝ) * (m.choose q : ℝ) := by
    exact_mod_cast choose_pred_mul_le hq1 hm2q
  have hcliques_ub2 : (#(cliqueFinsets ℋ_blue q) : ℝ) ≤ (κ * K_const) * (m.choose q : ℝ) := by
    have hK_eq : K_const = ((2 * q : ℕ) : ℝ) * ((q - 1).choose d : ℝ) * ((q - 1 : ℕ) : ℝ) := by
      dsimp [K_const]; push_cast; ring
    calc (#(cliqueFinsets ℋ_blue q) : ℝ)
        ≤ ((m.choose (q - 1) : ℝ) * (m : ℝ)) *
            (((q - 1).choose d : ℝ) * ((q - 1 : ℕ) : ℝ) * κ) := by linarith
      _ ≤ (((2 * q : ℕ) : ℝ) * (m.choose q : ℝ)) *
            (((q - 1).choose d : ℝ) * ((q - 1 : ℕ) : ℝ) * κ) :=
          mul_le_mul_of_nonneg_right hbinomR (by positivity)
      _ = (κ * K_const) * (m.choose q : ℝ) := by rw [hK_eq]; ring
  have hκK_lt : κ * K_const < C := by
    rw [hκ_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  exact hcliques_ub2.trans_lt (mul_lt_mul_of_pos_right hκK_lt
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega : q ≤ m))))

private lemma filter_subtype_map_eq {A : Type*} [DecidableEq A] {W X : Finset A}
    (Q₀ : Finset W) (hXQ : X ⊆ Q₀.map (Function.Embedding.subtype _)) :
    (Q₀.filter fun u ↦ u.1 ∈ X).map (Function.Embedding.subtype _) = X := by
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype]
  refine ⟨fun ⟨_, ⟨_, huX⟩, hua⟩ ↦ hua ▸ huX, fun haX ↦ ?_⟩
  obtain ⟨u, huQ₀, hua⟩ := Finset.mem_map.mp (hXQ haX)
  have hua' : u.1 = a := hua
  exact ⟨u, ⟨huQ₀, hua'.symm ▸ haX⟩, hua⟩

private lemma exists_blue_clique_of_ramsey
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {d s q R : ℕ}
    (hR : Finset.hypergraphRamsey₂ d q q ≤ R)
    (hred_empty : cliqueFinsets (redHypergraph G d q) q = ∅)
    {S : Finset B} (hScard : #S = s) {W : Finset A}
    (hW_sub : W ⊆ bipartiteLeftNeighbors G S) (hRW : R ≤ #W) :
    ∃ Q ∈ cliqueFinsets (blueHypergraph G d s q) q, Q ⊆ W := by
  have hs_le_nb : ∀ X : Finset A, X ⊆ W → s ≤ #(bipartiteRightNeighbors G X) := fun X hXW ↦ by
    have hS_sub : S ⊆ bipartiteRightNeighbors G X := fun b hb ↦
      mem_bipartiteRightNeighbors.mpr fun a ha ↦
        (mem_bipartiteLeftNeighbors.mp (hW_sub (hXW ha))) b hb
    exact hScard ▸ Finset.card_le_card hS_sub
  let emb : Fin (Finset.hypergraphRamsey₂ d q q) ↪ W :=
    (Fin.castLEEmb (hR.trans hRW)).trans
      (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm.toEmbedding
  have hram : Finset.IsHypergraphRamsey₂ d W q q :=
    Finset.IsHypergraphRamsey₂.of_embedding emb (Finset.isHypergraphRamsey₂_hypergraphRamsey₂ d q q)
  let c : {e : Finset W // e.1.card = d} → Fin 2 := fun e ↦
    if e.1.map (Function.Embedding.subtype _) ∈ (redHypergraph G d q).edges then 0 else 1
  rcases Finset.isHypergraphRamsey₂_iff.mp hram c with ⟨Q₀, hQ₀c, hQ₀m⟩ | ⟨Q₁, hQ₁c, hQ₁m⟩
  · let Q : Finset A := Q₀.map (Function.Embedding.subtype _)
    have hQ_red : Q ∈ cliqueFinsets (redHypergraph G d q) q := by
      refine mem_cliqueFinsets.mpr
        ⟨by rw [Finset.card_map]; exact hQ₀c, fun X hX ↦ ?_⟩
      obtain ⟨hXQ, hXc⟩ := Finset.mem_powersetCard.mp hX
      let eW : Finset W := Q₀.filter fun u ↦ u.1 ∈ X
      have heW_map := filter_subtype_map_eq Q₀ hXQ
      have heW_c : eW.card = d := by
        rw [← Finset.card_map (Function.Embedding.subtype _), heW_map, hXc]
      have hc0 := Finset.isUniformMono_iff.mp hQ₀m eW heW_c (Finset.filter_subset _ Q₀)
      dsimp [c] at hc0
      split_ifs at hc0 with hmem
      · rwa [heW_map] at hmem
      · exact False.elim (by omega)
    rw [hred_empty] at hQ_red; exact False.elim (Finset.notMem_empty Q hQ_red)
  · let Q : Finset A := Q₁.map (Function.Embedding.subtype _)
    have hQW : Q ⊆ W := fun a ha ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha; exact u.2
    refine ⟨Q, mem_cliqueFinsets.mpr
      ⟨by rw [Finset.card_map]; exact hQ₁c, fun X hX ↦ ?_⟩, hQW⟩
    obtain ⟨hXQ, hXc⟩ := Finset.mem_powersetCard.mp hX
    let eW : Finset W := Q₁.filter fun u ↦ u.1 ∈ X
    have heW_map := filter_subtype_map_eq Q₁ hXQ
    have heW_c : eW.card = d := by
      rw [← Finset.card_map (Function.Embedding.subtype _), heW_map, hXc]
    have hc1 := Finset.isUniformMono_iff.mp hQ₁m eW heW_c (Finset.filter_subset _ Q₁)
    dsimp [c] at hc1
    split_ifs at hc1 with hmem
    · exact False.elim (by omega)
    · rw [heW_map] at hmem
      have hnot_q : ¬ q ≤ #(bipartiteRightNeighbors G X) := fun hge ↦
        hmem (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXc⟩, hge⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXc⟩,
        hs_le_nb X (hXQ.trans hQW), Nat.lt_of_not_le hnot_q⟩

private lemma exists_disjoint_clique_family {A : Type*}
    {K : Finset (Finset A)} {q R : ℕ} (hq1 : 1 ≤ q) (hK_card : ∀ Q ∈ K, #Q = q)
    (W₀ : Finset A) (hex : ∀ W ⊆ W₀, R ≤ #W → ∃ Q ∈ K, Q ⊆ W) :
    ∃ F : Finset (Finset A),
      F ⊆ K ∧ (∀ Q ∈ F, Q ⊆ W₀) ∧ (F : Set (Finset A)).PairwiseDisjoint id ∧
      #W₀ ≤ q * #F + R := by
  classical
  suffices haux : ∀ (N : ℕ) (W₀ : Finset A), #W₀ = N →
      (∀ W ⊆ W₀, R ≤ #W → ∃ Q ∈ K, Q ⊆ W) →
      ∃ F : Finset (Finset A),
        F ⊆ K ∧ (∀ Q ∈ F, Q ⊆ W₀) ∧ (F : Set (Finset A)).PairwiseDisjoint id ∧
        #W₀ ≤ q * #F + R from haux #W₀ W₀ rfl hex
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro W₀ hN hexW
    by_cases hR : R ≤ #W₀
    · obtain ⟨Q₀, hQ₀K, hQ₀W₀⟩ := hexW W₀ Subset.rfl hR
      have hQ₀c : #Q₀ = q := hK_card Q₀ hQ₀K
      have hqN : q ≤ N := by have := Finset.card_le_card hQ₀W₀; omega
      have hsdiff_c : #(W₀ \ Q₀) = N - q := by rw [Finset.card_sdiff_of_subset hQ₀W₀, hN, hQ₀c]
      obtain ⟨F', hF'K, hF'sub, hF'disj, hF'bound⟩ := ih (N - q) (by omega) (W₀ \ Q₀) hsdiff_c
        fun W hW hRW ↦ hexW W (hW.trans Finset.sdiff_subset) hRW
      have hQ₀_notMem : Q₀ ∉ F' := fun hmem ↦ by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #Q₀)
        exact (Finset.mem_sdiff.mp (hF'sub Q₀ hmem hx)).2 hx
      refine ⟨insert Q₀ F', Finset.insert_subset hQ₀K hF'K, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQF'
        · exact hQ₀W₀
        · exact (hF'sub Q hQF').trans Finset.sdiff_subset
      · rw [Finset.coe_insert]
        exact hF'disj.insert fun Q hQ _ ↦ Finset.disjoint_right.mpr fun x hxQ hxQ₀ ↦
          (Finset.mem_sdiff.mp (hF'sub Q hQ hxQ)).2 hxQ₀
      · rw [Finset.card_insert_of_notMem hQ₀_notMem, hN]
        rw [hsdiff_c] at hF'bound
        calc N = (N - q) + q := by omega
          _ ≤ (q * #F' + R) + q := Nat.add_le_add_right hF'bound q
          _ = q * (#F' + 1) + R := by ring
    · exact ⟨∅, Finset.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        by simp, by simp; omega⟩

private lemma card_cliques_le_mul_sdiff
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {d s q : ℕ} (hd1 : 1 ≤ d)
    {C_fam : Finset B → Finset (Finset A)}
    (hC_sub : ∀ S ∈ (Finset.univ : Finset B).powersetCard s,
      C_fam S ⊆ cliqueFinsets (blueHypergraph G d s q) q)
    (hC_nb : ∀ S ∈ (Finset.univ : Finset B).powersetCard s,
      ∀ Q ∈ C_fam S, Q ⊆ bipartiteLeftNeighbors G S)
    (hC_disj : ∀ S ∈ (Finset.univ : Finset B).powersetCard s,
      (C_fam S : Set (Finset A)).PairwiseDisjoint id)
    {ℋ' : TauCeti.UniformHypergraph d A} (hℋ'_empty : cliqueFinsets ℋ' q = ∅) :
    #(((Finset.univ : Finset B).powersetCard s).biUnion C_fam) ≤
      (q - 1).choose s * #((blueHypergraph G d s q).edges \ ℋ'.edges) := by
  let ℋ_blue := blueHypergraph G d s q
  let P_B := (Finset.univ : Finset B).powersetCard s
  let 𝒞 := P_B.biUnion C_fam
  let D_del := ℋ_blue.edges \ ℋ'.edges
  have h𝒞_sub : 𝒞 ⊆ cliqueFinsets ℋ_blue q := Finset.biUnion_subset.mpr hC_sub
  have h𝒞_cover : 𝒞 ⊆ D_del.biUnion fun e ↦ 𝒞.filter fun Q ↦ e ⊆ Q := fun Q hQ ↦ by
    obtain ⟨hQc, hQe⟩ := mem_cliqueFinsets.mp (h𝒞_sub hQ)
    have hnot_sub : ¬ (Q.powersetCard d ⊆ ℋ'.edges) := fun hsub ↦ by
      have hmem : Q ∈ cliqueFinsets ℋ' q :=
        mem_cliqueFinsets.mpr ⟨hQc, hsub⟩
      rw [hℋ'_empty] at hmem; exact Finset.notMem_empty Q hmem
    obtain ⟨e, heQ, he_not⟩ := Finset.not_subset.mp hnot_sub
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨hQe heQ, he_not⟩,
      Finset.mem_filter.mpr ⟨hQ, (Finset.mem_powersetCard.mp heQ).1⟩⟩
  refine (Finset.card_le_card h𝒞_cover).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun e he ↦ ?_).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have he_blue : e ∈ ℋ_blue.edges := (Finset.mem_sdiff.mp he).1
  have he_card : #e = d := ℋ_blue.edge_card e he_blue
  have he_lt_q : #(bipartiteRightNeighbors G e) < q := (Finset.mem_filter.mp he_blue).2.2
  have hsub_e : 𝒞.filter (fun Q ↦ e ⊆ Q) ⊆
      ((bipartiteRightNeighbors G e).powersetCard s).biUnion
        fun S ↦ (C_fam S).filter fun Q ↦ e ⊆ Q := fun Q hQ ↦ by
    obtain ⟨hQ𝒞, heQ⟩ := Finset.mem_filter.mp hQ
    obtain ⟨S, hSP, hQC⟩ := Finset.mem_biUnion.mp hQ𝒞
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨fun b hb ↦
      mem_bipartiteRightNeighbors.mpr fun a ha ↦
        (mem_bipartiteLeftNeighbors.mp (hC_nb S hSP Q hQC (heQ ha))) b hb,
      (Finset.mem_powersetCard.mp hSP).2⟩, Finset.mem_filter.mpr ⟨hQC, heQ⟩⟩
  refine (Finset.card_le_card hsub_e).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
    (by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_one]
        exact Nat.choose_le_choose s (by omega))
  have hSP : S ∈ P_B :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hS).2⟩
  refine Finset.card_le_one.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_
  obtain ⟨hQ₁C, heQ₁⟩ := Finset.mem_filter.mp hQ₁
  obtain ⟨hQ₂C, heQ₂⟩ := Finset.mem_filter.mp hQ₂
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #e)
  exact Finset.disjoint_left.mp (hC_disj S hSP hQ₁C hQ₂C hne) (heQ₁ hx) (heQ₂ hx)

private lemma card_blue_cliqueFinsets_ge
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {d s q R : ℕ}
    (hd : 2 ≤ d) (hs : 1 ≤ s) (hdq : d ≤ q) (hsq1 : s + 1 ≤ q)
    (hR_ramsey : Finset.hypergraphRamsey₂ d q q ≤ R)
    {ξ η z₁ ε_rem C : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (hξ_R : 2 * (R : ℝ) * ((2 : ℝ) ^ s * (s.factorial : ℝ)) / η ^ s ≤ ξ)
    (hz₁_def : z₁ = (ξ / 2) * (η ^ s / ((2 : ℝ) ^ s * (s.factorial : ℝ))) /
      ((q : ℝ) * ((q - 1).choose s : ℝ)))
    (hε_def : ε_rem = z₁ / (ξ ^ d * ((q - 1).choose s : ℝ)))
    (hrem : ∀ (ℋ : TauCeti.UniformHypergraph d A),
      (∀ ℋ' : TauCeti.UniformHypergraph d A,
        ℋ'.edges ⊆ ℋ.edges → cliqueFinsets ℋ' q = ∅ →
        ε_rem * ((Fintype.card A).choose d : ℝ) ≤ (#(ℋ.edges \ ℋ'.edges) : ℝ)) →
      C * ((Fintype.card A).choose q : ℝ) ≤ (#(cliqueFinsets ℋ q) : ℝ))
    (hG : G ≤ completeBipartiteGraph A B) (hn1 : 1 ≤ Fintype.card B)
    (hA_ub : (Fintype.card A : ℝ) ≤ ξ * (Fintype.card B : ℝ) ^ ((s : ℝ) / (d : ℝ)))
    (hE_lb : ξ * η * (Fintype.card B : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤
      (#G.edgeFinset : ℝ))
    (hn_large : 2 * (s : ℝ) ≤ η * (Fintype.card B : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)))
    (hred_empty : cliqueFinsets (redHypergraph G d q) q = ∅) :
    C * ((Fintype.card A).choose q : ℝ) ≤
      (#(cliqueFinsets (blueHypergraph G d s q) q) : ℝ) := by
  classical
  let ℋ_blue := blueHypergraph G d s q
  set m : ℕ := Fintype.card A
  set n : ℕ := Fintype.card B
  have hq1 : 1 ≤ q := (by omega : 1 ≤ d).trans hdq
  let P_B : Finset (Finset B) := (Finset.univ : Finset B).powersetCard s
  have hex_CS : ∀ S : Finset B, ∃ F : Finset (Finset A), S ∈ P_B →
      F ⊆ cliqueFinsets ℋ_blue q ∧ (∀ Q ∈ F, Q ⊆ bipartiteLeftNeighbors G S) ∧
      (F : Set (Finset A)).PairwiseDisjoint id ∧
      #(bipartiteLeftNeighbors G S) ≤ q * #F + R := fun S ↦ by
    by_cases hS : S ∈ P_B
    · obtain ⟨F, hF1, hF2, hF3, hF4⟩ := exists_disjoint_clique_family hq1
        (fun Q hQ ↦ (mem_cliqueFinsets.mp hQ).1)
        (bipartiteLeftNeighbors G S)
        (fun W hW hRW ↦ exists_blue_clique_of_ramsey hR_ramsey hred_empty
          (Finset.mem_powersetCard.mp hS).2 hW hRW)
      exact ⟨F, fun _ ↦ ⟨hF1, hF2, hF3, hF4⟩⟩
    · exact ⟨∅, fun h ↦ False.elim (hS h)⟩
  choose C_fam hC_fam using hex_CS
  let 𝒞 : Finset (Finset A) := P_B.biUnion C_fam
  have h𝒞_sub : 𝒞 ⊆ cliqueFinsets ℋ_blue q := Finset.biUnion_subset.mpr fun S hS ↦ (hC_fam S hS).1
  have hnb_Q_le : ∀ Q ∈ cliqueFinsets ℋ_blue q, #(bipartiteRightNeighbors G Q) ≤ q - 1 := by
    intro Q hQ
    obtain ⟨hQc, hQe⟩ := mem_cliqueFinsets.mp hQ
    obtain ⟨X₀, hX₀Q, hX₀c⟩ := Finset.exists_subset_card_eq (hQc ▸ hdq)
    have hlt := (Finset.mem_filter.mp (hQe (Finset.mem_powersetCard.mpr ⟨hX₀Q, hX₀c⟩))).2.2
    have hle := Finset.card_le_card (bipartiteRightNeighbors_anti G hX₀Q)
    omega
  have hsum_CS_le : ∑ S ∈ P_B, #(C_fam S) ≤ (q - 1).choose s * #𝒞 := by
    have hswap : ∑ S ∈ P_B, #(C_fam S) = ∑ Q ∈ 𝒞, #(P_B.filter fun S ↦ Q ∈ C_fam S) := by
      have h1 : ∀ S ∈ P_B, #(C_fam S) = #(𝒞.filter fun Q ↦ Q ∈ C_fam S) := fun S hS ↦
        congrArg (Finset.card : Finset (Finset A) → ℕ) <| Finset.ext fun Q ↦ by
          simp only [Finset.mem_filter]
          exact ⟨fun hQ ↦ ⟨Finset.mem_biUnion.mpr ⟨S, hS, hQ⟩, hQ⟩, And.right⟩
      rw [Finset.sum_congr rfl h1]; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    refine (Finset.sum_le_sum fun Q hQ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    have hsub_nb : P_B.filter (fun S ↦ Q ∈ C_fam S) ⊆
        (bipartiteRightNeighbors G Q).powersetCard s := fun S hS ↦ by
      obtain ⟨hSP, hQC⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_powersetCard.mpr ⟨fun b hb ↦ mem_bipartiteRightNeighbors.mpr fun a ha ↦
        (mem_bipartiteLeftNeighbors.mp ((hC_fam S hSP).2.1 Q hQC ha)) b hb,
        (Finset.mem_powersetCard.mp hSP).2⟩
    exact (Finset.card_le_card hsub_nb).trans
      ((Finset.card_powersetCard s _).trans_le (Nat.choose_le_choose s (hnb_Q_le Q (h𝒞_sub hQ))))
  have hstars := (sum_card_bipartiteLeftNeighbors_ge_of_dense (by omega) hs hξ hη hG hn1
    hA_ub hE_lb hn_large).2
  let D_fac : ℝ := (2 : ℝ) ^ s * (s.factorial : ℝ)
  have hD_pos : 0 < D_fac := by have := Nat.factorial_pos s; positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hch_qs_pos : (0 : ℝ) < ((q - 1).choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : s ≤ q - 1))
  have h𝒞_lb_ns : z₁ * (n : ℝ) ^ s ≤ (#𝒞 : ℝ) := by
    have hsum_ub_nat : ∑ S ∈ P_B, #(bipartiteLeftNeighbors G S) ≤
        q * ((q - 1).choose s * #𝒞) + R * n.choose s := by
      refine (Finset.sum_le_sum fun S hS ↦ (hC_fam S hS).2.2.2).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm _ R]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left q hsum_CS_le) _
    have hcast : ∑ S ∈ P_B, (#(bipartiteLeftNeighbors G S) : ℝ) ≤
        (q : ℝ) * (((q - 1).choose s : ℝ) * (#𝒞 : ℝ)) + (R : ℝ) * (n.choose s : ℝ) := by
      exact_mod_cast hsum_ub_nat
    have hR_pow : (R : ℝ) * (n.choose s : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ s :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast choose_le_pow n s) (Nat.cast_nonneg R)
    have hR_le_half : (R : ℝ) ≤ (ξ / 2) * (η ^ s / D_fac) := by
      have hmul := mul_le_mul_of_nonneg_right hξ_R (show (0 : ℝ) ≤ η ^ s / (2 * D_fac) by
        positivity)
      have hcancel : (2 * (R : ℝ) * D_fac / η ^ s) * (η ^ s / (2 * D_fac)) = (R : ℝ) := by
        field_simp [hD_pos.ne', (pow_pos hη s).ne']
      linarith [show ξ * (η ^ s / (2 * D_fac)) = (ξ / 2) * (η ^ s / D_fac) by ring]
    have hR_ns : (R : ℝ) * (n : ℝ) ^ s ≤ (ξ / 2) * (η ^ s / D_fac) * (n : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right hR_le_half (by positivity)
    change ξ * (η ^ s / D_fac) * (n : ℝ) ^ s ≤ ∑ S ∈ P_B, (#(bipartiteLeftNeighbors G S) : ℝ)
      at hstars
    rw [hz₁_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hm_ch_le : (m.choose d : ℝ) ≤ ξ ^ d * (n : ℝ) ^ s := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hrpow : ((n : ℝ) ^ ((s : ℝ) / (d : ℝ))) ^ d = (n : ℝ) ^ s := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hd_pos.ne',
        Real.rpow_natCast]
    calc (m.choose d : ℝ) ≤ (m : ℝ) ^ d := by exact_mod_cast choose_le_pow m d
      _ ≤ (ξ * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg m) hA_ub d
      _ = ξ ^ d * (n : ℝ) ^ s := by rw [mul_pow, hrpow]
  have hz₁_nn : 0 ≤ z₁ := by rw [hz₁_def]; positivity
  have h𝒞_lb_md : (z₁ / ξ ^ d) * (m.choose d : ℝ) ≤ (#𝒞 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hm_ch_le (show 0 ≤ z₁ / ξ ^ d by positivity)
    have h2 : (z₁ / ξ ^ d) * (ξ ^ d * (n : ℝ) ^ s) = z₁ * (n : ℝ) ^ s := by
      field_simp [(pow_pos hξ d).ne']
    linarith
  refine hrem ℋ_blue fun ℋ' _ hℋ'_empty ↦ ?_
  have hdel_nat := card_cliques_le_mul_sdiff (by omega)
    (fun S hS ↦ (hC_fam S hS).1) (fun S hS ↦ (hC_fam S hS).2.1)
    (fun S hS ↦ (hC_fam S hS).2.2.1) hℋ'_empty
  have h𝒞_le_del : (#𝒞 : ℝ) ≤ ((q - 1).choose s : ℝ) * (#(ℋ_blue.edges \ ℋ'.edges) : ℝ) := by
    exact_mod_cast hdel_nat
  rw [show ε_rem * (m.choose d : ℝ) = ((z₁ / ξ ^ d) * (m.choose d : ℝ)) / ((q - 1).choose s : ℝ) by
    rw [hε_def]; ring, div_le_iff₀ hch_qs_pos]
  linarith

end BlueCliques

/-! ### 2. Main dense bipartite hedgehog embedding theorems (`2 ≤ d`) -/

/-- For integers `2 ≤ d ≤ k`, `1 ≤ t`, `1 ≤ s`, and real `η > 0`, there exist `ξ > 0`, `κ > 0`,
and `n₀ > 0` such that every `K_{t, t}`-free bipartite graph `G ≤ completeBipartiteGraph A B` with
`n₀ ≤ |B|`, `|A| ≤ ξ * |B| ^ (s / d)`, `ξ * η * |B| ^ ((d + s - 1) / d) ≤ #G.edgeFinset`, and
`G.degree (Sum.inr b) ≤ κ * |A|` for all `b : B` contains a side-respecting induced copy of
`hedgehogGraph k d s`. -/
theorem exists_hedgehog_sideRespectingInducedCopy_of_bipartite_dense
    {k d t s : ℕ} (hd : 2 ≤ d) (hdk : d ≤ k) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ξ κ : ℝ) (n₀ : ℕ), 0 < ξ ∧ 0 < κ ∧ 0 < n₀ ∧
      ∀ {A B : Type*} [Fintype A] [Fintype B]
        (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph A B →
        (completeBipartiteGraph (Fin t) (Fin t)).Free G →
        n₀ ≤ Fintype.card B →
        (Fintype.card A : ℝ) ≤ ξ * (Fintype.card B : ℝ) ^ ((s : ℝ) / (d : ℝ)) →
        ξ * η * (Fintype.card B : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤
          (#G.edgeFinset : ℝ) →
        (∀ b : B, (G.degree (Sum.inr b) : ℝ) ≤ κ * (Fintype.card A : ℝ)) →
        HasSideRespectingInducedCopy G (hedgehogGraph k d s) := by
  by_cases ht1 : t = 1
  · refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
      fun {A B} _ _ G _ hG hfree hn _ hE_lb _ ↦ ?_⟩
    have he0 : #G.edgeFinset = 0 := card_edgeFinset_eq_zero_of_free_one_one hG (ht1 ▸ hfree)
    have hn_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr hn
    have hpos : (0 : ℝ) < 1 * η * (Fintype.card B : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) := by
      positivity
    rw [he0, Nat.cast_zero] at hE_lb
    exact False.elim (by linarith)
  · have ht2 : 2 ≤ t := by omega
    rcases eq_or_lt_of_le hdk with rfl | hdk_lt
    · obtain ⟨ξ, κ, n₀, hξ, hκ, hn₀, hmain⟩ :=
        exists_hedgehog_sideRespectingInducedCopy_of_eq hd hs hη
      exact ⟨ξ, κ, n₀, hξ, hκ, hn₀,
        fun {A B} _ _ G _ hG _ hn hA_ub hE_lb _ ↦ hmain G hG hn hA_ub hE_lb⟩
    · let B_bad : ℕ := (t - 1) * (4 * (k - d)) ^ t
      let q : ℕ := max k (max t (max (d + 1)
        (max (s + 1) (max (2 * s + 4 * (k - d) * t) (d + B_bad * (k - d) * k.choose d + 1)))))
      have hkq : k ≤ q := le_max_left _ _
      have htq : t ≤ q := (le_max_left _ _).trans (le_max_right _ _)
      have hd1q : d + 1 ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hdq : d ≤ q := by omega
      have hsq1 : s + 1 ≤ q :=
        (le_max_left _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hsq : 2 * s + 4 * (k - d) * t ≤ q :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))
      have hBbad_q : d + B_bad * (k - d) * k.choose d + 1 ≤ q :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))
      let R : ℕ := max (2 * q) (Finset.hypergraphRamsey₂ d q q)
      have hR_ramsey : Finset.hypergraphRamsey₂ d q q ≤ R := le_max_right _ _
      let D_fac : ℝ := (2 : ℝ) ^ s * (s.factorial : ℝ)
      have hD_pos : 0 < D_fac := by have := Nat.factorial_pos s; positivity
      let ξ : ℝ := max 1 (max (2 * (q : ℝ) / η) (2 * (R : ℝ) * D_fac / η ^ s))
      have hξ_pos : 0 < ξ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hξ_2q : 2 * (q : ℝ) / η ≤ ξ := (le_max_left _ _).trans (le_max_right _ _)
      have hξ_R : 2 * (R : ℝ) * D_fac / η ^ s ≤ ξ := (le_max_right _ _).trans (le_max_right _ _)
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hch_qs_pos : (0 : ℝ) < ((q - 1).choose s : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      let z₁ : ℝ := (ξ / 2) * (η ^ s / D_fac) / ((q : ℝ) * ((q - 1).choose s : ℝ))
      have hz₁_pos : 0 < z₁ := by positivity
      let ε_rem : ℝ := z₁ / (ξ ^ d * ((q - 1).choose s : ℝ))
      have hε_pos : 0 < ε_rem := by positivity
      obtain ⟨C, hC_pos, hrem⟩ :=
        exists_card_cliqueFinsets_ge_of_removal hd hdq hε_pos
      let κ : ℝ := C / (2 * ((2 * q * (q - 1).choose d * (q - 1) : ℕ) : ℝ) + 2)
      have hκ_pos : 0 < κ := by positivity
      obtain ⟨n₀, hn₀_pos, hn₀_large⟩ := exists_threshold_rpow_ge (s := s) hd hη
      refine ⟨ξ, κ, n₀, hξ_pos, hκ_pos, hn₀_pos,
        fun {A B} _ _ G _ hG hfree hn hA_ub hE_lb hdegB ↦ ?_⟩
      classical
      by_contra hno
      have hn1 : 1 ≤ Fintype.card B := hn₀_pos.trans_le hn
      have hred_empty := red_cliqueFinsets_eq_empty hdk_lt ht2 hkq htq hsq hBbad_q hG hfree hno
      have hlt := card_blue_cliqueFinsets_lt (by omega) hs hkq hdq hξ_pos hη hC_pos hκ_pos
        hξ_2q rfl hG hn1 hE_lb hdegB hno
      have hge := card_blue_cliqueFinsets_ge hd hs hdq hsq1 hR_ramsey hξ_pos hη hξ_R rfl rfl
        (fun ℋ ↦ hrem ℋ) hG hn1 hA_ub hE_lb (hn₀_large (Fintype.card B) hn) hred_empty
      linarith

/-- For integers `2 ≤ d ≤ k`, `1 ≤ t`, `1 ≤ s`, and real `η > 0`, there exist `ξ > 0`, `κ > 0`,
and `n₀ > 0` such that every `K_{t, t}`-free bipartite graph `G ≤ completeBipartiteGraph A B` with
`n₀ ≤ |B|`, `|A| ≤ ξ * |B| ^ (s / d)`, `ξ * η * |B| ^ ((d + s - 1) / d) ≤ #G.edgeFinset`, and
`G.degree (Sum.inr b) ≤ κ * |A|` for all `b : B` contains an induced copy of `hedgehogGraph k d s`
with body in `A`. -/
theorem exists_hedgehog_inducedCopy_of_bipartite_dense
    {k d t s : ℕ} (hd : 2 ≤ d) (hdk : d ≤ k) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ξ κ : ℝ) (n₀ : ℕ), 0 < ξ ∧ 0 < κ ∧ 0 < n₀ ∧
      ∀ {A B : Type*} [Fintype A] [Fintype B]
        (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph A B →
        (completeBipartiteGraph (Fin t) (Fin t)).Free G →
        n₀ ≤ Fintype.card B →
        (Fintype.card A : ℝ) ≤ ξ * (Fintype.card B : ℝ) ^ ((s : ℝ) / (d : ℝ)) →
        ξ * η * (Fintype.card B : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤
          (#G.edgeFinset : ℝ) →
        (∀ b : B, (G.degree (Sum.inr b) : ℝ) ≤ κ * (Fintype.card A : ℝ)) →
        HasInducedCopyWithBodyInLeft G (hedgehogGraph k d s) := by
  obtain ⟨ξ, κ, n₀, hξ, hκ, hn₀, hmain⟩ :=
    exists_hedgehog_sideRespectingInducedCopy_of_bipartite_dense hd hdk ht hs hη
  refine ⟨ξ, κ, n₀, hξ, hκ, hn₀, fun {A B} _ _ G _ hG hfree hn hA_ub hE_lb hdegB ↦ ?_⟩
  exact (hmain G hG hfree hn hA_ub hE_lb hdegB).hasInducedCopyWithBodyInLeft hG
    (hedgehogGraph_le_completeBipartiteGraph k d s)

/-! ### 3. Counterexample at `d = 1` -/

section Counterexample

private def modBipartiteGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl i, .inr j | .inr j, .inl i => j.1 = i.1 % n
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm x y := by cases x <;> cases y <;> simp
  loopless.irrefl x := by cases x <;> simp

private instance instDecidableRelModBipartiteGraphAdj (m n : ℕ) :
    DecidableRel (modBipartiteGraph m n).Adj := fun x y ↦ match x, y with
  | .inl i, .inr j | .inr j, .inl i => inferInstanceAs (Decidable (j.1 = i.1 % n))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse not_false

private lemma modBipartiteGraph_le_completeBipartiteGraph (m n : ℕ) :
    modBipartiteGraph m n ≤ completeBipartiteGraph (Fin m) (Fin n) := by
  intro x y h; cases x <;> cases y <;> simp_all [modBipartiteGraph]

private lemma modBipartiteGraph_adj_inl_eq {m n : ℕ} (hn : 0 < n) {i : Fin m} {x : Fin m ⊕ Fin n}
    (hadj : (modBipartiteGraph m n).Adj (Sum.inl i) x) :
    x = Sum.inr ⟨i.1 % n, Nat.mod_lt i.1 hn⟩ := by
  cases x with
  | inl _ => exact False.elim hadj
  | inr j => exact congrArg Sum.inr (Fin.ext hadj)

private lemma card_edgeFinset_modBipartiteGraph {m n : ℕ} (hn : 0 < n) :
    #(modBipartiteGraph m n).edgeFinset = m := by
  conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun (i : Fin m) _ ↦ s(Sum.inl i, Sum.inr (⟨i.1 % n, Nat.mod_lt i.1 hn⟩ : Fin n)))
    (fun _ _ ↦ mem_edgeFinset.mpr rfl)
    (fun _ _ _ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inl.inj h1
      · exact False.elim (Sum.inl_ne_inr h1))
    (fun e he ↦ ?_)
  rcases e with ⟨x, y⟩
  rw [mem_edgeFinset, mem_edgeSet] at he
  rcases x with i | j <;> rcases y with i' | j'
  · exact False.elim he
  · change j'.1 = i.1 % n at he
    exact ⟨i, Finset.mem_univ i,
      congrArg (fun k ↦ s(Sum.inl i, Sum.inr k)) (Fin.ext (Eq.symm he))⟩
  · change j.1 = i'.1 % n at he
    exact ⟨i', Finset.mem_univ i',
      (congrArg (fun k ↦ s(Sum.inl i', Sum.inr k)) (Fin.ext (Eq.symm he))).trans Sym2.eq_swap⟩
  · exact False.elim he

private lemma degree_inr_modBipartiteGraph_le {m n : ℕ} (b : Fin n) :
    (modBipartiteGraph m n).degree (Sum.inr b) ≤ m / n + 1 := by
  rw [← card_bipartiteLeftNeighbors_singleton_eq_degree
    (modBipartiteGraph_le_completeBipartiteGraph m n) b]
  have hle : #(bipartiteLeftNeighbors (modBipartiteGraph m n) {b}) ≤ #(Finset.range (m / n + 1)) :=
    Finset.card_le_card_of_injOn (fun i : Fin m ↦ i.1 / n)
      (fun i _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)))
      (fun i₁ hi₁ i₂ hi₂ (heq : i₁.1 / n = i₂.1 / n) ↦ by
        have hm₁ : b.1 = i₁.1 % n :=
          (mem_bipartiteLeftNeighbors.mp hi₁) b (Finset.mem_singleton_self b)
        have hm₂ : b.1 = i₂.1 % n :=
          (mem_bipartiteLeftNeighbors.mp hi₂) b (Finset.mem_singleton_self b)
        apply Fin.ext
        rw [← Nat.div_add_mod i₁.1 n, ← Nat.div_add_mod i₂.1 n, heq, ← hm₁, ← hm₂])
  rwa [Finset.card_range] at hle

private lemma free_completeBipartiteGraph_two_two_modBipartiteGraph {m n : ℕ} (hn : 0 < n) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (modBipartiteGraph m n) := by
  rintro ⟨f⟩
  have hadj00 : (modBipartiteGraph m n).Adj (f (Sum.inl 0)) (f (Sum.inr 0)) :=
    f.toHom.map_adj (by simp)
  rcases hx : f (Sum.inl 0) with i₀ | j₀
  · have hadj01 : (modBipartiteGraph m n).Adj (Sum.inl i₀) (f (Sum.inr 1)) :=
      hx ▸ f.toHom.map_adj (by simp)
    rw [hx] at hadj00
    have heq : f (Sum.inr 0) = f (Sum.inr 1) :=
      (modBipartiteGraph_adj_inl_eq hn hadj00).trans (modBipartiteGraph_adj_inl_eq hn hadj01).symm
    have h01 : (0 : Fin 2) = 1 := Sum.inr.inj (f.injective heq)
    omega
  · rcases hy : f (Sum.inr 0) with i₀ | j₁
    · have hadj10 : (modBipartiteGraph m n).Adj (Sum.inl i₀) (f (Sum.inl 1)) :=
        hy ▸ (f.toHom.map_adj (by simp :
          (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inl 1) (Sum.inr 0))).symm
      have hadj00' : (modBipartiteGraph m n).Adj (Sum.inl i₀) (f (Sum.inl 0)) := by
        have h := hadj00; rw [hy] at h; exact h.symm
      have heq : f (Sum.inl 0) = f (Sum.inl 1) :=
        (modBipartiteGraph_adj_inl_eq hn hadj00').trans
          (modBipartiteGraph_adj_inl_eq hn hadj10).symm
      have h01 : (0 : Fin 2) = 1 := Sum.inl.inj (f.injective heq)
      omega
    · rw [hx, hy] at hadj00
      exact False.elim hadj00

private lemma not_hasInducedCopyWithBodyInLeft_modBipartiteGraph {m n : ℕ} (hn : 0 < n) :
    ¬ HasInducedCopyWithBodyInLeft (modBipartiteGraph m n) (hedgehogGraph 2 1 2) := by
  rw [hasInducedCopyWithBodyInLeft_iff]
  rintro ⟨f, hf⟩
  obtain ⟨i₀, hi₀⟩ := hf 0
  let E₀ : {E : Finset (Fin 2) // #E = 1} := ⟨{0}, Finset.card_singleton 0⟩
  let p₀ : {E : Finset (Fin 2) // #E = 1} × Fin 2 := (E₀, 0)
  let p₁ : {E : Finset (Fin 2) // #E = 1} × Fin 2 := (E₀, 1)
  have hadj₀ : (modBipartiteGraph m n).Adj (Sum.inl i₀) (f (Sum.inr p₀)) := by
    rw [hi₀, f.map_rel_iff, hedgehogGraph_adj_inl_inr]; exact Finset.mem_singleton_self 0
  have hadj₁ : (modBipartiteGraph m n).Adj (Sum.inl i₀) (f (Sum.inr p₁)) := by
    rw [hi₀, f.map_rel_iff, hedgehogGraph_adj_inl_inr]; exact Finset.mem_singleton_self 0
  have heq : f (Sum.inr p₀) = f (Sum.inr p₁) :=
    (modBipartiteGraph_adj_inl_eq hn hadj₀).trans (modBipartiteGraph_adj_inl_eq hn hadj₁).symm
  have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (Sum.inr.inj (f.injective heq))
  omega

/-- Disproof of the unamended `d = 1` case at `(k, d, t, s, η) = (2, 1, 2, 2, 1 / 2)`: for every
`ξ > 0`, `κ > 0`, and `n₀ : ℕ`, there exist `m, n : ℕ` and a `K_{2, 2}`-free bipartite graph
`G ≤ completeBipartiteGraph (Fin m) (Fin n)` satisfying `n₀ ≤ |Fin n|`,
`|Fin m| ≤ ξ * |Fin n| ^ (2 / 1)`,
`ξ * (1 / 2) * |Fin n| ^ ((1 + 2 - 1) / 1) ≤ #G.edgeFinset`, and
`G.degree (Sum.inr b) ≤ κ * |Fin m|` for all `b : Fin n`, yet containing no induced copy of
`hedgehogGraph 2 1 2` with body in `Fin m`. -/
theorem exists_counterexample_prop_d_eq_one {ξ κ : ℝ} (hξ : 0 < ξ) (hκ : 0 < κ) (n₀ : ℕ) :
    ∃ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)), ∃ _ : DecidableRel G.Adj,
      G ≤ completeBipartiteGraph (Fin m) (Fin n) ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).Free G ∧
      n₀ ≤ Fintype.card (Fin n) ∧
      (Fintype.card (Fin m) : ℝ) ≤ ξ * (Fintype.card (Fin n) : ℝ) ^ ((2 : ℝ) / (1 : ℝ)) ∧
      ξ * (1 / 2 : ℝ) * (Fintype.card (Fin n) : ℝ) ^ (((1 : ℝ) + (2 : ℝ) - 1) / (1 : ℝ)) ≤
        (#G.edgeFinset : ℝ) ∧
      (∀ b : Fin n, (G.degree (Sum.inr b) : ℝ) ≤ κ * (Fintype.card (Fin m) : ℝ)) ∧
      ¬ HasInducedCopyWithBodyInLeft G (hedgehogGraph 2 1 2) := by
  let N_bound : ℝ := max 1 (max (2 / ξ) (max (2 / κ) ((2 / κ + 1) / ξ)))
  let n : ℕ := max n₀ ⌈N_bound⌉₊
  have hN_le_n : N_bound ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right n₀ ⌈N_bound⌉₊)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := (le_max_left 1 _).trans hN_le_n
  have hn_pos : 0 < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn1R)
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  let m : ℕ := ⌊ξ * (n : ℝ) ^ 2⌋₊
  have hm_ub : (m : ℝ) ≤ ξ * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hm_lb : ξ * (n : ℝ) ^ 2 - 1 ≤ (m : ℝ) := by
    have := Nat.lt_floor_add_one (ξ * (n : ℝ) ^ 2); linarith
  have h2_le_xinsq : 2 ≤ ξ * (n : ℝ) ^ 2 := by
    have h1 : 2 / ξ ≤ (n : ℝ) ^ 2 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hN_le_n.trans hn_le_sq)
    linarith [(div_le_iff₀ hξ).mp h1]
  refine ⟨m, n, modBipartiteGraph m n, inferInstance,
    modBipartiteGraph_le_completeBipartiteGraph m n,
    free_completeBipartiteGraph_two_two_modBipartiteGraph hn_pos,
    by rw [Fintype.card_fin]; exact le_max_left n₀ ⌈N_bound⌉₊, ?_, ?_, ?_,
    not_hasInducedCopyWithBodyInLeft_modBipartiteGraph hn_pos⟩
  · rw [Fintype.card_fin, Fintype.card_fin, show ((2 : ℝ) / (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact hm_ub
  · rw [Fintype.card_fin, card_edgeFinset_modBipartiteGraph hn_pos,
      show (((1 : ℝ) + (2 : ℝ) - 1) / (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  · intro b
    rw [Fintype.card_fin]
    have hdeg : ((modBipartiteGraph m n).degree (Sum.inr b) : ℝ) ≤ ((m / n : ℕ) : ℝ) + 1 := by
      exact_mod_cast degree_inr_modBipartiteGraph_le b
    have hdiv_le : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hn_posR).mpr (by exact_mod_cast Nat.div_mul_le_self m n)
    have hinv_n : (m : ℝ) / (n : ℝ) ≤ (κ / 2) * (m : ℝ) := by
      rw [div_le_iff₀ hn_posR]
      have h2k_le_n : 2 / κ ≤ (n : ℝ) :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_le_n
      have hkn : 2 ≤ κ * (n : ℝ) := by linarith [(div_le_iff₀ hκ).mp h2k_le_n]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have h1_le_km : 1 ≤ (κ / 2) * (m : ℝ) := by
      have hbound : (2 / κ + 1) / ξ ≤ (n : ℝ) ^ 2 :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
          (hN_le_n.trans hn_le_sq)
      have h2k_le_m : 2 / κ ≤ (m : ℝ) := by linarith [(div_le_iff₀ hξ).mp hbound]
      linarith [(div_le_iff₀ hκ).mp h2k_le_m]
    linarith

end Counterexample

end Papers.arxiv_2401_11296
