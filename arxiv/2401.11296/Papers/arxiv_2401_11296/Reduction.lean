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

public import Papers.arxiv_2401_11296.BipartiteDefs

import Papers.arxiv_2401_11296.ReductionHelpers

/-!
# Reduction to Almost-Regular Induced Subgraphs

This module formalizes the Jiang--Seiver / Erdős--Simonovits almost-regularization reduction lemma
for *"Induced Turán problem in bipartite graphs"* by Maria Axenovich and Jakob Zimmermann
(`arXiv:2401.11296`, Section 2, lines 229--234), together with its crossing bipartite
specialization used in the proof of the main upper bound:

1. **Induced Almost-Regularization**
   (`exists_induced_ratioAlmostRegular_of_card_edgeFinset_ge`):
   for every $\varepsilon \in (0, 1)$, there exists $K = K(\varepsilon) > 0$ such that for every
   $c > 0$ (strictly generalizing $c \ge 1$), every sufficiently large $n$-vertex simple graph $G$
   with $|E(G)| \ge c n^{1 + \varepsilon}$ contains a nonempty $K$-almost-regular induced subgraph
   $G[S]$ on $|S| \ge n^{\frac{\varepsilon}{2}\frac{1 - \varepsilon}{1 + \varepsilon}}$ vertices
   satisfying $|E(G[S])| \ge \frac{2c}{5} |S|^{1 + \varepsilon}$.
2. **Bipartite Specialization**
   (`exists_bipartiteSubgraph_ratioAlmostRegular_of_card_edgeFinset_ge`):
   when $G \le K_{A, B}$ is bipartite on $A \oplus B$ with
   $|E(G)| \ge c (|A| + |B|)^{1 + \varepsilon}$,
   the induced subgraph $G[S]$ decomposes into nonempty parts $A' \subseteq A$ and $B' \subseteq B$
   such that $G[A', B']$ is $K$-almost-regular on
   $|A'| + |B'| \ge (|A| + |B|)^{\frac{\varepsilon}{2}\frac{1 - \varepsilon}{1 + \varepsilon}}$
   vertices with $|E(G[A', B'])| \ge \frac{2c}{5} (|A'| + |B'|)^{1 + \varepsilon}$.

## Main declarations

* `exists_induced_ratioAlmostRegular_of_card_edgeFinset_ge`
* `exists_bipartiteSubgraph_ratioAlmostRegular_of_card_edgeFinset_ge`

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 2:
* Reduction Lemma (, lines 229--234):
  `exists_induced_ratioAlmostRegular_of_card_edgeFinset_ge`,
  `exists_bipartiteSubgraph_ratioAlmostRegular_of_card_edgeFinset_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. General almost-regularization reduction lemma -/

section GeneralReduction

/-- For every `0 < ε < 1`, there exists `K > 0` depending only on `ε` such that for every
`c > 0`, every sufficiently large finite simple graph `G` on `n` vertices with at least
`c * n ^ (1 + ε)` edges contains a nonempty `K`-almost-regular induced subgraph `G[S]` on
`#S ≥ n ^ ((ε / 2) * ((1 - ε) / (1 + ε)))` vertices with at least `(2 * c / 5) * #S ^ (1 + ε)`
edges. -/
theorem exists_induced_ratioAlmostRegular_of_card_edgeFinset_ge {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℝ}, 0 < c → ∃ N : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V →
        c * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (#G.edgeFinset : ℝ) →
        ∃ S : Finset V, S.Nonempty ∧
          (Fintype.card V : ℝ) ^ ((ε / 2) * ((1 - ε) / (1 + ε))) ≤ (#S : ℝ) ∧
          (2 * c / 5) * (#S : ℝ) ^ (1 + ε) ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) ∧
          IsRatioAlmostRegular (G.induce (S : Set V)) K := by
  let K₀ : ℕ := max 100 ⌈(400 : ℝ) ^ (2 / ε)⌉₊
  have hK₀_100 : 100 ≤ K₀ := le_max_left _ _
  have hK₀_pow : (400 : ℝ) ≤ (K₀ : ℝ) ^ (ε / 2) := by
    refine le_rpow_of_ceil_rpow_inv_le (by norm_num) (by positivity) ?_
    rw [one_div_div]
    exact le_max_right 100 _
  let K_nat : ℕ := 9 * K₀
  have hK_pos : (0 : ℝ) < (K_nat : ℝ) := by exact_mod_cast (by omega : 0 < K_nat)
  refine ⟨(K_nat : ℝ), hK_pos, fun {c} hc ↦ ?_⟩
  let α : ℝ := ε / (2 - ε)
  let β : ℝ := (ε / 2) * ((1 - ε) / (1 + ε))
  let γ : ℝ := 2 * α - 2 * β
  have h2e_pos : 0 < 2 - ε := by linarith
  have hα_pos : 0 < α := by positivity
  have hγ_eq : γ = ε ^ 2 * (5 - ε) / ((2 - ε) * (1 + ε)) := by
    dsimp only [γ, α, β]; field_simp; ring
  have h5e_pos : 0 < 5 - ε := by linarith
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  let C₁ : ℝ := (2 * c) ^ (2 / (2 - ε))
  have hC₁_pos : 0 < C₁ := by positivity
  let C₂ : ℝ := (4 / 5) * c * C₁ ^ (1 + ε / 2)
  let C₃ : ℝ := (49 / 50) * c * C₁ ^ ε
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₃_pos : 0 < C₃ := by positivity
  let N₁ : ℕ := ⌈(1 / C₂) ^ (1 / γ)⌉₊
  let N₂ : ℕ := ⌈(4 / C₃) ^ (1 / (α * ε))⌉₊
  refine ⟨max 2 (max N₁ N₂), fun {V} _ G _ hn hE ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_N₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right 2 _).trans hn)
  have hn_N₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right 2 _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨A, hA2, ha_lb, hm_na, hm_lb, hA_max⟩ :=
    reduction_exists_maximizer G hε0 hε1 hc hn2 hE
  let a : ℕ := #A
  let m : ℕ := #(G.induce (A : Set V)).edgeFinset
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hm_posR : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  have hm_pos : 0 < m := by exact_mod_cast hm_posR
  obtain ⟨Small, hSmall_sub, hs_pos, hm₁_nat, hSmall_deg⟩ :=
    reduction_split_high_degree G hε0 hε1 hK₀_100 hK₀_pow hA2 hm_pos hA_max
  let m₁ : ℕ := #(G.induce (Small : Set V)).edgeFinset
  let s : ℕ := #Small
  have hs_le_a : s ≤ a := card_le_card hSmall_sub
  have hm₁_ge_4s : 4 * s ≤ m₁ := by
    have h4C₃ : 4 / C₃ ≤ (n : ℝ) ^ (α * ε) :=
      le_rpow_of_ceil_rpow_inv_le (by positivity) (by positivity) hn_N₂
    have h4_le_n : (4 : ℝ) ≤ C₃ * (n : ℝ) ^ (α * ε) := by
      have := (div_le_iff₀ hC₃_pos).mp h4C₃; linarith
    have ha_eps : C₁ ^ ε * (n : ℝ) ^ (α * ε) ≤ (a : ℝ) ^ ε := by
      calc C₁ ^ ε * (n : ℝ) ^ (α * ε)
          = C₁ ^ ε * ((n : ℝ) ^ α) ^ ε := by rw [← Real.rpow_mul hn_pos.le]
        _ = (C₁ * (n : ℝ) ^ α) ^ ε := (Real.mul_rpow hC₁_pos.le (by positivity)).symm
        _ ≤ (a : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) ha_lb hε0.le
    have hm₁_R : (49 / 50) * (m : ℝ) ≤ (m₁ : ℝ) := by
      have : ((49 * m : ℕ) : ℝ) ≤ ((50 * m₁ : ℕ) : ℝ) := by exact_mod_cast hm₁_nat
      push_cast at this; linarith
    have h4a_R : 4 * (a : ℝ) ≤ (m₁ : ℝ) :=
      calc 4 * (a : ℝ)
          ≤ (C₃ * (n : ℝ) ^ (α * ε)) * (a : ℝ) := by gcongr
        _ = (49 / 50) * c * (C₁ ^ ε * (n : ℝ) ^ (α * ε)) * (a : ℝ) := by dsimp only [C₃]; ring
        _ ≤ (49 / 50) * c * (a : ℝ) ^ ε * (a : ℝ) := by gcongr
        _ = (49 / 50) * (c * ((a : ℝ) ^ (1 : ℝ) * (a : ℝ) ^ ε)) := by rw [Real.rpow_one]; ring
        _ = (49 / 50) * (c * (a : ℝ) ^ (1 + ε)) := by rw [← Real.rpow_add ha_pos]
        _ ≤ (49 / 50) * (m : ℝ) := by gcongr
        _ ≤ (m₁ : ℝ) := hm₁_R
    have hsR : (s : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs_le_a
    exact_mod_cast (by push_cast; linarith : ((4 * s : ℕ) : ℝ) ≤ (m₁ : ℝ))
  let d : ℕ := m₁ / (2 * s)
  have hd_pos : 1 ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h2sd_le : 2 * s * d ≤ m₁ := Nat.mul_div_le m₁ (2 * s)
  have hm₁_le_4sd : m₁ ≤ 4 * s * d := by
    have hmod : m₁ % (2 * s) < 2 * s := Nat.mod_lt m₁ (by omega)
    have hdiv : 2 * s * d + m₁ % (2 * s) = m₁ := Nat.div_add_mod m₁ (2 * s)
    have h2s_le : 2 * s ≤ 2 * s * d := Nat.le_mul_of_pos_right _ hd_pos
    have h4 : 4 * s * d = 2 * s * d + 2 * s * d := by ring
    omega
  have hm₁_le_4ad : m₁ ≤ 4 * a * d := hm₁_le_4sd.trans (by gcongr)
  have h2m_le_9ad : 2 * m ≤ 9 * a * d := by
    have h49 : 49 * (2 * m) ≤ 49 * (9 * a * d) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h49 (by omega)
  obtain ⟨S, hS_sub, hSne, hS_deg_lb, hS_edges⟩ :=
    exists_subset_induce_degree_ge_and_edges_ge G Small (by nlinarith : d * s < m₁)
  have hS_sub_A : S ⊆ A := hS_sub.trans hSmall_sub
  have hS_le_a : #S ≤ a := card_le_card hS_sub_A
  have hS_edges_half : m₁ ≤ 2 * #(G.induce (S : Set V)).edgeFinset := by
    have hsub : d * (s - #S) ≤ d * s := Nat.mul_le_mul_left d (Nat.sub_le s #S)
    have h2ds : 2 * (d * s) ≤ m₁ := by linarith [show 2 * (d * s) = 2 * s * d by ring]
    change m₁ ≤ #(G.induce (S : Set V)).edgeFinset + d * (s - #S) at hS_edges
    omega
  have h2m_le_5S : 2 * m ≤ 5 * #(G.induce (S : Set V)).edgeFinset := by omega
  have hm_S_lb : (2 / 5) * (m : ℝ) ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
    have hR : ((2 * m : ℕ) : ℝ) ≤ ((5 * #(G.induce (S : Set V)).edgeFinset : ℕ) : ℝ) := by
      exact_mod_cast h2m_le_5S
    push_cast at hR; linarith
  have hS_edges_lb :
      (2 * c / 5) * (#S : ℝ) ^ (1 + ε) ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
    have hpow : (#S : ℝ) ^ (1 + ε) ≤ (a : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_le_a) (by positivity)
    calc (2 * c / 5) * (#S : ℝ) ^ (1 + ε)
        ≤ (2 * c / 5) * (a : ℝ) ^ (1 + ε) := by gcongr
      _ = (2 / 5) * (c * (a : ℝ) ^ (1 + ε)) := by ring
      _ ≤ (2 / 5) * (m : ℝ) := by gcongr
      _ ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) := hm_S_lb
  have hAR : (G.induce (S : Set V)).IsAlmostRegular K_nat d := by
    rw [isAlmostRegular_iff]
    intro ⟨v, hvS⟩
    refine ⟨hS_deg_lb ⟨v, hvS⟩, ?_⟩
    have havg_le : 2 * (m : ℝ) / (a : ℝ) ≤ 9 * (d : ℝ) := by
      rw [div_le_iff₀ ha_pos]
      have hR : ((2 * m : ℕ) : ℝ) ≤ ((9 * a * d : ℕ) : ℝ) := by exact_mod_cast h2m_le_9ad
      push_cast at hR; linarith
    have hR : ((G.induce (S : Set V)).degree ⟨v, hvS⟩ : ℝ) ≤ ((K_nat * d : ℕ) : ℝ) :=
      calc ((G.induce (S : Set V)).degree ⟨v, hvS⟩ : ℝ)
          ≤ ((G.induce (A : Set V)).degree ⟨v, hS_sub_A hvS⟩ : ℝ) := by
            exact_mod_cast degree_induce_le_of_subset G hS_sub_A hvS
        _ ≤ (K₀ : ℝ) * (2 * (m : ℝ) / (a : ℝ)) := hSmall_deg v (hS_sub hvS)
        _ ≤ (K₀ : ℝ) * (9 * (d : ℝ)) := by gcongr
        _ = ((K_nat * d : ℕ) : ℝ) := by push_cast [K_nat]; ring
    exact_mod_cast hR
  have _ : Nonempty S := hSne.coe_sort
  have hRatio : IsRatioAlmostRegular (G.induce (S : Set V)) (K_nat : ℝ) :=
    IsAlmostRegular.isRatioAlmostRegular hAR hd_pos le_rfl
  have hS_card_lb : (n : ℝ) ^ β ≤ (#S : ℝ) := by
    have h2eS_sq : 2 * (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ (#S : ℝ) ^ 2 := by
      exact_mod_cast two_mul_card_edgeFinset_induce_le_sq G S
    have hs_sq : (4 / 5) * (m : ℝ) ≤ (#S : ℝ) ^ 2 := by linarith
    have h1C₂ : 1 / C₂ ≤ (n : ℝ) ^ γ :=
      le_rpow_of_ceil_rpow_inv_le (by positivity) hγ_pos hn_N₁
    have hgap : 1 ≤ C₂ * (n : ℝ) ^ γ := by
      have := (div_le_iff₀ hC₂_pos).mp h1C₂; linarith
    exact reduction_vertex_count_lb hε0 hε1 hc hn_pos (Nat.cast_nonneg _) ha_lb hm_na hs_sq hgap
  exact ⟨S, hSne, hS_card_lb, hS_edges_lb, hRatio⟩

end GeneralReduction

/-! ### 2. Bipartite specialization -/

section BipartiteReduction

private def bipartiteSubgraphIsoInduce {A B : Type*} {G : SimpleGraph (A ⊕ B)}
    (hG : G ≤ completeBipartiteGraph A B) {S : Finset (A ⊕ B)}
    {A' : Finset A} {B' : Finset B}
    (hA' : ∀ a : A, a ∈ A' ↔ Sum.inl a ∈ S)
    (hB' : ∀ b : B, b ∈ B' ↔ Sum.inr b ∈ S) :
    bipartiteSubgraph G A' B' ≃g G.induce (S : Set (A ⊕ B)) where
  toFun
    | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, (hA' a).mp ha⟩
    | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, (hB' b).mp hb⟩
  invFun
    | ⟨Sum.inl a, haS⟩ => Sum.inl ⟨a, (hA' a).mpr haS⟩
    | ⟨Sum.inr b, hbS⟩ => Sum.inr ⟨b, (hB' b).mpr hbS⟩
  left_inv x := by rcases x with ⟨a, ha⟩ | ⟨b, hb⟩ <;> rfl
  right_inv x := by rcases x with ⟨a | b, hS⟩ <;> rfl
  map_rel_iff' := by
    intro x y
    rcases x with ⟨a, ha⟩ | ⟨b, hb⟩ <;> rcases y with ⟨a', ha'⟩ | ⟨b', hb'⟩
    · exact ⟨fun hadj ↦ False.elim (by simpa using hG hadj),
             fun hadj ↦ False.elim (bipartiteSubgraph_adj_inl_inl G A' B' _ _ hadj)⟩
    · exact (bipartiteSubgraph_adj_inl_inr G A' B' ⟨a, ha⟩ ⟨b', hb'⟩).symm
    · exact (G.adj_comm _ _).trans
        (bipartiteSubgraph_adj_inr_inl G A' B' ⟨b, hb⟩ ⟨a', ha'⟩).symm
    · exact ⟨fun hadj ↦ False.elim (by simpa using hG hadj),
             fun hadj ↦ False.elim (bipartiteSubgraph_adj_inr_inr G A' B' _ _ hadj)⟩

/-- Bipartite specialization of `exists_induced_ratioAlmostRegular_of_card_edgeFinset_ge`: for
every `0 < ε < 1`, there exists `K > 0` depending only on `ε` such that for every `c > 0`,
every sufficiently large bipartite graph `G ≤ completeBipartiteGraph A B` with at least
`c * (|A| + |B|) ^ (1 + ε)` edges contains nonempty vertex subsets `A' ⊆ A` and `B' ⊆ B` such
that `bipartiteSubgraph G A' B'` is `K`-almost-regular, has at least
`(|A| + |B|) ^ ((ε / 2) * ((1 - ε) / (1 + ε)))` vertices, and has at least
`(2 * c / 5) * (#A' + #B') ^ (1 + ε)` edges. -/
theorem exists_bipartiteSubgraph_ratioAlmostRegular_of_card_edgeFinset_ge {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℝ}, 0 < c → ∃ N : ℕ,
      ∀ {A B : Type*} [Fintype A] [Fintype B] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph A B →
        N ≤ Fintype.card A + Fintype.card B →
        c * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ (1 + ε) ≤ (#G.edgeFinset : ℝ) →
        ∃ (A' : Finset A) (B' : Finset B), A'.Nonempty ∧ B'.Nonempty ∧
          ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ ((ε / 2) * ((1 - ε) / (1 + ε))) ≤
            ((#A' + #B' : ℕ) : ℝ) ∧
          (2 * c / 5) * ((#A' + #B' : ℕ) : ℝ) ^ (1 + ε) ≤
            (#(bipartiteSubgraph G A' B').edgeFinset : ℝ) ∧
          IsRatioAlmostRegular (bipartiteSubgraph G A' B') K := by
  obtain ⟨K, hK, hGen⟩ := exists_induced_ratioAlmostRegular_of_card_edgeFinset_ge hε0 hε1
  refine ⟨K, hK, fun {c} hc ↦ ?_⟩
  obtain ⟨N, hN⟩ := hGen hc
  refine ⟨N, fun {A B} _ _ G _ hG hn hE ↦ ?_⟩
  classical
  have hn_sum : N ≤ Fintype.card (A ⊕ B) := by rwa [Fintype.card_sum]
  have hE_sum : c * (Fintype.card (A ⊕ B) : ℝ) ^ (1 + ε) ≤ (#G.edgeFinset : ℝ) := by
    rwa [Fintype.card_sum]
  obtain ⟨S, hSne, hS_card, hS_edges, hS_reg⟩ := hN G hn_sum hE_sum
  let A' : Finset A := Finset.univ.filter fun a ↦ Sum.inl a ∈ S
  let B' : Finset B := Finset.univ.filter fun b ↦ Sum.inr b ∈ S
  let iso : bipartiteSubgraph G A' B' ≃g G.induce (S : Set (A ⊕ B)) :=
    bipartiteSubgraphIsoInduce hG
      (fun a ↦ by simp [A'])
      (fun b ↦ by simp [B'])
  have hcard : #A' + #B' = #S := by
    have hcongr : Fintype.card (A' ⊕ B') = Fintype.card S := Fintype.card_congr iso.toEquiv
    simpa only [Fintype.card_sum, Fintype.card_coe] using hcongr
  have hedge : #(bipartiteSubgraph G A' B').edgeFinset =
      #(G.induce (S : Set (A ⊕ B))).edgeFinset := iso.card_edgeFinset_eq
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hSne)
  have hedge_pos : 0 < #(bipartiteSubgraph G A' B').edgeFinset := by
    have hR : (0 : ℝ) < (#(bipartiteSubgraph G A' B').edgeFinset : ℝ) := by
      rw [hedge]
      exact lt_of_lt_of_le (by positivity) hS_edges
    exact_mod_cast hR
  have hne : A'.Nonempty ∧ B'.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.mp hedge_pos
    rcases e with ⟨x, y⟩
    rw [mem_edgeFinset, mem_edgeSet] at he
    rcases x with a | b <;> rcases y with a' | b'
    · exact False.elim (bipartiteSubgraph_adj_inl_inl G A' B' a a' he)
    · exact ⟨⟨a.1, a.2⟩, ⟨b'.1, b'.2⟩⟩
    · exact ⟨⟨a'.1, a'.2⟩, ⟨b.1, b.2⟩⟩
    · exact False.elim (bipartiteSubgraph_adj_inr_inr G A' B' b b' he)
  refine ⟨A', B', hne.1, hne.2, ?_, ?_, (isRatioAlmostRegular_iff_of_iso iso).mpr hS_reg⟩
  · rwa [← Fintype.card_sum, hcard]
  · rwa [hcard, hedge]

end BipartiteReduction

end Papers.arxiv_2401_11296
