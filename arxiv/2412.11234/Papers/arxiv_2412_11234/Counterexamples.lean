module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "New results for the
   detection of bicliques", arXiv:2412.11234, https://arxiv.org/abs/2412.11234. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11234.Algorithm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutations of False Claims in Section 4.3 (`arXiv:2412.11234`)

This module constructs concrete finite simple graphs (all connected, nonempty, and nontrivial)
satisfying every standing hypothesis of `main.tex`
(`arXiv:2412.11234`) and proves under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that four key compiled claims of Section 4.3 are false on general graphs:

## Main definitions

* `Papers.arxiv_2412_11234.c5Graph`: the connected, triangle-free `5`-cycle `C_5` on `Fin 5`.
* `Papers.arxiv_2412_11234.h7Graph`: a connected `7`-vertex graph on `Fin 7` in which `G_0 = H_7`
  and no maximum biclique of `G_0` contains `v_0`.
* `Papers.arxiv_2412_11234.kBip`: the connected complete bipartite graph `K_{Δ,Δ}` on
  `Fin (2 * Δ)`, for which `|V(G_{0,x})| = 2 * Δ` under every vertex ordering `σ`.
* `Papers.arxiv_2412_11234.countMaxInducedBicliques`: number of maximum induced bicliques of `G`.

## Main results

* `Papers.arxiv_2412_11234.not_lemma_vert` and
  `Papers.arxiv_2412_11234.not_lemma_vert_nonInduced`: disproofs of Lemma 1 (`\label{vert}`,
  `main.tex:122-125`) on `C_5` (both induced and non-induced).
* `Papers.arxiv_2412_11234.not_exists_maximumBiclique_mem_first`: strong disproof of Lemma 1 on
  `h7Graph`, showing that even the existential weakening fails (no maximum biclique of `G_0`
  contains `v_0`).
* `Papers.arxiv_2412_11234.not_lemma_atm1`: disproof of Lemma 3 (`\label{atm1}`,
  `main.tex:144-147`) on `C_5`.
* `Papers.arxiv_2412_11234.not_corollary_main`: disproof of Corollary 1 (`\label{main}`,
  `main.tex:156-159`) on `C_5`.
* `Papers.arxiv_2412_11234.not_sum_countMaxBicliques_Gi_eq`: disproof of the Corollary-1-based
  counting sum in the proof of Theorem 3 (`main.tex:233`) on `C_5`.
* `Papers.arxiv_2412_11234.not_theorem_algcom` and
  `Papers.arxiv_2412_11234.not_theorem_algcom_exists_ordering`: disproofs of Theorem 2
  (`\label{algcom}`, `main.tex:207-210`) for every `c > 1` via `K_{Δ,Δ}`.
* `Papers.arxiv_2412_11234.standing_hypotheses_nonvacuity`: unconditional non-vacuity witness
  verifying that all standing hypotheses are jointly inhabited on `c5Graph`, `h7Graph`, and
  `kBip 3`.
-/

public section

open Finset SimpleGraph Filter Topology

namespace Papers.arxiv_2412_11234

section C5Counterexample

/-- The `5`-cycle `C_5` on `Fin 5` with edges `0-1-2-3-4-0`. -/
def c5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u - v = 1) ∨ (v - u = 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

instance instDecidableRelC5 : DecidableRel c5Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u - v = 1) ∨ (v - u = 1)))

/-- `c5Graph` is connected. -/
theorem c5Graph_connected : c5Graph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 5, c5Graph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide : c5Graph.Adj 0 1)
    · exact (SimpleGraph.Adj.reachable (by decide : c5Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : c5Graph.Adj 1 2))
    · exact (SimpleGraph.Adj.reachable (by decide : c5Graph.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : c5Graph.Adj 4 3))
    · exact SimpleGraph.Adj.reachable (by decide : c5Graph.Adj 0 4)
  exact (h0 u).symm.trans (h0 v)

private lemma c5Graph_no_triangle :
    ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      ¬ (c5Graph.Adj a b ∧ c5Graph.Adj a c ∧ c5Graph.Adj b c) := by
  decide

/-- `c5Graph` is triangle-free. -/
theorem c5Graph_cliqueFree_three : c5Graph.CliqueFree 3 := by
  intro s hs
  obtain ⟨hpair, hcard⟩ := hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  exact c5Graph_no_triangle a b c hab hac hbc
    ⟨hpair (by simp) (by simp) hab, hpair (by simp) (by simp) hac,
      hpair (by simp) (by simp) hbc⟩

/-- Every vertex of `c5Graph` has degree `2`. -/
theorem c5Graph_degree (v : Fin 5) : c5Graph.degree v = 2 := by
  fin_cases v <;> decide

private lemma c5Graph_no_k22 :
    ∀ x₁ x₂ y₁ y₂ : Fin 5, x₁ ≠ x₂ → y₁ ≠ y₂ →
      ¬ (c5Graph.Adj x₁ y₁ ∧ c5Graph.Adj x₁ y₂ ∧ c5Graph.Adj x₂ y₁ ∧ c5Graph.Adj x₂ y₂) := by
  decide

/-- Every non-induced biclique pair `(X, Y)` of `c5Graph` satisfies `|X| + |Y| ≤ 3`. -/
theorem c5Graph_nonInduced_card_le_three {X Y : Finset (Fin 5)}
    (hXY : IsNonInducedBicliquePair c5Graph X Y) :
    X.card + Y.card ≤ 3 := by
  obtain ⟨x₀, hx₀⟩ := hXY.left_nonempty
  obtain ⟨y₀, hy₀⟩ := hXY.right_nonempty
  have hXle : X.card ≤ 2 := by
    have hsub : X ⊆ c5Graph.neighborFinset y₀ := fun x hx ↦
      (SimpleGraph.mem_neighborFinset c5Graph y₀ x).mpr (hXY.complete hx hy₀).symm
    calc X.card ≤ (c5Graph.neighborFinset y₀).card := Finset.card_le_card hsub
      _ = c5Graph.degree y₀ := c5Graph.card_neighborFinset_eq_degree y₀
      _ = 2 := c5Graph_degree y₀
  have hYle : Y.card ≤ 2 := by
    have hsub : Y ⊆ c5Graph.neighborFinset x₀ := fun y hy ↦
      (SimpleGraph.mem_neighborFinset c5Graph x₀ y).mpr (hXY.complete hx₀ hy)
    calc Y.card ≤ (c5Graph.neighborFinset x₀).card := Finset.card_le_card hsub
      _ = c5Graph.degree x₀ := c5Graph.card_neighborFinset_eq_degree x₀
      _ = 2 := c5Graph_degree x₀
  by_contra hgt
  have hX2 : X.card = 2 := by omega
  have hY2 : Y.card = 2 := by omega
  obtain ⟨x₁, x₂, hx12, rfl⟩ := Finset.card_eq_two.mp hX2
  obtain ⟨y₁, y₂, hy12, rfl⟩ := Finset.card_eq_two.mp hY2
  exact c5Graph_no_k22 x₁ x₂ y₁ y₂ hx12 hy12
    ⟨hXY.complete (by simp) (by simp), hXY.complete (by simp) (by simp),
      hXY.complete (by simp) (by simp), hXY.complete (by simp) (by simp)⟩

/-- Every induced biclique of `c5Graph` has at most `3` vertices. -/
theorem c5Graph_inducedBiclique_card_le_three {B : Finset (Fin 5)}
    (hB : IsInducedBiclique c5Graph B) : B.card ≤ 3 := by
  obtain ⟨X, Y, hX, hY, hBXY, _, _, hcomp⟩ := isInducedBiclique_iff.mp hB
  have hpair : IsNonInducedBicliquePair c5Graph X Y :=
    isNonInducedBicliquePair_iff.mpr ⟨hX, hY, hcomp⟩
  have hBeq : B = X ∪ Y := Finset.coe_injective (by simpa [Finset.coe_union] using hBXY)
  rw [hBeq, Finset.card_union_of_disjoint hpair.disjoint]
  exact c5Graph_nonInduced_card_le_three hpair

/-- Under the identity ordering on `C_5`, `V(G_0) = V(C_5)`. -/
theorem c5Graph_subVerts_zero :
    subVerts c5Graph (Equiv.refl (Fin 5)) 0 = Finset.univ := by
  ext w
  simp only [Finset.mem_univ, iff_true, mem_subVerts_iff, Equiv.refl_apply, Equiv.refl_symm,
    Fin.zero_le, true_and]
  fin_cases w
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (dist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩))
  · exact Or.inr (Or.inr (dist_eq_two_iff.mpr ⟨by decide, by decide, ⟨4, by decide, by decide⟩⟩))
  · exact Or.inr (Or.inl (by decide))

/-- Under the identity ordering on `C_5`, `{1, 2, 3} ⊆ V(G_1)`. -/
theorem c5Graph_triple_subset_subVerts_one :
    ({1, 2, 3} : Finset (Fin 5)) ⊆ subVerts c5Graph (Equiv.refl (Fin 5)) 1 := by
  intro w hw
  rw [mem_subVerts_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨by decide,
      dist_eq_two_iff.mpr ⟨by decide, by decide, ⟨2, by decide, by decide⟩⟩⟩)

/-- `{1, 2, 3}` (bipartition `{1, 3}` and `{2}`) is a maximum induced biclique of `C_5`. -/
theorem c5Graph_triple_isMaximum :
    IsMaximumInducedBiclique c5Graph ({1, 2, 3} : Finset (Fin 5)) := by
  refine isMaximumInducedBiclique_iff.mpr ⟨?_, fun B' hB' ↦ ?_⟩
  · refine isInducedBiclique_iff.mpr ⟨{1, 3}, {2}, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · ext w; fin_cases w <;> simp
    · intro a ha b hb _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    · intro a ha b hb _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      subst ha; subst hb; decide
    · intro a ha b hb
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> subst hb <;> decide
  · exact (c5Graph_inducedBiclique_card_le_three hB').trans (by decide)

/-- The minimum rank of `{1, 2, 3}` under the identity ordering on `Fin 5` is `1`. -/
theorem c5Graph_triple_minRank :
    minRank (Equiv.refl (Fin 5)) ({1, 2, 3} : Finset (Fin 5)) (by decide) = 1 := by
  apply le_antisymm
  · exact minRank_le (Equiv.refl (Fin 5)) (by decide) (by simp)
  · have hmem : minRank (Equiv.refl (Fin 5)) ({1, 2, 3} : Finset (Fin 5)) (by decide) ∈
        ({1, 2, 3} : Finset (Fin 5)) :=
      symm_minRank_mem (Equiv.refl (Fin 5)) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> decide

/-- Disproof of Lemma 1 (`\label{vert}`, `main.tex:122-125`): on the connected `5`-cycle `C_5`
under the identity ordering, `{1, 2, 3}` is a maximum induced biclique of `G_0 = C_5` that does
not contain `v_0 = 0`. -/
theorem not_lemma_vert :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
      (i : Fin n) (B : Finset (subVerts G σ i)),
      IsMaximumInducedBiclique (inducedGi G σ i) B →
        ⟨σ.symm i, self_mem_subVerts G σ i⟩ ∈ B) := by
  intro hall
  let σ : Fin 5 ≃ Fin 5 := Equiv.refl (Fin 5)
  have hsub : ({1, 2, 3} : Finset (Fin 5)) ⊆ subVerts c5Graph σ 0 := by
    rw [c5Graph_subVerts_zero]; exact Finset.subset_univ _
  have hmax : IsMaximumInducedBiclique (inducedGi c5Graph σ 0)
      (({1, 2, 3} : Finset (Fin 5)).subtype (· ∈ subVerts c5Graph σ 0)) := by
    refine isMaximumInducedBiclique_iff.mpr
      ⟨c5Graph_triple_isMaximum.isInduced.subtype_of_subset hsub, fun B' hB' ↦ ?_⟩
    have hmap : IsInducedBiclique c5Graph (B'.map (Function.Embedding.subtype _)) :=
      hB'.map_subtype
    have hle := c5Graph_triple_isMaximum.card_le hmap
    rw [Finset.card_map] at hle
    rwa [card_subtype_of_subset hsub]
  have h0in := hall 5 c5Graph σ 0 _ hmax
  have h0mem : (0 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) := Finset.mem_subtype.mp h0in
  exact absurd h0mem (by decide)

/-- Non-induced variant of the disproof of Lemma 1 (`\label{vert}`, `main.tex:122-125`):
even for non-induced bicliques, `({1, 3}, {2})` is a maximum non-induced biclique of `G_0 = C_5`
that omits `v_0 = 0`. -/
theorem not_lemma_vert_nonInduced :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
      (i : Fin n) (X Y : Finset (subVerts G σ i)),
      IsNonInducedBicliquePair (inducedGi G σ i) X Y →
        (∀ X' Y' : Finset (subVerts G σ i),
          IsNonInducedBicliquePair (inducedGi G σ i) X' Y' →
            X'.card + Y'.card ≤ X.card + Y.card) →
        ⟨σ.symm i, self_mem_subVerts G σ i⟩ ∈ X ∨
          ⟨σ.symm i, self_mem_subVerts G σ i⟩ ∈ Y) := by
  intro hall
  let σ : Fin 5 ≃ Fin 5 := Equiv.refl (Fin 5)
  have hsubX : ({1, 3} : Finset (Fin 5)) ⊆ subVerts c5Graph σ 0 := by
    rw [c5Graph_subVerts_zero]; exact Finset.subset_univ _
  have hsubY : ({2} : Finset (Fin 5)) ⊆ subVerts c5Graph σ 0 := by
    rw [c5Graph_subVerts_zero]; exact Finset.subset_univ _
  let X₀ := ({1, 3} : Finset (Fin 5)).subtype (· ∈ subVerts c5Graph σ 0)
  let Y₀ := ({2} : Finset (Fin 5)).subtype (· ∈ subVerts c5Graph σ 0)
  have hpair : IsNonInducedBicliquePair (inducedGi c5Graph σ 0) X₀ Y₀ := by
    refine isNonInducedBicliquePair_iff.mpr
      ⟨⟨⟨1, hsubX (by simp)⟩, Finset.mem_subtype.mpr (by simp)⟩,
        ⟨⟨2, hsubY (by simp)⟩, Finset.mem_subtype.mpr (by simp)⟩, fun a ha b hb ↦ ?_⟩
    have ha' : a.1 ∈ ({1, 3} : Finset (Fin 5)) := Finset.mem_subtype.mp ha
    have hb' : b.1 ∈ ({2} : Finset (Fin 5)) := Finset.mem_subtype.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with ha1 | ha3
    · change c5Graph.Adj a.1 b.1; rw [ha1, hb']; decide
    · change c5Graph.Adj a.1 b.1; rw [ha3, hb']; decide
  have hmax : ∀ X' Y' : Finset (subVerts c5Graph σ 0),
      IsNonInducedBicliquePair (inducedGi c5Graph σ 0) X' Y' →
        X'.card + Y'.card ≤ X₀.card + Y₀.card := by
    intro X' Y' hXY'
    have hmap : IsNonInducedBicliquePair c5Graph
        (X'.map (Function.Embedding.subtype _)) (Y'.map (Function.Embedding.subtype _)) := by
      refine isNonInducedBicliquePair_iff.mpr ⟨hXY'.left_nonempty.map, hXY'.right_nonempty.map,
        fun u hu v hv ↦ ?_⟩
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      exact hXY'.complete hu' hv'
    have hle := c5Graph_nonInduced_card_le_three hmap
    rw [Finset.card_map, Finset.card_map] at hle
    rw [card_subtype_of_subset hsubX, card_subtype_of_subset hsubY]
    exact hle.trans (by decide)
  have h0 := hall 5 c5Graph σ 0 X₀ Y₀ hpair hmax
  rcases h0 with h0X | h0Y
  · exact absurd (Finset.mem_subtype.mp h0X) (by decide)
  · exact absurd (Finset.mem_subtype.mp h0Y) (by decide)

/-- Disproof of Lemma 3 (`\label{atm1}`, `main.tex:144-147`): on `C_5` under the identity
ordering, the maximum induced biclique `{1, 2, 3}` has lowest-ranked vertex `1`, yet is still
an induced subgraph of `G_0` (`0 ≠ 1`). -/
theorem not_lemma_atm1 :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
      (B : Finset (Fin n)) (hB : IsMaximumInducedBiclique G B) (j : Fin n),
      j ≠ minRank σ B hB.isInduced.nonempty → ¬ (B ⊆ subVerts G σ j)) := by
  intro hall
  let σ : Fin 5 ≃ Fin 5 := Equiv.refl (Fin 5)
  have hne : (0 : Fin 5) ≠ minRank σ ({1, 2, 3} : Finset (Fin 5))
      c5Graph_triple_isMaximum.isInduced.nonempty := by
    rw [c5Graph_triple_minRank]
    decide
  have hsub : ({1, 2, 3} : Finset (Fin 5)) ⊆ subVerts c5Graph σ 0 := by
    rw [c5Graph_subVerts_zero]; exact Finset.subset_univ _
  exact hall 5 c5Graph σ {1, 2, 3} c5Graph_triple_isMaximum 0 hne hsub

/-- Disproof of Corollary 1 (`\label{main}`, `main.tex:156-159`): on `C_5` under the identity
ordering, the maximum induced biclique `{1, 2, 3}` is an induced subgraph of both `G_0` and
`G_1`, not of a unique `G_i`. -/
theorem not_corollary_main :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
      (B : Finset (Fin n)),
      IsMaximumInducedBiclique G B → ∃! i : Fin n, B ⊆ subVerts G σ i) := by
  intro hall
  let σ : Fin 5 ≃ Fin 5 := Equiv.refl (Fin 5)
  obtain ⟨i, _, huniq⟩ := hall 5 c5Graph σ {1, 2, 3} c5Graph_triple_isMaximum
  have hsub0 : ({1, 2, 3} : Finset (Fin 5)) ⊆ subVerts c5Graph σ 0 := by
    rw [c5Graph_subVerts_zero]; exact Finset.subset_univ _
  have h0 : (0 : Fin 5) = i := huniq 0 hsub0
  have h1 : (1 : Fin 5) = i := huniq 1 c5Graph_triple_subset_subVerts_one
  exact absurd (h0.trans h1.symm) (by decide)

/-- The number of maximum induced bicliques of a finite simple graph `G`. -/
noncomputable def countMaxInducedBicliques {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (IsMaximumInducedBiclique G)).card

/-- Disproof of the Corollary-1-based counting formula in the proof of Theorem 3
(`main.tex:233`): on `C_5` under the identity ordering, summing `countMaxInducedBicliques (G_i)`
over `i : Fin 5` strictly exceeds `countMaxInducedBicliques C_5`. -/
theorem not_sum_countMaxBicliques_Gi_eq :
    let σ : Fin 5 ≃ Fin 5 := Equiv.refl (Fin 5)
    ∑ i : Fin 5, countMaxInducedBicliques (inducedGi c5Graph σ i) ≠
      countMaxInducedBicliques c5Graph := by
  intro σ
  classical
  have hG0_eq : countMaxInducedBicliques (inducedGi c5Graph σ 0) =
      countMaxInducedBicliques c5Graph := by
    simp only [countMaxInducedBicliques]
    refine Finset.card_bij (fun B _ ↦ B.map (Function.Embedding.subtype _))
      (fun B hB ↦ ?_) (fun B₁ _ B₂ _ h ↦ ?_) (fun B hB ↦ ?_)
    · have hBmax := (Finset.mem_filter.mp hB).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMaximumInducedBiclique_iff.mpr
        ⟨hBmax.isInduced.map_subtype, fun B' hB' ↦ ?_⟩⟩
      have hsub : B' ⊆ subVerts c5Graph σ 0 := by
        rw [c5Graph_subVerts_zero]; exact Finset.subset_univ _
      have hle := hBmax.card_le (hB'.subtype_of_subset hsub)
      rw [card_subtype_of_subset hsub] at hle
      simpa only [Finset.card_map] using hle
    · exact Finset.map_injective (Function.Embedding.subtype _) h
    · have hBmax := (Finset.mem_filter.mp hB).2
      have hsub : B ⊆ subVerts c5Graph σ 0 := by
        rw [c5Graph_subVerts_zero]; exact Finset.subset_univ _
      refine ⟨B.subtype (· ∈ subVerts c5Graph σ 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ?_⟩
      · refine isMaximumInducedBiclique_iff.mpr ⟨hBmax.isInduced.subtype_of_subset hsub,
          fun B' hB' ↦ ?_⟩
        have hle := hBmax.card_le hB'.map_subtype
        rw [Finset.card_map] at hle
        rwa [card_subtype_of_subset hsub]
      · ext v
        simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hsub hv, hv⟩⟩
  have hG1_pos : 1 ≤ countMaxInducedBicliques (inducedGi c5Graph σ 1) := by
    simp only [countMaxInducedBicliques]
    refine Finset.card_pos.mpr ⟨({1, 2, 3} : Finset (Fin 5)).subtype (· ∈ subVerts c5Graph σ 1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMaximumInducedBiclique_iff.mpr
        ⟨c5Graph_triple_isMaximum.isInduced.subtype_of_subset c5Graph_triple_subset_subVerts_one,
          fun B' hB' ↦ ?_⟩⟩⟩
    have hle := c5Graph_triple_isMaximum.card_le hB'.map_subtype
    rw [Finset.card_map] at hle
    rwa [card_subtype_of_subset c5Graph_triple_subset_subVerts_one]
  have hsum_ge : countMaxInducedBicliques (inducedGi c5Graph σ 0) +
      countMaxInducedBicliques (inducedGi c5Graph σ 1) ≤
      ∑ i : Fin 5, countMaxInducedBicliques (inducedGi c5Graph σ i) := by
    have hpair_sub : ({0, 1} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Fin 5 ↦ countMaxInducedBicliques (inducedGi c5Graph σ i))
      hpair_sub (fun _ _ _ ↦ Nat.zero_le _)
    simpa [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)] using hle
  omega

end C5Counterexample

section H7StrongCounterexample

/-- Directed edge indicator for the `7`-vertex counterexample graph `H_7`. -/
def h7DirEdge (u v : Fin 7) : Bool :=
  match u.val, v.val with
  | 0, 1 | 0, 2 | 1, 3 | 1, 4 | 2, 5 | 2, 6 | 3, 5 | 3, 6 | 4, 5 | 4, 6 => true
  | _, _ => false

/-- Concrete `7`-vertex connected graph `H_7` on `Fin 7`:
`0` is adjacent to `{1, 2}`; `1` is adjacent to `{0, 3, 4}`; `2` is adjacent to `{0, 5, 6}`;
and `{3, 4}` is complete to `{5, 6}`. Here `G_0 = H_7` has maximum biclique size `5`, while
every induced biclique containing `0` has size at most `4`. -/
def h7Graph : SimpleGraph (Fin 7) where
  Adj u v := (h7DirEdge u v || h7DirEdge v u) = true
  symm := ⟨fun _ _ h ↦ by simp only [Bool.or_eq_true] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [h7DirEdge] at h⟩

instance instDecidableRelH7 : DecidableRel h7Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((h7DirEdge u v || h7DirEdge v u) = true))

/-- `h7Graph` is connected. -/
theorem h7Graph_connected : h7Graph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 7, h7Graph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 0 1)
    · exact SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 0 2)
    · exact (SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 1 3))
    · exact (SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 1 4))
    · exact (SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 2 5))
    · exact (SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : h7Graph.Adj 2 6))
  exact (h0 u).symm.trans (h0 v)

/-- Under the identity ordering on `h7Graph`, `V(G_0) = V(H_7)`. -/
theorem h7Graph_subVerts_zero :
    subVerts h7Graph (Equiv.refl (Fin 7)) 0 = Finset.univ := by
  ext w
  simp only [Finset.mem_univ, iff_true, mem_subVerts_iff, Equiv.refl_apply, Equiv.refl_symm,
    Fin.zero_le, true_and]
  fin_cases w
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (dist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩))
  · exact Or.inr (Or.inr (dist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩))
  · exact Or.inr (Or.inr (dist_eq_two_iff.mpr ⟨by decide, by decide, ⟨2, by decide, by decide⟩⟩))
  · exact Or.inr (Or.inr (dist_eq_two_iff.mpr ⟨by decide, by decide, ⟨2, by decide, by decide⟩⟩))

/-- `{1, 3, 4, 5, 6}` (bipartition `{1, 5, 6}` and `{3, 4}`) is a `5`-vertex induced biclique of
`h7Graph`. -/
theorem h7Graph_five_isInducedBiclique :
    IsInducedBiclique h7Graph ({1, 3, 4, 5, 6} : Finset (Fin 7)) := by
  refine isInducedBiclique_iff.mpr ⟨{1, 5, 6}, {3, 4}, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · ext w; fin_cases w <;> simp
  · intro a ha b hb _
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
  · intro a ha b hb _
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · intro a ha b hb
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Every induced biclique of `h7Graph` containing `0` has at most `4` vertices. -/
theorem h7Graph_card_le_four_of_zero_mem {B : Finset (Fin 7)}
    (hB : IsInducedBiclique h7Graph B) (h0 : (0 : Fin 7) ∈ B) : B.card ≤ 4 := by
  obtain ⟨X, Y, hX, hY, hBXY, _, _, hcomp⟩ := isInducedBiclique_iff.mp hB
  have hbound : ∀ {A C : Finset (Fin 7)},
      (B : Set (Fin 7)) = (A : Set (Fin 7)) ∪ (C : Set (Fin 7)) →
      C.Nonempty → (0 : Fin 7) ∈ A →
      h7Graph.IsCompleteBetween (A : Set (Fin 7)) (C : Set (Fin 7)) →
      B.card ≤ 4 := by
    intro A C hBAC hC h0A hAC
    have hBeq : B = A ∪ C := Finset.coe_injective (by simpa [Finset.coe_union] using hBAC)
    have hdisj : Disjoint A C := Finset.disjoint_coe.mp hAC.disjoint
    rw [hBeq, Finset.card_union_of_disjoint hdisj]
    have hCsub : C ⊆ ({1, 2} : Finset (Fin 7)) := by
      intro y hy
      have hadj : h7Graph.Adj 0 y := hAC h0A hy
      revert hadj
      fin_cases y <;> decide
    have h12 : (1 : Fin 7) ∈ C ∨ (2 : Fin 7) ∈ C := by
      obtain ⟨y, hy⟩ := hC
      have := hCsub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hy
    by_cases h1 : (1 : Fin 7) ∈ C
    · by_cases h2 : (2 : Fin 7) ∈ C
      · have hAsub : A ⊆ ({0} : Finset (Fin 7)) := by
          intro x hx
          have h1x : h7Graph.Adj x 1 := hAC hx h1
          have h2x : h7Graph.Adj x 2 := hAC hx h2
          revert h1x h2x
          fin_cases x <;> decide
        have hAcard : A.card ≤ 1 := (Finset.card_le_card hAsub).trans (by decide)
        have hCcard : C.card ≤ 2 := (Finset.card_le_card hCsub).trans (by decide)
        omega
      · have hCeq : C ⊆ ({1} : Finset (Fin 7)) := by
          intro y hy
          have := hCsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · rfl
          · exact (h2 hy).elim
        have hAsub : A ⊆ ({0, 3, 4} : Finset (Fin 7)) := by
          intro x hx
          have h1x : h7Graph.Adj x 1 := hAC hx h1
          revert h1x
          fin_cases x <;> decide
        have hAcard : A.card ≤ 3 := (Finset.card_le_card hAsub).trans (by decide)
        have hCcard : C.card ≤ 1 := (Finset.card_le_card hCeq).trans (by decide)
        omega
    · have h2 : (2 : Fin 7) ∈ C := h12.resolve_left h1
      have hCeq : C ⊆ ({2} : Finset (Fin 7)) := by
        intro y hy
        have := hCsub hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · exact (h1 hy).elim
        · rfl
      have hAsub : A ⊆ ({0, 5, 6} : Finset (Fin 7)) := by
        intro x hx
        have h2x : h7Graph.Adj x 2 := hAC hx h2
        revert h2x
        fin_cases x <;> decide
      have hAcard : A.card ≤ 3 := (Finset.card_le_card hAsub).trans (by decide)
      have hCcard : C.card ≤ 1 := (Finset.card_le_card hCeq).trans (by decide)
      omega
  have h0XY : (0 : Fin 7) ∈ (X : Set (Fin 7)) ∨ (0 : Fin 7) ∈ (Y : Set (Fin 7)) := by
    have : (0 : Fin 7) ∈ (B : Set (Fin 7)) := h0
    rwa [hBXY] at this
  rcases h0XY with h0X | h0Y
  · exact hbound hBXY hY h0X hcomp
  · exact hbound (by rw [hBXY, Set.union_comm]) hX h0Y hcomp.symm

/-- Strong disproof of Lemma 1 (`\label{vert}`, `main.tex:122-125`): on the connected `7`-vertex
graph `H_7`, `G_0 = H_7` possesses a maximum induced biclique, yet **no** maximum induced
biclique of `G_0` contains `v_0 = 0`. -/
theorem not_exists_maximumBiclique_mem_first :
    let σ : Fin 7 ≃ Fin 7 := Equiv.refl (Fin 7)
    (∃ B : Finset (subVerts h7Graph σ 0), IsMaximumInducedBiclique (inducedGi h7Graph σ 0) B) ∧
      ¬ (∃ B : Finset (subVerts h7Graph σ 0),
        IsMaximumInducedBiclique (inducedGi h7Graph σ 0) B ∧
          ⟨σ.symm 0, self_mem_subVerts h7Graph σ 0⟩ ∈ B) := by
  intro σ
  have hsub5 : ({1, 3, 4, 5, 6} : Finset (Fin 7)) ⊆ subVerts h7Graph σ 0 := by
    rw [h7Graph_subVerts_zero]; exact Finset.subset_univ _
  constructor
  · have hedge : ∃ u v : subVerts h7Graph σ 0, (inducedGi h7Graph σ 0).Adj u v :=
      ⟨⟨1, hsub5 (by simp)⟩, ⟨3, hsub5 (by simp)⟩, by change h7Graph.Adj 1 3; decide⟩
    exact exists_isMaximumInducedBiclique_of_exists_adj hedge
  · rintro ⟨B, hBmax, h0in⟩
    have hBmap : IsInducedBiclique h7Graph (B.map (Function.Embedding.subtype _)) :=
      hBmax.isInduced.map_subtype
    have h0map : (0 : Fin 7) ∈ B.map (Function.Embedding.subtype _) :=
      Finset.mem_map.mpr ⟨⟨0, self_mem_subVerts h7Graph σ 0⟩, h0in, rfl⟩
    have hle4 : (B.map (Function.Embedding.subtype _)).card ≤ 4 :=
      h7Graph_card_le_four_of_zero_mem hBmap h0map
    have hge5 : (({1, 3, 4, 5, 6} : Finset (Fin 7)).subtype (· ∈ subVerts h7Graph σ 0)).card ≤
        B.card :=
      hBmax.card_le (h7Graph_five_isInducedBiclique.subtype_of_subset hsub5)
    rw [Finset.card_map] at hle4
    rw [card_subtype_of_subset hsub5] at hge5
    have hcard5 : ({1, 3, 4, 5, 6} : Finset (Fin 7)).card = 5 := by decide
    omega

end H7StrongCounterexample

section Theorem2Counterexample

/-- Complete bipartite graph `K_{Δ,Δ}` on `Fin (2 * Δ)` with parts `{u | u < Δ}` and
`{u | Δ ≤ u}`. -/
def kBip (Δ : ℕ) : SimpleGraph (Fin (2 * Δ)) where
  Adj u v := (u.val < Δ ∧ Δ ≤ v.val) ∨ (Δ ≤ u.val ∧ v.val < Δ)
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance instDecidableRelKBip (Δ : ℕ) : DecidableRel (kBip Δ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val < Δ ∧ Δ ≤ v.val) ∨ (Δ ≤ u.val ∧ v.val < Δ)))

/-- `kBip Δ` is connected whenever `0 < Δ`. -/
theorem kBip_connected {Δ : ℕ} (hΔ : 0 < Δ) : (kBip Δ).Connected := by
  have : Nonempty (Fin (2 * Δ)) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  let z₀ : Fin (2 * Δ) := ⟨0, by omega⟩
  let z₁ : Fin (2 * Δ) := ⟨Δ, by omega⟩
  have hz : (kBip Δ).Adj z₀ z₁ := Or.inl ⟨hΔ, le_rfl⟩
  have hreach : ∀ w : Fin (2 * Δ), (kBip Δ).Reachable z₀ w := by
    intro w
    by_cases hw : w.val < Δ
    · exact (SimpleGraph.Adj.reachable hz).trans
        (SimpleGraph.Adj.reachable (Or.inr ⟨le_rfl, hw⟩ : (kBip Δ).Adj z₁ w))
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨hΔ, Nat.le_of_not_lt hw⟩ : (kBip Δ).Adj z₀ w)
  exact (hreach u).symm.trans (hreach v)

/-- Every vertex of `kBip Δ` has degree `Δ`. -/
theorem kBip_degree (Δ : ℕ) (v : Fin (2 * Δ)) : (kBip Δ).degree v = Δ := by
  suffices h : ((kBip Δ).neighborFinset v).card = (Finset.univ : Finset (Fin Δ)).card by
    simpa [(kBip Δ).card_neighborFinset_eq_degree v] using h
  by_cases hv : v.val < Δ
  · refine Finset.card_bij (fun (w : Fin (2 * Δ)) _ ↦ (⟨w.val - Δ, by omega⟩ : Fin Δ))
      (fun _ _ ↦ Finset.mem_univ _) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun k _ ↦ ?_)
    · have h1 := (SimpleGraph.mem_neighborFinset (kBip Δ) v w₁).mp hw₁
      have h2 := (SimpleGraph.mem_neighborFinset (kBip Δ) v w₂).mp hw₂
      have hw1 : Δ ≤ w₁.val := by rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hw2 : Δ ≤ w₂.val := by rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hval : w₁.val - Δ = w₂.val - Δ := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · refine ⟨⟨Δ + k.val, by omega⟩, (SimpleGraph.mem_neighborFinset (kBip Δ) v _).mpr ?_,
        Fin.ext (by simp)⟩
      exact Or.inl ⟨hv, Nat.le_add_right Δ k.val⟩
  · have hvge : Δ ≤ v.val := Nat.le_of_not_lt hv
    refine Finset.card_bij (fun (w : Fin (2 * Δ)) hw ↦
        (⟨w.val, by
          have h := (SimpleGraph.mem_neighborFinset (kBip Δ) v w).mp hw
          rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> omega⟩ : Fin Δ))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun w₁ _ w₂ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin Δ → ℕ) heq))
      (fun k _ ↦ ?_)
    refine ⟨⟨k.val, by omega⟩, (SimpleGraph.mem_neighborFinset (kBip Δ) v _).mpr ?_,
      Fin.ext rfl⟩
    exact Or.inr ⟨hvge, k.isLt⟩

/-- `kBip Δ` has maximum degree `Δ` whenever `0 < Δ`. -/
theorem kBip_maxDegree {Δ : ℕ} (hΔ : 0 < Δ) : (kBip Δ).maxDegree = Δ := by
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rw [kBip_degree Δ v]
  · let v₀ : Fin (2 * Δ) := ⟨0, by omega⟩
    have h := (kBip Δ).degree_le_maxDegree v₀
    rwa [kBip_degree Δ v₀] at h

/-- Sharpness of `|V(G_{i,k})| ≤ 2 * Δ`: for `K_{Δ,Δ}` (`0 < Δ`), under **every** vertex ordering
`σ : Fin (2 * Δ) ≃ Fin (2 * Δ)` and for **every** neighbor `x` of the first vertex `v_0`,
`V(G_{0,x}) = V(K_{Δ,Δ})`, so `|V(G_{0,x})| = 2 * Δ`. -/
theorem kBip_subVertsPair_zero_eq_univ {Δ : ℕ} (hΔ : 0 < Δ)
    (σ : Fin (2 * Δ) ≃ Fin (2 * Δ)) {x : Fin (2 * Δ)}
    (hx : (kBip Δ).Adj (σ.symm ⟨0, by omega⟩) x) :
    subVertsPair (kBip Δ) σ ⟨0, by omega⟩ x = Finset.univ := by
  let i₀ : Fin (2 * Δ) := ⟨0, by omega⟩
  set v := σ.symm i₀
  ext w
  simp only [Finset.mem_univ, iff_true, mem_subVertsPair_iff]
  have hle : i₀ ≤ σ w := Nat.zero_le (σ w).val
  by_cases hwv : w = v
  · exact Or.inl hwv
  · by_cases hadj : (kBip Δ).Adj v w
    · exact Or.inr (Or.inl ⟨hle, hadj⟩)
    · right; right
      have hxw : (kBip Δ).Adj x w := by
        rcases hx with ⟨hv, hxge⟩ | ⟨hvge, hxlt⟩
        · have hwlt : w.val < Δ := by
            by_contra h
            exact hadj (Or.inl ⟨hv, Nat.le_of_not_lt h⟩)
          exact Or.inr ⟨hxge, hwlt⟩
        · have hwge : Δ ≤ w.val := by
            by_contra h
            exact hadj (Or.inr ⟨hvge, Nat.lt_of_not_ge h⟩)
          exact Or.inl ⟨hxlt, hwge⟩
      refine ⟨hle, hxw, dist_eq_two_iff.mpr ⟨Ne.symm hwv, hadj, ⟨x, hx, hxw⟩⟩⟩

/-- Lower bound on `algo1OracleTime` for `K_{Δ,Δ}` under **every** vertex ordering `σ`:
for any `c ≥ 0` and `0 < Δ`, the `i = 0` iteration alone incurs oracle time `Δ * c^(2 * Δ)`. -/
theorem kBip_algo1OracleTime_ge {Δ : ℕ} (hΔ : 0 < Δ)
    (σ : Fin (2 * Δ) ≃ Fin (2 * Δ)) {c : ℝ} (hc : 0 ≤ c) :
    (Δ : ℝ) * c ^ (2 * Δ) ≤ algo1OracleTime (kBip Δ) σ (fun m ↦ c ^ m) := by
  rw [algo1OracleTime_eq_sum]
  let i₀ : Fin (2 * Δ) := ⟨0, by omega⟩
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (2 * Δ))),
      0 ≤ ∑ x ∈ (kBip Δ).neighborFinset (σ.symm i), c ^ (subVertsPair (kBip Δ) σ i x).card := by
    intro i _
    exact Finset.sum_nonneg fun x _ ↦ pow_nonneg hc _
  have hsingle : ∑ x ∈ (kBip Δ).neighborFinset (σ.symm i₀),
        c ^ (subVertsPair (kBip Δ) σ i₀ x).card ≤
      ∑ i : Fin (2 * Δ), ∑ x ∈ (kBip Δ).neighborFinset (σ.symm i),
        c ^ (subVertsPair (kBip Δ) σ i x).card :=
    Finset.single_le_sum hnonneg (Finset.mem_univ i₀)
  have heval : ∑ x ∈ (kBip Δ).neighborFinset (σ.symm i₀),
        c ^ (subVertsPair (kBip Δ) σ i₀ x).card = (Δ : ℝ) * c ^ (2 * Δ) := by
    have hcongr : ∑ x ∈ (kBip Δ).neighborFinset (σ.symm i₀),
          c ^ (subVertsPair (kBip Δ) σ i₀ x).card =
        ∑ _x ∈ (kBip Δ).neighborFinset (σ.symm i₀), c ^ (2 * Δ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hadj : (kBip Δ).Adj (σ.symm i₀) x :=
        (SimpleGraph.mem_neighborFinset (kBip Δ) (σ.symm i₀) x).mp hx
      rw [kBip_subVertsPair_zero_eq_univ hΔ σ hadj, Finset.card_univ, Fintype.card_fin]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, (kBip Δ).card_neighborFinset_eq_degree,
      kBip_degree Δ]
  exact heval ▸ hsingle

/-- Strong disproof of Theorem 2 (`\label{algcom}`, `main.tex:207-210`): for every base `c > 1`,
no constants `C : ℝ`, `d : ℕ` satisfy the claimed `O(n c^Δ Δ^{O(1)})` bound for Algorithm 1
even if restricted to connected bipartite graphs and even if Algorithm 1 were allowed to choose
an optimal vertex ordering `σ` per graph. -/
theorem not_theorem_algcom_exists_ordering {c : ℝ} (hc : 1 < c) :
    ¬ (∃ (C : ℝ) (d : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected →
        ∃ (σ : Fin n ≃ Fin n),
          algo1OracleTime G σ (fun m ↦ c ^ m) ≤
            C * (n : ℝ) * c ^ G.maxDegree * ((G.maxDegree : ℝ) + 1) ^ d) := by
  rintro ⟨C, d, hbound⟩
  have hc_pos : 0 < c := by linarith
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ d / c ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hc
  let M : ℝ := max (2 * C * c) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have heps : 0 < 1 / M := div_pos zero_lt_one hM_pos
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ d / c ^ m < 1 / M := by
    have h := (Metric.tendsto_atTop.mp hlim) (1 / M) heps
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun m hm ↦ ?_⟩
    have hdist := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let Δ : ℕ := max N 1
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hN_le : N ≤ Δ + 1 := (le_max_left N 1).trans (Nat.le_succ Δ)
  have hsmall : ((Δ + 1 : ℕ) : ℝ) ^ d / c ^ (Δ + 1) < 1 / M := hN (Δ + 1) hN_le
  obtain ⟨σ, hσ⟩ := hbound (2 * Δ) (kBip Δ) (kBip_connected hΔ_pos)
  have hlo : (Δ : ℝ) * c ^ (2 * Δ) ≤ algo1OracleTime (kBip Δ) σ (fun m ↦ c ^ m) :=
    kBip_algo1OracleTime_ge hΔ_pos σ (le_of_lt hc_pos)
  have hhi : algo1OracleTime (kBip Δ) σ (fun m ↦ c ^ m) ≤
      C * ((2 * Δ : ℕ) : ℝ) * c ^ Δ * ((Δ : ℝ) + 1) ^ d := by
    simpa only [kBip_maxDegree hΔ_pos] using hσ
  have hcomb : (Δ : ℝ) * c ^ (2 * Δ) ≤ C * (2 * (Δ : ℝ)) * c ^ Δ * ((Δ : ℝ) + 1) ^ d := by
    have h2Δ : ((2 * Δ : ℕ) : ℝ) = 2 * (Δ : ℝ) := by push_cast; ring
    rw [h2Δ] at hhi
    linarith
  have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
  have hcΔ : (0 : ℝ) < c ^ Δ := pow_pos hc_pos Δ
  have hdiv : c ^ Δ ≤ 2 * C * ((Δ : ℝ) + 1) ^ d := by
    have hprod_pos : (0 : ℝ) < (Δ : ℝ) * c ^ Δ := mul_pos hΔR hcΔ
    have hmul : (Δ : ℝ) * c ^ Δ * c ^ Δ ≤ (Δ : ℝ) * c ^ Δ * (2 * C * ((Δ : ℝ) + 1) ^ d) := by
      have hpow : c ^ (2 * Δ) = c ^ Δ * c ^ Δ := by rw [two_mul, pow_add]
      nlinarith
    exact le_of_mul_le_mul_left hmul hprod_pos
  have hstep1 : c ^ (Δ + 1) ≤ (2 * C * c) * ((Δ : ℝ) + 1) ^ d := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_right hdiv (le_of_lt hc_pos)
    linarith
  have hstep2 : c ^ (Δ + 1) ≤ M * ((Δ : ℝ) + 1) ^ d := by
    have hMge : 2 * C * c ≤ M := le_max_left _ _
    have hpow_nn : 0 ≤ ((Δ : ℝ) + 1) ^ d := by positivity
    nlinarith
  have hcΔ1 : (0 : ℝ) < c ^ (Δ + 1) := pow_pos hc_pos (Δ + 1)
  have hsmall' : ((Δ : ℝ) + 1) ^ d / c ^ (Δ + 1) < 1 / M := by
    simpa [Nat.cast_add, Nat.cast_one] using hsmall
  have hcontra : M * ((Δ : ℝ) + 1) ^ d < c ^ (Δ + 1) := by
    rw [div_lt_div_iff₀ hcΔ1 hM_pos] at hsmall'
    linarith
  linarith

/-- Disproof of Theorem 2 (`\label{algcom}`, `main.tex:207-210`) in its literal universal form
("Consider any ordering `σ`"): for every `c > 1`, Algorithm 1 does not run in time
`O(n c^Δ Δ^{O(1)})` when invoked with an `O(c^n)` maximum-biclique subroutine. -/
theorem not_theorem_algcom {c : ℝ} (hc : 1 < c) :
    ¬ (∃ (C : ℝ) (d : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n),
        algo1OracleTime G σ (fun m ↦ c ^ m) ≤
          C * (n : ℝ) * c ^ G.maxDegree * ((G.maxDegree : ℝ) + 1) ^ d) := by
  rintro ⟨C, d, hall⟩
  exact not_theorem_algcom_exists_ordering hc ⟨C, d, fun n G _ _ ↦ ⟨Equiv.refl (Fin n), hall n G _⟩⟩

end Theorem2Counterexample

section StandingHypothesesNonVacuity

/-- Unconditional non-vacuity witness for all standing hypotheses of Section 4:
`c5Graph`, `h7Graph`, and `kBip 3` are all connected, finite, nonempty simple graphs with edges
and maximum induced bicliques. -/
theorem standing_hypotheses_nonvacuity :
    (c5Graph.Connected ∧ c5Graph.CliqueFree 3 ∧ (∃ u v : Fin 5, c5Graph.Adj u v) ∧
      IsMaximumInducedBiclique c5Graph ({1, 2, 3} : Finset (Fin 5))) ∧
    (h7Graph.Connected ∧ (∃ u v : Fin 7, h7Graph.Adj u v) ∧
      ∃ B : Finset (Fin 7), IsMaximumInducedBiclique h7Graph B) ∧
    ((kBip 3).Connected ∧ (kBip 3).maxDegree = 3 ∧
      (∃ u v : Fin (2 * 3), (kBip 3).Adj u v)) := by
  refine ⟨⟨c5Graph_connected, c5Graph_cliqueFree_three, ⟨0, 1, by decide⟩,
      c5Graph_triple_isMaximum⟩,
    ⟨h7Graph_connected, ⟨0, 1, by decide⟩,
      exists_isMaximumInducedBiclique_of_exists_adj ⟨0, 1, by decide⟩⟩,
    ⟨kBip_connected (by decide : 0 < 3), kBip_maxDegree (by decide : 0 < 3),
      ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide⟩⟩⟩

end StandingHypothesesNonVacuity

end Papers.arxiv_2412_11234
