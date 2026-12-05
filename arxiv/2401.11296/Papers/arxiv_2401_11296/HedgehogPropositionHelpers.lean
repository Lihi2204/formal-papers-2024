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

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity

/-!
# Auxiliary Extremal Lemmas for Dense Bipartite Hedgehog Embedding

Supporting exact-neighborhood hedgehog embedding, degree-power counting, boundary cases
(`t = 1` and `k = d`), and red/blue `d`-uniform hypergraph clique bounds for *"Induced Turán
problem in bipartite graphs"* by Maria Axenovich and Jakob Zimmermann (`arXiv:2401.11296`,
Sections 2--3).

## Main declarations

* `hasSideRespectingInducedCopy_hedgehogGraph_of_disjoint_neighbors`: embedding
  `hedgehogGraph k d s` into a `q`-vertex set whose `d`-subsets have pairwise disjoint
  `s`-element right neighborhoods.
* `exists_threshold_rpow_ge`, `sum_card_bipartiteLeftNeighbors_ge_of_dense`, `choose_le_pow`,
  `choose_pred_mul_le`, `two_mul_le_card_left_of_dense`: convexity and binomial counting bounds
  for dense bipartite graphs.
* `card_edgeFinset_eq_zero_of_free_one_one`, `exists_hedgehog_sideRespectingInducedCopy_of_eq`:
  boundary cases `t = 1` and `k = d` of the dense bipartite hedgehog embedding theorem.
* `redHypergraph`, `blueHypergraph`, `red_cliqueFinsets_eq_empty`: red/blue `d`-uniform auxiliary
  hypergraphs on `A` and nonexistence of red `q`-cliques in `H(k, d, s)`-free `K_{t, t}`-free
  bipartite graphs.

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 2 and Section 3
(, , Claims 1--2).

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. Exact-neighborhood hedgehog embedding and star counting -/

section Helpers

private lemma hasSideRespectingInducedCopy_hedgehogGraph_of_exact_neighbors
    {A B : Type*} [DecidableEq A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {k d s : ℕ} {V : Finset A} (hV : #V = k)
    (hexact : ∀ X ∈ V.powersetCard d,
      s ≤ #((bipartiteRightNeighbors G X).filter
        fun b ↦ ∀ y ∈ V \ X, ¬ G.Adj (Sum.inl y) (Sum.inr b))) :
    HasSideRespectingInducedCopy G (hedgehogGraph k d s) := by
  classical
  let e₁ : Fin k ≃ V := (Fintype.equivFinOfCardEq (by simp [hV])).symm
  let f₁ : Fin k ↪ A := e₁.toEmbedding.trans (Function.Embedding.subtype _)
  have hf₁_mem : ∀ v : Fin k, f₁ v ∈ V := fun v ↦ (e₁ v).2
  let Uexact : Finset A → Finset B := fun X ↦
    (bipartiteRightNeighbors G X).filter fun b ↦ ∀ y ∈ V \ X, ¬ G.Adj (Sum.inl y) (Sum.inr b)
  have hXE_mem : ∀ E : {E : Finset (Fin k) // #E = d}, E.1.map f₁ ∈ V.powersetCard d := fun E ↦ by
    refine Finset.mem_powersetCard.mpr ⟨fun a ha ↦ ?_, by rw [Finset.card_map, E.2]⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ha; exact hf₁_mem v
  choose W hW_sub hW_card using fun E : {E : Finset (Fin k) // #E = d} ↦
    Finset.exists_subset_card_eq (hexact (E.1.map f₁) (hXE_mem E))
  let eW : ∀ E : {E : Finset (Fin k) // #E = d}, Fin s ≃ W E := fun E ↦
    (Fintype.equivFinOfCardEq (by simp [hW_card E])).symm
  have hdisj : ∀ {X₁ X₂ : Finset A}, X₁ ∈ V.powersetCard d → X₂ ∈ V.powersetCard d →
      X₁ ≠ X₂ → Disjoint (Uexact X₁) (Uexact X₂) := fun hX₁ hX₂ hne ↦ by
    obtain ⟨hX₁V, hX₁c⟩ := Finset.mem_powersetCard.mp hX₁
    obtain ⟨_, hX₂c⟩ := Finset.mem_powersetCard.mp hX₂
    obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.mp fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    exact Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
      (Finset.mem_filter.mp hb₂).2 a (Finset.mem_sdiff.mpr ⟨hX₁V ha₁, ha₂⟩)
        ((mem_bipartiteRightNeighbors.mp (Finset.mem_filter.mp hb₁).1) a ha₁)
  let g₂ : ({E : Finset (Fin k) // #E = d} × Fin s) → B := fun p ↦ (eW p.1 p.2).1
  have hg₂_inj : Function.Injective g₂ := by
    rintro ⟨E₁, j₁⟩ ⟨E₂, j₂⟩ heq
    have hb₁ : g₂ (E₁, j₁) ∈ Uexact (E₁.1.map f₁) := hW_sub E₁ (eW E₁ j₁).2
    have hb₂ : g₂ (E₂, j₂) ∈ Uexact (E₂.1.map f₁) := hW_sub E₂ (eW E₂ j₂).2
    have hmap_eq : E₁.1.map f₁ = E₂.1.map f₁ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (hXE_mem E₁) (hXE_mem E₂) hne) hb₁ (heq ▸ hb₂)
    have hE : E₁ = E₂ := Subtype.ext (Finset.map_inj.mp hmap_eq)
    subst hE; exact Prod.ext rfl ((eW E₁).injective (Subtype.ext heq))
  rw [hasSideRespectingInducedCopy_iff]
  refine ⟨f₁, ⟨g₂, hg₂_inj⟩, fun v p ↦ ?_⟩
  rw [hedgehogGraph_adj_inl_inr]
  obtain ⟨hbN, hbNot⟩ := Finset.mem_filter.mp (hW_sub p.1 (eW p.1 p.2).2)
  refine ⟨fun hv ↦ (mem_bipartiteRightNeighbors.mp hbN) (f₁ v) (Finset.mem_map_of_mem f₁ hv),
    fun hadj ↦ ?_⟩
  by_contra hv
  exact hbNot (f₁ v) (Finset.mem_sdiff.mpr ⟨hf₁_mem v, by simpa using hv⟩) hadj

private lemma hasSideRespectingInducedCopy_hedgehogGraph_of_good_body
    {A B : Type*} [DecidableEq A] [Fintype B] [DecidableEq B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {k d s : ℕ} (hdk : d < k)
    {V : Finset A} (hV : #V = k)
    (hgood : ∀ X ∈ V.powersetCard d, ∀ y ∈ V \ X,
      (#(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℝ) <
        ((#(bipartiteRightNeighbors G X) : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))) :
    HasSideRespectingInducedCopy G (hedgehogGraph k d s) := by
  refine hasSideRespectingInducedCopy_hedgehogGraph_of_exact_neighbors hV fun X hX ↦ ?_
  obtain ⟨hXV, hXc⟩ := Finset.mem_powersetCard.mp hX
  let Uexact := (bipartiteRightNeighbors G X).filter
    fun b ↦ ∀ y ∈ V \ X, ¬ G.Adj (Sum.inl y) (Sum.inr b)
  let Ubad := (bipartiteRightNeighbors G X).filter
    fun b ↦ ¬ ∀ y ∈ V \ X, ¬ G.Adj (Sum.inl y) (Sum.inr b)
  have hpart : (#Uexact : ℝ) + (#Ubad : ℝ) = (#(bipartiteRightNeighbors G X) : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := bipartiteRightNeighbors G X) (fun b ↦ ∀ y ∈ V \ X, ¬ G.Adj (Sum.inl y) (Sum.inr b))
  have hsub : Ubad ⊆ (V \ X).biUnion
      fun y ↦ bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X := fun b hb ↦ by
    obtain ⟨hbX, hnot⟩ := Finset.mem_filter.mp hb; push Not at hnot
    obtain ⟨y, hy, hadj⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_inter.mpr
      ⟨mem_bipartiteRightNeighbors.mpr fun z hz ↦ by rwa [Finset.mem_singleton.mp hz], hbX⟩⟩
  have hbad_le : (#Ubad : ℝ) ≤
      ∑ y ∈ V \ X, (#(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsdiff_card : #(V \ X) = k - d := by rw [Finset.card_sdiff_of_subset hXV, hV, hXc]
  have hsdiff_ne : (V \ X).Nonempty := Finset.card_pos.mp (by omega)
  have hkd_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
    linarith
  have hsum_lt :
      ∑ y ∈ V \ X, (#(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℝ) <
        (#(bipartiteRightNeighbors G X) : ℝ) - (s : ℝ) := by
    calc
      ∑ y ∈ V \ X, (#(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℝ)
        < ∑ _y ∈ V \ X,
            (((#(bipartiteRightNeighbors G X) : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty hsdiff_ne fun y hy ↦ hgood X hX y hy
      _ = (#(bipartiteRightNeighbors G X) : ℝ) - (s : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hsdiff_card, Nat.cast_sub hdk.le,
            mul_div_cancel₀ _ hkd_pos.ne']
  have hs_lt_nat : s < #Uexact := by exact_mod_cast (show (s : ℝ) < (#Uexact : ℝ) by linarith)
  exact hs_lt_nat.le

/-- If `Q ⊆ A` has cardinality `q ≥ k ≥ d ≥ 1` and the right neighborhoods `N_G(X)` for
`X ∈ Q.powersetCard d` each have size at least `s` and are pairwise disjoint, then `G` contains a
side-respecting induced copy of `hedgehogGraph k d s`. -/
theorem hasSideRespectingInducedCopy_hedgehogGraph_of_disjoint_neighbors
    {A B : Type*} [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {k d s q : ℕ}
    (hd1 : 1 ≤ d) (hkq : k ≤ q) {Q : Finset A} (hQ : #Q = q)
    (hsQ : ∀ X ∈ Q.powersetCard d, s ≤ #(bipartiteRightNeighbors G X))
    (hdisj : ∀ X₁ ∈ Q.powersetCard d, ∀ X₂ ∈ Q.powersetCard d,
      X₁ ≠ X₂ → Disjoint (bipartiteRightNeighbors G X₁) (bipartiteRightNeighbors G X₂)) :
    HasSideRespectingInducedCopy G (hedgehogGraph k d s) := by
  classical
  obtain ⟨V, hVQ, hVcard⟩ := Finset.exists_subset_card_eq (hQ ▸ hkq)
  refine hasSideRespectingInducedCopy_hedgehogGraph_of_exact_neighbors hVcard fun X hX ↦ ?_
  obtain ⟨hXV, hXc⟩ := Finset.mem_powersetCard.mp hX
  have hXQ : X ∈ Q.powersetCard d := Finset.mem_powersetCard.mpr ⟨hXV.trans hVQ, hXc⟩
  have heq : ((bipartiteRightNeighbors G X).filter
      fun b ↦ ∀ y ∈ V \ X, ¬ G.Adj (Sum.inl y) (Sum.inr b)) = bipartiteRightNeighbors G X := by
    refine Finset.filter_eq_self.mpr fun b hb y hy hadj ↦ ?_
    obtain ⟨hyV, hyX⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #X)
    let X' : Finset A := insert y (X.erase x₀)
    have hy_er : y ∉ X.erase x₀ := fun h ↦ hyX (Finset.erase_subset x₀ X h)
    have hX'Q : X' ∈ Q.powersetCard d := Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset (hVQ hyV) ((Finset.erase_subset x₀ X).trans (hXV.trans hVQ)), by
        rw [Finset.card_insert_of_notMem hy_er, Finset.card_erase_of_mem hx₀, hXc,
          Nat.sub_add_cancel hd1]⟩
    have hne : X ≠ X' := fun h ↦ hyX (h ▸ Finset.mem_insert_self y _)
    have hb' : b ∈ bipartiteRightNeighbors G X' := mem_bipartiteRightNeighbors.mpr fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hadj
      · exact (mem_bipartiteRightNeighbors.mp hb) z (Finset.erase_subset x₀ X hz')
    exact Finset.disjoint_left.mp (hdisj X hXQ X' hX'Q hne) hb hb'
  rw [heq]; exact hsQ X hXQ

private lemma pow_sub_pred_le_factorial_mul_choose {s m : ℕ} (hs : 1 ≤ s) :
    (m - (s - 1)) ^ s ≤ s.factorial * m.choose s := by
  by_cases hms : m < s
  · rw [show m - (s - 1) = 0 by omega, zero_pow (by omega)]; exact Nat.zero_le _
  · push Not at hms
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      show (m - (s - 1)) ^ s = ∏ _j ∈ Finset.range s, (m - (s - 1)) by simp]
    exact Finset.prod_le_prod fun j hj ↦ by have := Finset.mem_range.mp hj; omega

/-- For `2 ≤ d` and `0 < η`, there exists `0 < n₀` such that `2 * s ≤ η * n ^ (1 - 1 / d)` for all
`n ≥ n₀`. -/
theorem exists_threshold_rpow_ge {d s : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      2 * (s : ℝ) ≤ η * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
  let L : ℝ := max 1 (2 * (s : ℝ) / η)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let n₀ : ℕ := max 1 ⌈L ^ 2⌉₊
  refine ⟨n₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hn
  have hL2_le : L ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈L ^ 2⌉₊).trans hn)
  have hexp : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / (d : ℝ) := by
    have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdiv : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2R
    linarith
  have hL_le : L ≤ (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
    have hroot : (L ^ 2) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hL2_le (by norm_num)
    rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL_pos.le, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by
      norm_num, Real.rpow_one] at hroot
    exact hroot.trans (Real.rpow_le_rpow_of_exponent_le hn1R hexp)
  linarith [(div_le_iff₀ hη).mp ((le_max_right 1 _).trans hL_le)]

private lemma dense_rpow_pow_le {d s m n : ℕ} (hd1 : 1 ≤ d) (hs : 1 ≤ s) {ξ η E : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hn_pos : 0 < (n : ℝ))
    (hA_ub : (m : ℝ) ≤ ξ * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)))
    (hE_lb : ξ * η * (n : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤ E) :
    (ξ * η ^ s * (n : ℝ) ^ s) * (m : ℝ) ^ (s - 1) ≤ E ^ s := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hm_pow : (m : ℝ) ^ (s - 1) ≤ (ξ * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))) ^ (s - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg m) hA_ub (s - 1)
  have hxi_split : ξ * ξ ^ (s - 1) = ξ ^ s := by
    conv_rhs => rw [← Nat.sub_add_cancel hs]
    rw [pow_succ, mul_comm]
  have hn_ident : (n : ℝ) ^ s * ((n : ℝ) ^ ((s : ℝ) / (d : ℝ))) ^ (s - 1) =
      ((n : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ))) ^ s := by
    rw [← Real.rpow_natCast (n : ℝ) s,
      ← Real.rpow_natCast ((n : ℝ) ^ ((s : ℝ) / (d : ℝ))) (s - 1),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos,
      ← Real.rpow_natCast ((n : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ))) s,
      ← Real.rpow_mul hn_pos.le, Nat.cast_sub hs, Nat.cast_one]
    congr 1; field_simp [hd_pos.ne']; ring
  calc
    (ξ * η ^ s * (n : ℝ) ^ s) * (m : ℝ) ^ (s - 1)
      ≤ (ξ * η ^ s * (n : ℝ) ^ s) * (ξ * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))) ^ (s - 1) :=
        mul_le_mul_of_nonneg_left hm_pow (by positivity)
    _ = (ξ * ξ ^ (s - 1)) * η ^ s *
          ((n : ℝ) ^ s * ((n : ℝ) ^ ((s : ℝ) / (d : ℝ))) ^ (s - 1)) := by rw [mul_pow]; ring
    _ = (ξ * η * (n : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ))) ^ s := by
        rw [hxi_split, hn_ident]; ring
    _ ≤ E ^ s := pow_le_pow_left₀ (by positivity) hE_lb s

/-- Convexity lower bound on the sum of common left-neighborhood sizes over `s`-subsets of `B` in
a dense bipartite graph `G ≤ completeBipartiteGraph A B`. -/
theorem sum_card_bipartiteLeftNeighbors_ge_of_dense
    {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj]
    {d s : ℕ} (hd1 : 1 ≤ d) (hs : 1 ≤ s) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (hG : G ≤ completeBipartiteGraph A B) (hn1 : 1 ≤ Fintype.card B)
    (hA_ub : (Fintype.card A : ℝ) ≤ ξ * (Fintype.card B : ℝ) ^ ((s : ℝ) / (d : ℝ)))
    (hE_lb : ξ * η * (Fintype.card B : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤
      (#G.edgeFinset : ℝ))
    (hn_large : 2 * (s : ℝ) ≤ η * (Fintype.card B : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))) :
    1 ≤ Fintype.card A ∧
      ξ * (η ^ s / ((2 : ℝ) ^ s * (s.factorial : ℝ))) * (Fintype.card B : ℝ) ^ s ≤
        ∑ S ∈ (Finset.univ : Finset B).powersetCard s, (#(bipartiteLeftNeighbors G S) : ℝ) := by
  set m : ℕ := Fintype.card A
  set n : ℕ := Fintype.card B
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hE_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := lt_of_lt_of_le (by positivity) hE_lb
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp (by omega : m = 0)
    have he0 : #G.edgeFinset = 0 := by rw [← sum_degree_inl_eq_card_edgeFinset hG]; simp
    simp [he0] at hE_pos
  refine ⟨hm1, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hexp_split :
      ((d : ℝ) + (s : ℝ) - 1) / (d : ℝ) = (s : ℝ) / (d : ℝ) + (1 - (1 : ℝ) / (d : ℝ)) := by
    field_simp [hd_pos.ne']; ring
  have hE_ge_2sm : 2 * (s : ℝ) * (m : ℝ) ≤ (#G.edgeFinset : ℝ) := calc
    2 * (s : ℝ) * (m : ℝ)
      ≤ (η * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))) * (ξ * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))) :=
        mul_le_mul hn_large hA_ub (by positivity) (by positivity)
    _ = ξ * η * ((n : ℝ) ^ ((s : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))) := by ring
    _ = ξ * η * (n : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← hexp_split]
    _ ≤ (#G.edgeFinset : ℝ) := hE_lb
  let g : A → ℝ := fun a ↦ ((G.degree (Sum.inl a) - (s - 1) : ℕ) : ℝ)
  have hdeg_le : ∀ a : A, (G.degree (Sum.inl a) : ℝ) ≤ g a + ((s : ℝ) - 1) := fun a ↦ by
    have hnat : G.degree (Sum.inl a) ≤ (G.degree (Sum.inl a) - (s - 1)) + (s - 1) := by omega
    have hcast : (G.degree (Sum.inl a) : ℝ) ≤
        ((G.degree (Sum.inl a) - (s - 1) : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hs, Nat.cast_one] at hcast
  have hsum_deg : (#G.edgeFinset : ℝ) ≤ (∑ a : A, g a) + (m : ℝ) * ((s : ℝ) - 1) := by
    have heq : (#G.edgeFinset : ℝ) = ∑ a : A, (G.degree (Sum.inl a) : ℝ) := by
      exact_mod_cast (sum_degree_inl_eq_card_edgeFinset hG).symm
    rw [heq]
    refine (Finset.sum_le_sum fun a _ ↦ hdeg_le a).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs1R : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hhalf_le_sum : (#G.edgeFinset : ℝ) / 2 ≤ ∑ a : A, g a := by
    have : (m : ℝ) * ((s : ℝ) - 1) ≤ (s : ℝ) * (m : ℝ) := by nlinarith
    linarith
  have hmean_le : (#G.edgeFinset : ℝ) / (2 * (m : ℝ)) ≤ ∑ a : A, (m : ℝ)⁻¹ * g a := by
    rw [← Finset.mul_sum, show (#G.edgeFinset : ℝ) / (2 * (m : ℝ)) =
      (m : ℝ)⁻¹ * ((#G.edgeFinset : ℝ) / 2) by field_simp [hm_pos.ne']]
    gcongr
  have hjensen : (∑ a : A, (m : ℝ)⁻¹ * g a) ^ s ≤ ∑ a : A, (m : ℝ)⁻¹ * (g a) ^ s :=
    Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ ↦ (m : ℝ)⁻¹) g
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne'])
      (fun _ _ ↦ Nat.cast_nonneg _) s
  let S_sum : ℝ :=
    ∑ S ∈ (Finset.univ : Finset B).powersetCard s, (#(bipartiteLeftNeighbors G S) : ℝ)
  have hsum_pow_le_stars : ∑ a : A, (g a) ^ s ≤ (s.factorial : ℝ) * S_sum := by
    have hstar_real : S_sum = ∑ a : A, ((G.degree (Sum.inl a)).choose s : ℝ) := by
      dsimp [S_sum]; exact_mod_cast sum_card_bipartiteLeftNeighbors_powersetCard hG s
    rw [hstar_real, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ by
      dsimp [g]; exact_mod_cast pow_sub_pred_le_factorial_mul_choose hs
  have hpow1 : ((#G.edgeFinset : ℝ) / (2 * (m : ℝ))) ^ s ≤ (m : ℝ)⁻¹ * ∑ a : A, (g a) ^ s := by
    rw [Finset.mul_sum]; exact (pow_le_pow_left₀ (by positivity) hmean_le s).trans hjensen
  have hpow2 : (m : ℝ) * (#G.edgeFinset : ℝ) ^ s ≤ (2 * (m : ℝ)) ^ s * ∑ a : A, (g a) ^ s := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hpow1
    have hmul := mul_le_mul_of_nonneg_left hpow1 hm_pos.le
    have hrhs : (m : ℝ) * (((m : ℝ)⁻¹ * ∑ a : A, (g a) ^ s) * (2 * (m : ℝ)) ^ s) =
        (2 * (m : ℝ)) ^ s * ∑ a : A, (g a) ^ s := by field_simp [hm_pos.ne']
    linarith
  have hms_split : (m : ℝ) ^ s = (m : ℝ) * (m : ℝ) ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs]
    rw [pow_succ, mul_comm]
  have hE_pow_le : (#G.edgeFinset : ℝ) ^ s ≤
      ((2 : ℝ) ^ s * (s.factorial : ℝ) * S_sum) * (m : ℝ) ^ (s - 1) := by
    have hpow3 : (m : ℝ) * (#G.edgeFinset : ℝ) ^ s ≤
        (m : ℝ) * ((2 : ℝ) ^ s * (m : ℝ) ^ (s - 1) * ∑ a : A, (g a) ^ s) := by
      calc (m : ℝ) * (#G.edgeFinset : ℝ) ^ s ≤ (2 * (m : ℝ)) ^ s * ∑ a : A, (g a) ^ s := hpow2
        _ = (m : ℝ) * ((2 : ℝ) ^ s * (m : ℝ) ^ (s - 1) * ∑ a : A, (g a) ^ s) := by
            rw [mul_pow, hms_split]; ring
    calc (#G.edgeFinset : ℝ) ^ s
        ≤ (2 : ℝ) ^ s * (m : ℝ) ^ (s - 1) * ∑ a : A, (g a) ^ s :=
          le_of_mul_le_mul_left hpow3 hm_pos
      _ ≤ (2 : ℝ) ^ s * (m : ℝ) ^ (s - 1) * ((s.factorial : ℝ) * S_sum) :=
          mul_le_mul_of_nonneg_left hsum_pow_le_stars (by positivity)
      _ = ((2 : ℝ) ^ s * (s.factorial : ℝ) * S_sum) * (m : ℝ) ^ (s - 1) := by ring
  have hxi_pow := dense_rpow_pow_le hd1 hs hξ hη hn_pos hA_ub hE_lb
  have hcancel : ξ * η ^ s * (n : ℝ) ^ s ≤ ((2 : ℝ) ^ s * (s.factorial : ℝ)) * S_sum :=
    le_of_mul_le_mul_right (by linarith) (pow_pos hm_pos (s - 1))
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ s * (s.factorial : ℝ) := by
    have : 0 < s.factorial := Nat.factorial_pos s
    positivity
  calc ξ * (η ^ s / ((2 : ℝ) ^ s * (s.factorial : ℝ))) * (n : ℝ) ^ s
      = (ξ * η ^ s * (n : ℝ) ^ s) / ((2 : ℝ) ^ s * (s.factorial : ℝ)) := by ring
    _ ≤ (((2 : ℝ) ^ s * (s.factorial : ℝ)) * S_sum) / ((2 : ℝ) ^ s * (s.factorial : ℝ)) :=
        div_le_div_of_nonneg_right hcancel hden_pos.le
    _ = S_sum := mul_div_cancel_left₀ _ hden_pos.ne'

/-- Upper bound `n.choose s ≤ n ^ s`. -/
theorem choose_le_pow (n s : ℕ) : n.choose s ≤ n ^ s := by
  calc n.choose s ≤ s.factorial * n.choose s := Nat.le_mul_of_pos_left _ (Nat.factorial_pos s)
    _ = n.descFactorial s := (Nat.descFactorial_eq_factorial_mul_choose n s).symm
    _ ≤ n ^ s := Nat.descFactorial_le_pow n s

end Helpers

/-! ### 2. Boundary cases `t = 1` and `k = d` -/

section BoundaryCases

/-- A `K_{1, 1}`-free subgraph of `completeBipartiteGraph A B` has zero edges. -/
theorem card_edgeFinset_eq_zero_of_free_one_one
    {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph A B)
    (hfree : (completeBipartiteGraph (Fin 1) (Fin 1)).Free G) :
    #G.edgeFinset = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_)
  rcases e with ⟨x, y⟩
  rw [mem_edgeFinset, mem_edgeSet] at he
  have hbip := hG he
  have hex : ∃ (a : A) (b : B), G.Adj (Sum.inl a) (Sum.inr b) := by
    rcases x with a | b <;> rcases y with a' | b'
    · simp at hbip
    · exact ⟨a, b', he⟩
    · exact ⟨a', b, he.symm⟩
    · simp at hbip
  obtain ⟨a, b, hab⟩ := hex
  have hcopy : HasBipartiteCopy G (completeBipartiteGraph (Fin 1) (Fin 1)) :=
    hasBipartiteCopy_iff.mpr ⟨⟨fun _ ↦ a, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ b, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun _ _ _ ↦ hab⟩
  exact hfree (hcopy.isContained le_rfl)

/-- The `k = d` case of the dense bipartite hedgehog embedding theorem (`2 ≤ d`, `1 ≤ s`,
`0 < η`), producing a side-respecting induced copy of `hedgehogGraph d d s`. -/
theorem exists_hedgehog_sideRespectingInducedCopy_of_eq
    {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) :
    ∃ (ξ κ : ℝ) (n₀ : ℕ), 0 < ξ ∧ 0 < κ ∧ 0 < n₀ ∧
      ∀ {A B : Type*} [Fintype A] [Fintype B]
        (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph A B →
        n₀ ≤ Fintype.card B →
        (Fintype.card A : ℝ) ≤ ξ * (Fintype.card B : ℝ) ^ ((s : ℝ) / (d : ℝ)) →
        ξ * η * (Fintype.card B : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤
          (#G.edgeFinset : ℝ) →
        HasSideRespectingInducedCopy G (hedgehogGraph d d s) := by
  let D_fac : ℝ := (2 : ℝ) ^ s * (s.factorial : ℝ)
  have hD_pos : 0 < D_fac := by have := Nat.factorial_pos s; positivity
  let ξ : ℝ := max 1 (2 * (d : ℝ) * D_fac / η ^ s)
  have hξ_pos : 0 < ξ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨n₀, hn₀_pos, hn₀_large⟩ := exists_threshold_rpow_ge (s := s) hd hη
  refine ⟨ξ, 1, n₀, hξ_pos, zero_lt_one, hn₀_pos, fun {A B} _ _ G _ hG hn hA_ub hE_lb ↦ ?_⟩
  classical
  have hn1 : 1 ≤ Fintype.card B := hn₀_pos.trans_le hn
  have hstars := (sum_card_bipartiteLeftNeighbors_ge_of_dense (by omega) hs hξ_pos hη hG hn1
    hA_ub hE_lb (hn₀_large (Fintype.card B) hn)).2
  set n : ℕ := Fintype.card B
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hxi_ge : 2 * (d : ℝ) ≤ ξ * (η ^ s / D_fac) := by
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * (d : ℝ) * D_fac / η ^ s))
      (show (0 : ℝ) ≤ η ^ s / D_fac by positivity)
    have hcancel : (2 * (d : ℝ) * D_fac / η ^ s) * (η ^ s / D_fac) = 2 * (d : ℝ) := by
      field_simp [hD_pos.ne', (pow_pos hη s).ne']
    linarith
  have hsum_ge_2d : 2 * (d : ℝ) * (n : ℝ) ^ s ≤
      ∑ S ∈ (Finset.univ : Finset B).powersetCard s, (#(bipartiteLeftNeighbors G S) : ℝ) :=
    (mul_le_mul_of_nonneg_right hxi_ge (by positivity)).trans hstars
  have hex_S :
      ∃ S ∈ (Finset.univ : Finset B).powersetCard s, d ≤ #(bipartiteLeftNeighbors G S) := by
    by_contra hall; push Not at hall
    have hterm : ∀ S ∈ (Finset.univ : Finset B).powersetCard s,
        (#(bipartiteLeftNeighbors G S) : ℝ) ≤ (d : ℝ) - 1 := fun S hS ↦ by
      have hcast : (#(bipartiteLeftNeighbors G S) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := hall S hS; omega : #(bipartiteLeftNeighbors G S) ≤ d - 1)
      rwa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hcast
    have hch_le : ((n.choose s : ℕ) : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast choose_le_pow n s
    have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hub : ∑ S ∈ (Finset.univ : Finset B).powersetCard s, (#(bipartiteLeftNeighbors G S) : ℝ) ≤
        ((d : ℝ) - 1) * (n : ℝ) ^ s := calc
      ∑ S ∈ (Finset.univ : Finset B).powersetCard s, (#(bipartiteLeftNeighbors G S) : ℝ)
        ≤ ∑ _S ∈ (Finset.univ : Finset B).powersetCard s, ((d : ℝ) - 1) := Finset.sum_le_sum hterm
      _ = (n.choose s : ℝ) * ((d : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((d : ℝ) - 1) * (n : ℝ) ^ s := by
          linarith [mul_le_mul_of_nonneg_right hch_le hd1_nn]
    have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos hn_pos s
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    nlinarith
  obtain ⟨S, hS, hdS⟩ := hex_S
  have hScard : #S = s := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hdS
  let e₁ : Fin d ≃ X := (Fintype.equivFinOfCardEq (by simp [hXcard])).symm
  let e₂ : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let f₁ : Fin d ↪ A := e₁.toEmbedding.trans (Function.Embedding.subtype _)
  let g₂ : ({E : Finset (Fin d) // #E = d} × Fin s) → B := fun p ↦ (e₂ p.2).1
  have hE_univ : ∀ E : {E : Finset (Fin d) // #E = d}, E.1 = Finset.univ := fun E ↦
    Finset.eq_univ_of_card E.1 (by simpa using E.2)
  have hg₂_inj : Function.Injective g₂ := by
    rintro ⟨E₁, j₁⟩ ⟨E₂, j₂⟩ heq
    have hE : E₁ = E₂ := Subtype.ext ((hE_univ E₁).trans (hE_univ E₂).symm)
    subst hE; exact Prod.ext rfl (e₂.injective (Subtype.ext heq))
  rw [hasSideRespectingInducedCopy_iff]
  refine ⟨f₁, ⟨g₂, hg₂_inj⟩, fun v p ↦ ?_⟩
  rw [hedgehogGraph_adj_inl_inr, hE_univ p.1]; simp only [Finset.mem_univ, true_iff]
  exact (mem_bipartiteLeftNeighbors.mp (hXsub (e₁ v).2)) (g₂ p) (e₂ p.2).2

end BoundaryCases

/-! ### 3. Red and blue hypergraph cliques (`2 ≤ d < k`, `2 ≤ t`) -/

section HypergraphCliques

/-- The red `d`-uniform hypergraph on `A`, whose edges are `d`-subsets `X ⊆ A` with at least `q`
common right neighbors in `G`. -/
def redHypergraph {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] (d q : ℕ) :
    TauCeti.UniformHypergraph d A where
  edges := ((Finset.univ : Finset A).powersetCard d).filter
    fun X ↦ q ≤ #(bipartiteRightNeighbors G X)
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- The blue `d`-uniform hypergraph on `A`, whose edges are `d`-subsets `X ⊆ A` having at least `s`
and strictly fewer than `q` common right neighbors in `G`. -/
def blueHypergraph {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] (d s q : ℕ) :
    TauCeti.UniformHypergraph d A where
  edges := ((Finset.univ : Finset A).powersetCard d).filter
    fun X ↦ s ≤ #(bipartiteRightNeighbors G X) ∧ #(bipartiteRightNeighbors G X) < q
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private lemma card_badSet_le_of_red_edge
    {A B : Type*} [DecidableEq A] [Fintype B] [DecidableEq B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {k d t s q : ℕ}
    (hdk : d < k) (ht : 2 ≤ t) (htq : t ≤ q) (hsq : 2 * s + 4 * (k - d) * t ≤ q)
    (hG : G ≤ completeBipartiteGraph A B)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G)
    {Q X : Finset A} (hqX : q ≤ #(bipartiteRightNeighbors G X)) :
    #((Q \ X).filter fun y ↦
      (((#(bipartiteRightNeighbors G X) : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))) ≤
        (#(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℝ)) ≤
      (t - 1) * (4 * (k - d)) ^ t := by
  let Y₁ : Finset B := bipartiteRightNeighbors G X
  let Y₂ : Finset A := (Q \ X).filter fun y ↦
    (((#Y₁ : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))) ≤
      (#(bipartiteRightNeighbors G {y} ∩ Y₁) : ℝ)
  change #Y₂ ≤ (t - 1) * (4 * (k - d)) ^ t
  by_cases hm₂0 : #Y₂ = 0
  · omega
  · have hm₂_posR : (0 : ℝ) < (#Y₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₂0)
    have hm₁_ge_q : q ≤ #Y₁ := hqX
    have hm₁_posR : (0 : ℝ) < (#Y₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    let G_raw : SimpleGraph (Y₂ ⊕ Y₁) := bipartiteSubgraph G Y₂ Y₁
    let G_sub : SimpleGraph (Y₁ ⊕ Y₂) := G_raw.comap (Equiv.sumComm Y₁ Y₂)
    have hIso : G_raw ≃g G_sub :=
      { toEquiv := Equiv.sumComm Y₂ Y₁
        map_rel_iff' := by intro x y; cases x <;> cases y <;> rfl }
    have hG_sub_bip : G_sub ≤ completeBipartiteGraph Y₁ Y₂ := by
      intro x y hxy; cases x <;> cases y
      · simp [G_sub, G_raw] at hxy
      · simp
      · simp
      · simp [G_sub, G_raw] at hxy
    have hG_sub_free : (completeBipartiteGraph (Fin t) (Fin t)).Free G_sub := by
      rw [← free_congr .refl hIso]
      exact fun hsub ↦ hfree (hsub.trans (bipartiteSubgraphEmbedding hG).isContained)
    have hkst := card_edgeFinset_le_kst_of_free (Y₁ := Y₁) (Y₂ := Y₂) (G := G_sub)
      (y₁ := t) (y₂ := t) (by omega) (by omega) (by rw [Fintype.card_coe]; omega)
      hG_sub_bip hG_sub_free
    rw [Fintype.card_coe Y₁, Fintype.card_coe Y₂, hIso.symm.card_edgeFinset_eq] at hkst
    have hraw_edges : #G_raw.edgeFinset = ∑ y ∈ Y₂, #(bipartiteRightNeighbors G {y} ∩ Y₁) := by
      rw [card_edgeFinset_bipartiteSubgraph, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.card_filter]; congr 1; ext b; simp [and_comm]
    have hraw_lb : (#Y₂ : ℝ) * (((#Y₁ : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))) ≤
        (#G_raw.edgeFinset : ℝ) := by
      rw [hraw_edges, Nat.cast_sum]
      refine (Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2).trans_eq' ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hkd_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) := by
      have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
      linarith
    have h4kd_pos : (0 : ℝ) < 4 * ((k : ℝ) - (d : ℝ)) := mul_pos (by norm_num) hkd_pos
    have ht1_nn : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hm₁_qR : 2 * (s : ℝ) + 4 * ((k : ℝ) - (d : ℝ)) * (t : ℝ) ≤ (#Y₁ : ℝ) := by
      have hcast : ((2 * s + 4 * (k - d) * t : ℕ) : ℝ) ≤ (#Y₁ : ℝ) := by
        exact_mod_cast hsq.trans hqX
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_sub hdk.le] at hcast
    have hquarter : (#Y₁ : ℝ) / (4 * ((k : ℝ) - (d : ℝ))) ≤
        (((#Y₁ : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))) - ((t : ℝ) - 1) := by
      have hkt_nn : 0 ≤ ((k : ℝ) - (d : ℝ)) * (t : ℝ) := mul_nonneg hkd_pos.le ht_pos.le
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hexp : ((k : ℝ) - (d : ℝ)) * ((t : ℝ) - 1) =
          ((k : ℝ) - (d : ℝ)) * (t : ℝ) - ((k : ℝ) - (d : ℝ)) := by ring
      have hdiv := div_le_div_of_nonneg_right (show (#Y₁ : ℝ) ≤
        4 * ((#Y₁ : ℝ) - (s : ℝ) - ((k : ℝ) - (d : ℝ)) * ((t : ℝ) - 1)) by linarith) h4kd_pos.le
      have hrhs_eq : 4 * ((#Y₁ : ℝ) - (s : ℝ) - ((k : ℝ) - (d : ℝ)) * ((t : ℝ) - 1)) /
          (4 * ((k : ℝ) - (d : ℝ))) =
          (((#Y₁ : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))) - ((t : ℝ) - 1) := by
        field_simp [hkd_pos.ne']
      rwa [hrhs_eq] at hdiv
    have hm₁_sub_le : (#Y₁ : ℝ) - (t : ℝ) + 1 ≤ (#Y₁ : ℝ) := by linarith
    have hprod_le : (#Y₂ : ℝ) * ((#Y₁ : ℝ) / (4 * ((k : ℝ) - (d : ℝ)))) ≤
        ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (#Y₁ : ℝ) *
          (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hquarter hm₂_posR.le
      have h2 : ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * ((#Y₁ : ℝ) - (t : ℝ) + 1) *
            (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) ≤
          ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (#Y₁ : ℝ) *
            (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm₁_sub_le (Real.rpow_nonneg ht1_nn _))
          (Real.rpow_nonneg hm₂_posR.le _)
      linarith
    have hm₂_split :
        (#Y₂ : ℝ) = (#Y₂ : ℝ) ^ ((1 : ℝ) / (t : ℝ)) * (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (#Y₂ : ℝ)]
      rw [← Real.rpow_add hm₂_posR]; congr 1; ring
    have hfactor_pos : (0 : ℝ) < (#Y₁ : ℝ) * (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) :=
      mul_pos hm₁_posR (Real.rpow_pos_of_pos hm₂_posR _)
    have hroot_le : (#Y₂ : ℝ) ^ ((1 : ℝ) / (t : ℝ)) ≤
        ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (4 * ((k : ℝ) - (d : ℝ))) := by
      have hmul_le : ((#Y₂ : ℝ) ^ ((1 : ℝ) / (t : ℝ)) / (4 * ((k : ℝ) - (d : ℝ)))) *
          ((#Y₁ : ℝ) * (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))) ≤
          ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) *
          ((#Y₁ : ℝ) * (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))) := calc
        ((#Y₂ : ℝ) ^ ((1 : ℝ) / (t : ℝ)) / (4 * ((k : ℝ) - (d : ℝ)))) *
            ((#Y₁ : ℝ) * (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)))
          = ((#Y₂ : ℝ) ^ ((1 : ℝ) / (t : ℝ)) * (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))) *
              ((#Y₁ : ℝ) / (4 * ((k : ℝ) - (d : ℝ)))) := by ring
        _ = (#Y₂ : ℝ) * ((#Y₁ : ℝ) / (4 * ((k : ℝ) - (d : ℝ)))) := by rw [← hm₂_split]
        _ ≤ ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) *
              ((#Y₁ : ℝ) * (#Y₂ : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))) := by linarith
      exact (div_le_iff₀ h4kd_pos).mp (le_of_mul_le_mul_right hmul_le hfactor_pos)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hm₂_posR.le _) hroot_le t
    rw [← Real.rpow_natCast _ t, ← Real.rpow_mul hm₂_posR.le, one_div_mul_cancel ht_pos.ne',
      Real.rpow_one, mul_pow, ← Real.rpow_natCast (((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ))) t,
      ← Real.rpow_mul ht1_nn, one_div_mul_cancel ht_pos.ne', Real.rpow_one,
      ← Nat.cast_sub hdk.le, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_pow,
      ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ t), ← Nat.cast_mul] at hpow
    exact_mod_cast hpow

private lemma card_powersetCard_filter_subset_eq {A : Type*} [DecidableEq A]
    {Q U : Finset A} {q k r_u : ℕ} (hQ : #Q = q) (hUQ : U ⊆ Q) (hU : #U = r_u) (hrk : r_u ≤ k) :
    #((Q.powersetCard k).filter fun V ↦ U ⊆ V) = (q - r_u).choose (k - r_u) := by
  have hbij : #((Q.powersetCard k).filter fun V ↦ U ⊆ V) = #((Q \ U).powersetCard (k - r_u)) := by
    refine Finset.card_bij (fun V _ ↦ V \ U)
      (fun V hV ↦ by
        obtain ⟨hVQ, hUV⟩ := Finset.mem_filter.mp hV
        obtain ⟨hVsub, hVc⟩ := Finset.mem_powersetCard.mp hVQ
        exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hVsub Subset.rfl,
          by rw [Finset.card_sdiff_of_subset hUV, hVc, hU]⟩)
      (fun V₁ hV₁ V₂ hV₂ heq ↦ by
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hV₁).2,
          ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hV₂).2, heq])
      (fun W hW ↦ ?_)
    obtain ⟨hWQ, hWc⟩ := Finset.mem_powersetCard.mp hW
    have hdisj : Disjoint U W :=
      Finset.disjoint_left.mpr fun a haU haW ↦ (Finset.mem_sdiff.mp (hWQ haW)).2 haU
    refine ⟨U ∪ W, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset hUQ (hWQ.trans Finset.sdiff_subset), ?_⟩,
      Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, hU, hWc, Nat.add_sub_cancel' hrk]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hUQ, hQ, hU]

/-- When `q` is sufficiently large relative to `k, d, t, s`, a `K_{t, t}`-free bipartite graph
`G ≤ completeBipartiteGraph A B` with no side-respecting induced copy of `hedgehogGraph k d s`
contains no `q`-cliques in `redHypergraph G d q`. -/
theorem red_cliqueFinsets_eq_empty
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {k d t s q : ℕ}
    (hdk : d < k) (ht : 2 ≤ t) (hkq : k ≤ q) (htq : t ≤ q)
    (hsq : 2 * s + 4 * (k - d) * t ≤ q)
    (hBbad_q : d + ((t - 1) * (4 * (k - d)) ^ t) * (k - d) * k.choose d + 1 ≤ q)
    (hG : G ≤ completeBipartiteGraph A B)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G)
    (hno : ¬ HasSideRespectingInducedCopy G (hedgehogGraph k d s)) :
    cliqueFinsets (redHypergraph G d q) q = ∅ := by
  classical
  let B_bad : ℕ := (t - 1) * (4 * (k - d)) ^ t
  change d + B_bad * (k - d) * k.choose d + 1 ≤ q at hBbad_q
  refine Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ ?_
  obtain ⟨hQcard, hQedges⟩ := mem_cliqueFinsets.mp hQ
  let badSet : Finset A → Finset A := fun X ↦
    (Q \ X).filter fun y ↦
      (((#(bipartiteRightNeighbors G X) : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))) ≤
        (#(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℝ)
  have hbad_card : ∀ X ∈ Q.powersetCard d, #(badSet X) ≤ B_bad := fun X hX ↦
    card_badSet_le_of_red_edge hdk ht htq hsq hG hfree (Finset.mem_filter.mp (hQedges hX)).2
  have hcover : Q.powersetCard k ⊆ (Q.powersetCard d).biUnion fun X ↦
      (badSet X).biUnion fun y ↦ (Q.powersetCard k).filter fun V ↦ insert y X ⊆ V := by
    intro V hV
    obtain ⟨hVQ, hVcard⟩ := Finset.mem_powersetCard.mp hV
    by_contra hnot
    refine hno (hasSideRespectingInducedCopy_hedgehogGraph_of_good_body hdk hVcard
      fun X hXV y hyV ↦ ?_)
    by_contra hge; push Not at hge
    obtain ⟨hXV_sub, hXc⟩ := Finset.mem_powersetCard.mp hXV
    obtain ⟨hyV_mem, hyX_not⟩ := Finset.mem_sdiff.mp hyV
    exact hnot (Finset.mem_biUnion.mpr ⟨X, Finset.mem_powersetCard.mpr ⟨hXV_sub.trans hVQ, hXc⟩,
      Finset.mem_biUnion.mpr
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hVQ hyV_mem, hyX_not⟩, hge⟩,
          Finset.mem_filter.mpr ⟨hV, Finset.insert_subset hyV_mem hXV_sub⟩⟩⟩)
  have hcount : q.choose k ≤ q.choose d * (B_bad * (q - (d + 1)).choose (k - (d + 1))) := by
    have h1 : #(Q.powersetCard k) ≤ ∑ X ∈ Q.powersetCard d,
        ∑ y ∈ badSet X, #((Q.powersetCard k).filter fun V ↦ insert y X ⊆ V) :=
      (Finset.card_le_card hcover).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    rw [Finset.card_powersetCard, hQcard] at h1
    refine h1.trans ((Finset.sum_le_sum
      (g := fun _ ↦ B_bad * (q - (d + 1)).choose (k - (d + 1))) fun X hX ↦ ?_).trans_eq ?_)
    · obtain ⟨hXQ, hXc⟩ := Finset.mem_powersetCard.mp hX
      have hinner : ∀ y ∈ badSet X, #((Q.powersetCard k).filter fun V ↦ insert y X ⊆ V) =
          (q - (d + 1)).choose (k - (d + 1)) := fun y hy ↦ by
        obtain ⟨hyQ, hyX⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1
        exact card_powersetCard_filter_subset_eq hQcard (Finset.insert_subset hyQ hXQ)
          (by rw [Finset.card_insert_of_notMem hyX, hXc]) (by omega)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hbad_card X hX)
    · rw [Finset.sum_const, Finset.card_powersetCard, hQcard, smul_eq_mul]
  have hid1 : q.choose k * k.choose d = q.choose d * (q - d).choose (k - d) :=
    Nat.choose_mul (n := q) hdk.le
  have hid2 : (q - d) * (q - (d + 1)).choose (k - (d + 1)) = (q - d).choose (k - d) * (k - d) := by
    have h := Nat.add_one_mul_choose_eq (q - (d + 1)) (k - (d + 1))
    rwa [show q - (d + 1) + 1 = q - d by omega, show k - (d + 1) + 1 = k - d by omega] at h
  have hmul_le : (q - d) * (q.choose k * k.choose d) ≤
      (B_bad * (k - d) * k.choose d) * (q.choose k * k.choose d) := calc
    (q - d) * (q.choose k * k.choose d) = ((q - d) * k.choose d) * q.choose k := by ring
    _ ≤ ((q - d) * k.choose d) * (q.choose d * (B_bad * (q - (d + 1)).choose (k - (d + 1)))) :=
        Nat.mul_le_mul_left _ hcount
    _ = B_bad * k.choose d * (q.choose d * ((q - d) * (q - (d + 1)).choose (k - (d + 1)))) := by
        ring
    _ = B_bad * (k - d) * k.choose d * (q.choose d * (q - d).choose (k - d)) := by rw [hid2]; ring
    _ = (B_bad * (k - d) * k.choose d) * (q.choose k * k.choose d) := by rw [← hid1]
  have hqd_le : q - d ≤ B_bad * (k - d) * k.choose d := Nat.le_of_mul_le_mul_right hmul_le
    (Nat.mul_pos (Nat.choose_pos hkq) (Nat.choose_pos hdk.le))
  omega

/-- Binomial ratio bound `m.choose (q - 1) * m ≤ 2 * q * m.choose q` when `1 ≤ q` and
`2 * q ≤ m`. -/
theorem choose_pred_mul_le {q m : ℕ} (hq1 : 1 ≤ q) (hm2q : 2 * q ≤ m) :
    m.choose (q - 1) * m ≤ 2 * q * m.choose q := by
  have hid : q * m.choose q = (m - (q - 1)) * m.choose (q - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (q - 1))
    calc (q - 1).factorial * (q * m.choose q) = (q * (q - 1).factorial) * m.choose q := by ring
      _ = m.descFactorial q := by
          rw [Nat.mul_factorial_pred (by omega), ← Nat.descFactorial_eq_factorial_mul_choose]
      _ = (m - (q - 1)) * m.descFactorial (q - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hq1, Nat.descFactorial_succ]
      _ = (q - 1).factorial * ((m - (q - 1)) * m.choose (q - 1)) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  calc m.choose (q - 1) * m ≤ m.choose (q - 1) * (2 * (m - (q - 1))) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 2 * ((m - (q - 1)) * m.choose (q - 1)) := by ring
    _ = 2 * q * m.choose q := by rw [← hid]; ring

/-- Lower bound `2 * q ≤ Fintype.card A` in a dense bipartite graph `G ≤ completeBipartiteGraph A B`
when `2 * q / η ≤ ξ`. -/
theorem two_mul_le_card_left_of_dense {A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {d s q : ℕ} (hd1 : 1 ≤ d) (hs1 : 1 ≤ s)
    {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (hξ_2q : 2 * (q : ℝ) / η ≤ ξ)
    (hG : G ≤ completeBipartiteGraph A B) (hn1 : 1 ≤ Fintype.card B)
    (hE_lb : ξ * η * (Fintype.card B : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤
      (#G.edgeFinset : ℝ)) :
    2 * q ≤ Fintype.card A := by
  set m := Fintype.card A
  set n := Fintype.card B
  have hedge_mn : #G.edgeFinset ≤ m * n := by
    rw [← sum_degree_inl_eq_card_edgeFinset hG]
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
    rw [← card_bipartiteRightNeighbors_singleton_eq_degree hG a]; exact Finset.card_le_univ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hs1R : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1
  have hexp1 : (1 : ℝ) ≤ ((d : ℝ) + (s : ℝ) - 1) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by linarith)
  have hn_rpow : (n : ℝ) ≤ (n : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) hexp1
  have hedgeR : (#G.edgeFinset : ℝ) ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast hedge_mn
  have h2qn : 2 * (q : ℝ) * (n : ℝ) ≤ (m : ℝ) * (n : ℝ) := calc
    2 * (q : ℝ) * (n : ℝ)
      ≤ (ξ * η) * (n : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) :=
        mul_le_mul ((div_le_iff₀ hη).mp hξ_2q) hn_rpow hn_pos.le (by positivity)
    _ ≤ (#G.edgeFinset : ℝ) := hE_lb
    _ ≤ (m : ℝ) * (n : ℝ) := hedgeR
  exact_mod_cast le_of_mul_le_mul_right h2qn hn_pos

end HypergraphCliques

end Papers.arxiv_2401_11296
