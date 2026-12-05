module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.CounterexampleFamily

import Mathlib.Combinatorics.Hall.Finite
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import PaperLib.Combinatorics.Domination.Product
import PaperLib.Combinatorics.ExtremalGraphTheory.SeparatedPartition
import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Combinatorics.StructuralDecomposition.Modular

/-!
# Counterexample Extremal Structure (`main2.tex`, Section 2.5, Lemma 2.17)

Extremal degree bounds, component decomposition, and uniqueness of `counterexampleH n` as the
extremal graph for `counterexampleFamily` for sufficiently large `n ≡ 2 (mod 4)` (Lemma 2.17,
`\label{extremal graphs for counterexample}` of Byrne, Desai, and Tait, `arXiv:2401.07266`,
`main2.tex`, lines 513–524). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2401.07266».extremal_graphs_for_counterexample` (Lemma 2.17)

## Source correspondence

Corresponds to `main2.tex`, Section 2.5 (`\label{subsection
counterexample}`, lines 513–524, Lemma 2.17 `\label{extremal graphs for counterexample}`).
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

private lemma card_edgeFinset_congr_ce {V : Type*} {G : SimpleGraph V}
    (f₁ f₂ : Fintype G.edgeSet) :
    (@edgeFinset V G f₁).card = (@edgeFinset V G f₂).card := by
  have h : f₁ = f₂ := Subsingleton.elim _ _; subst h; rfl

private lemma degree_congr_ce {V : Type*} {G : SimpleGraph V} {v : V}
    (f₁ f₂ : Fintype (G.neighborSet v)) :
    (@degree V G v f₁) = (@degree V G v f₂) := by
  have h : f₁ = f₂ := Subsingleton.elim _ _; subst h; rfl

private lemma sum_fintype_congr_ce {α : Type*} (f₁ f₂ : Fintype α) (g₁ g₂ : α → ℕ)
    (hg : ∀ x, g₁ x = g₂ x) :
    ∑ x ∈ @Finset.univ α f₁, g₁ x = ∑ x ∈ @Finset.univ α f₂, g₂ x := by
  have h : f₁ = f₂ := Subsingleton.elim _ _; subst h
  exact Finset.sum_congr rfl fun x _ ↦ hg x

private def copyInduceVal {V W : Type*} {G : SimpleGraph V} {S : Set V} {F : SimpleGraph W}
    (r : F.Copy (G.induce S)) : F.Copy G :=
  ⟨⟨fun w ↦ (r w).1, fun h ↦ r.toHom.map_adj h⟩, fun _ _ h ↦ r.injective (Subtype.ext h)⟩

private lemma card_sdiff_le_card_sdiff_insert_add_one {α : Type*} [DecidableEq α]
    (A S : Finset α) (z : α) : (A \ S).card ≤ (A \ insert z S).card + 1 := by
  have hsub : A \ S ⊆ (A \ insert z S) ∪ {z} := fun w hw ↦ by
    rw [Finset.mem_sdiff] at hw
    by_cases hwz : w = z <;> simp [hw.1, hw.2, hwz]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))

/-! ### 4. Extremal Structure & Lemma 2.17 (`\label{extremal graphs for counterexample}`) -/

private lemma exists_cycleGraph_copy_of_not_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hnot : ¬ G.IsAcyclic) : ∃ m : ℕ, 3 ≤ m ∧ m ≤ Fintype.card V ∧ cycleGraph m ⊑ G := by
  obtain ⟨v, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot
  have hlt := hc.isPath_tail.length_lt; have htail := c.length_tail_add_one hc.not_nil
  exact ⟨c.length, hc.three_le_length, by omega,
    (cycleGraph_isContained_iff hc.three_le_length).mpr ⟨v, c, hc, rfl⟩⟩

private lemma exists_connected_induce_card_eq :
    ∀ {m : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V},
      G.Connected → Fintype.card V = m → ∀ {k : ℕ}, 1 ≤ k → k ≤ m →
        ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).Connected
  | m, V, _, G, hG, hm, k, hk, hkm => by
    classical
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact ⟨Finset.univ, by simp [hm], by
        rw [Finset.coe_univ]; exact G.induceUnivIso.symm.connected_iff.mp hG⟩
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
      have hcard' : Fintype.card ({v}ᶜ : Set V) = m - 1 := by
        have h1 := Fintype.card_subtype_compl (fun x : V ↦ x ∈ ({v} : Set V))
        have h2 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
        change Fintype.card {x : V // ¬ x ∈ ({v} : Set V)} = m - 1; rw [h1, h2, hm]
      obtain ⟨S', hS'_card, hS'_conn⟩ := exists_connected_induce_card_eq hv hcard' hk (by omega)
      refine ⟨S'.map (Function.Embedding.subtype _), by simp [hS'_card], ?_⟩
      have hmS : ∀ {y : V}, y ∈ ((S'.map (Function.Embedding.subtype _) : Finset V) : Set V) →
          ∃ hy : y ∈ ({v}ᶜ : Set V), ⟨y, hy⟩ ∈ S' := fun hy ↦ by simpa using hy
      exact Iso.connected_iff
        { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ x.2)⟩
          invFun := fun y ↦
            ⟨⟨y.1, (hmS y.2).elim fun h _ ↦ h⟩, (hmS y.2).elim fun _ h ↦ h⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } |>.mp
        hS'_conn

private lemma exists_three_k14_of_hall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ v₁ v₂ : V} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂)
    (h12 : v₁ ≠ v₂) (h0 : 8 ≤ (G.neighborFinset v₀ \ {v₀, v₁, v₂}).card)
    (h1 : 8 ≤ (G.neighborFinset v₁ \ {v₀, v₁, v₂}).card)
    (h2 : 12 ≤ (G.neighborFinset v₂ \ {v₀, v₁, v₂}).card ∨
      (12 ≤ (G.neighborFinset v₀ \ {v₀, v₁, v₂}).card ∧
       12 ≤ (G.neighborFinset v₁ \ {v₀, v₁, v₂}).card ∧
       4 ≤ (G.neighborFinset v₂ \ {v₀, v₁, v₂}).card)) :
    sigmaGraph (fun _ : Fin 3 ↦ starGraph (0 : Fin 5)) ⊑ G := by
  let v : Fin 3 → V := ![v₀, v₁, v₂]
  let t : Fin 3 × Fin 4 → Finset V := fun p ↦ G.neighborFinset (v p.1) \ {v₀, v₁, v₂}
  have hall : ∀ S : Finset (Fin 3 × Fin 4), S.card ≤ (S.biUnion t).card := fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hSne; · simp
    let I := S.image Prod.fst
    have hSI : S.card ≤ I.card * 4 := (Finset.card_le_card fun p hp ↦ Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩).trans (by simp [I])
    have hit : ∀ i ∈ I, (t (i, 0)).card ≤ (S.biUnion t).card := fun i hi ↦ by
      obtain ⟨⟨i', j⟩, hij, rfl⟩ := Finset.mem_image.mp hi
      simpa [t] using Finset.card_le_card (Finset.subset_biUnion_of_mem t hij)
    have hI3 : I.card ≤ 3 := (Finset.card_le_univ I).trans (Fintype.card_fin 3).le
    rcases h2 with h2a | ⟨h0a, h1a, h2a⟩
    · by_cases hi2 : (2 : Fin 3) ∈ I
      · exact (hSI.trans (Nat.mul_le_mul_right 4 hI3)).trans (h2a.trans (hit 2 hi2))
      · have hI2 : I ⊆ {0, 1} := fun i hi ↦ by fin_cases i <;> simp_all
        obtain ⟨⟨i, j⟩, hp⟩ := hSne; have hpI : i ∈ I := Finset.mem_image_of_mem _ hp
        have h8p : 8 ≤ (t (i, 0)).card := by
          fin_cases i <;> [exact h0; exact h1; exact absurd hpI hi2]
        exact (hSI.trans (Nat.mul_le_mul_right 4 ((Finset.card_le_card hI2).trans
          Finset.card_le_two))).trans (h8p.trans (hit i hpI))
    · by_cases hi0 : (0 : Fin 3) ∈ I
      · exact (hSI.trans (Nat.mul_le_mul_right 4 hI3)).trans (h0a.trans (hit 0 hi0))
      · by_cases hi1 : (1 : Fin 3) ∈ I
        · exact (hSI.trans (Nat.mul_le_mul_right 4 hI3)).trans (h1a.trans (hit 1 hi1))
        · have hI1 : I ⊆ {2} := fun i hi ↦ by fin_cases i <;> simp_all
          obtain ⟨⟨i, j⟩, hp⟩ := hSne; have hpI : i ∈ I := Finset.mem_image_of_mem _ hp
          have h2p : i = 2 := Finset.mem_singleton.mp (hI1 hpI)
          subst h2p
          exact (hSI.trans (Nat.mul_le_mul_right 4 ((Finset.card_le_card hI1).trans
            (Finset.card_singleton _).le))).trans (h2a.trans (hit 2 hpI))
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let g : (Σ _ : Fin 3, Fin 5) → V := fun ⟨i, k⟩ ↦
    if k = 0 then v i else f (i, ⟨k.val - 1, by omega⟩)
  have hf_not : ∀ p, f p ≠ v₀ ∧ f p ≠ v₁ ∧ f p ≠ v₂ := fun p ↦ by
    simpa [t, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp (hfmem p)).2
  refine ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, fun u v heq ↦ by
    rcases u with ⟨i₁, k₁⟩; rcases v with ⟨i₂, k₂⟩
    change g ⟨i₁, k₁⟩ = g ⟨i₂, k₂⟩ at heq
    dsimp only [g] at heq; split_ifs at heq with hk1 hk2
    · subst hk1; subst hk2
      have hi : i₁ = i₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> first
          | rfl | exact absurd heq h01 | exact absurd heq h02 | exact absurd heq h12
          | exact absurd heq.symm h01 | exact absurd heq.symm h02 | exact absurd heq.symm h12
      subst hi; rfl
    · exfalso; obtain ⟨h0', h1', h2'⟩ := hf_not (i₂, ⟨k₂.val - 1, by omega⟩)
      fin_cases i₁ <;> [exact h0' heq.symm; exact h1' heq.symm; exact h2' heq.symm]
    · exfalso; obtain ⟨h0', h1', h2'⟩ := hf_not (i₁, ⟨k₁.val - 1, by omega⟩)
      fin_cases i₂ <;> [exact h0' heq; exact h1' heq; exact h2' heq]
    · obtain ⟨rfl, hj⟩ := Prod.ext_iff.mp (hfinj heq)
      exact congrArg (Sigma.mk i₁)
        (Fin.ext (by have := congrArg Fin.val hj; dsimp at this; omega))⟩⟩
  · rcases a with ⟨i, k₁⟩; rcases b with ⟨j, k₂⟩
    obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk (fun _ : Fin 3 ↦ starGraph (0 : Fin 5)) k₁ k₂).mp hab
    rw [starGraph_adj] at hadj; rcases hadj with ⟨hne, rfl | rfl⟩
    · simp only [g, ↓reduceIte, hne.symm]
      exact (G.mem_neighborFinset _ _).mp
        (Finset.mem_sdiff.mp (hfmem (i, ⟨k₂.val - 1, by omega⟩))).1
    · simp only [g, ↓reduceIte, hne]
      exact ((G.mem_neighborFinset _ _).mp
        (Finset.mem_sdiff.mp (hfmem (i, ⟨k₁.val - 1, by omega⟩))).1).symm

private lemma exists_deg_le_eleven_pair {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hfree : (sigmaGraph fun _ : Fin 3 ↦ starGraph (0 : Fin 5)).Free G) :
    ∃ x y : Fin n, x ≠ y ∧ ∀ z, z ≠ x → z ≠ y → (G.neighborFinset z \ {x, y}).card ≤ 11 := by
  have hneU : (Finset.univ : Finset (Fin n)).Nonempty := Finset.card_pos.mp (by simp; omega)
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun w ↦ G.degree w) hneU
  have hneEx : (Finset.univ.erase x).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨y, hy_mem, hy⟩ := Finset.exists_max_image (Finset.univ.erase x)
    (fun w ↦ (G.neighborFinset w \ {x}).card) hneEx
  have hxy : x ≠ y := (Finset.mem_erase.mp hy_mem).1.symm
  refine ⟨x, y, hxy, fun z hzx hzy ↦ ?_⟩; by_contra! h12
  have hz_le_x : 12 ≤ G.degree x := by
    have hzx_deg := hx z (Finset.mem_univ z); rw [← G.card_neighborFinset_eq_degree] at hzx_deg
    exact ((by omega : 12 ≤ (G.neighborFinset z \ {x, y}).card).trans
      (Finset.card_le_card Finset.sdiff_subset)).trans hzx_deg
  have hx_sdiff : 8 ≤ (G.neighborFinset x \ {x, y, z}).card := by
    have h1 := card_sdiff_le_card_sdiff_insert_add_one (G.neighborFinset x) {x, y} z
    have h2 := card_sdiff_le_card_sdiff_insert_add_one (G.neighborFinset x) {x} y
    have h3 : G.degree x ≤ (G.neighborFinset x \ {x}).card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw ↦ Finset.mem_sdiff.mpr
        ⟨hw, by simp [(G.ne_of_adj ((G.mem_neighborFinset x w).mp hw)).symm]⟩
    have heq1 : (insert z ({x, y} : Finset (Fin n))) = {x, y, z} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have heq2 : (insert y ({x} : Finset (Fin n))) = {x, y} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq1] at h1; rw [heq2] at h2; omega
  have hz_le_y : 12 ≤ (G.neighborFinset y \ {x}).card := by
    have hsub : G.neighborFinset z \ {x, y} ⊆ G.neighborFinset z \ {x} := fun w hw ↦ by
      rw [Finset.mem_sdiff] at hw ⊢; exact ⟨hw.1, fun h ↦ hw.2 (by simp_all)⟩
    exact ((by omega : 12 ≤ (G.neighborFinset z \ {x, y}).card).trans
      (Finset.card_le_card hsub)).trans (hy z (Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩))
  have hy_sdiff : 8 ≤ (G.neighborFinset y \ {x, y, z}).card := by
    have h1 := card_sdiff_le_card_sdiff_insert_add_one (G.neighborFinset y) {x, y} z
    have h2 : G.neighborFinset y \ {x} ⊆ G.neighborFinset y \ {x, y} := fun w hw ↦ by
      rw [Finset.mem_sdiff] at hw ⊢
      exact ⟨hw.1, by simp_all [(G.ne_of_adj ((G.mem_neighborFinset y w).mp hw.1)).symm]⟩
    have heq1 : (insert z ({x, y} : Finset (Fin n))) = {x, y, z} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq1] at h1; have hc := Finset.card_le_card h2; omega
  have hz_sdiff : 12 ≤ (G.neighborFinset z \ {x, y, z}).card := by
    have hsub : G.neighborFinset z \ {x, y} ⊆ G.neighborFinset z \ {x, y, z} := fun w hw ↦ by
      rw [Finset.mem_sdiff] at hw ⊢
      have hwz := (G.ne_of_adj ((G.mem_neighborFinset z w).mp hw.1)).symm
      exact ⟨hw.1, fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl <;> simp_all⟩
    exact (by omega : 12 ≤ (G.neighborFinset z \ {x, y}).card).trans (Finset.card_le_card hsub)
  exact hfree (exists_three_k14_of_hall hxy hzx.symm hzy.symm hx_sdiff hy_sdiff (Or.inl hz_sdiff))

private lemma forall_deg_le_three_of_large_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (sigmaGraph fun _ : Fin 3 ↦ starGraph (0 : Fin 5)).Free G)
    {x y : V} (hxy : x ≠ y)
    (hx : 13 ≤ (G.neighborFinset x \ {x, y}).card)
    (hy : 13 ≤ (G.neighborFinset y \ {x, y}).card) :
    ∀ z, z ≠ x → z ≠ y → (G.neighborFinset z \ {x, y}).card ≤ 3 := fun z hzx hzy ↦ by
  by_contra! h4
  have h1 := card_sdiff_le_card_sdiff_insert_add_one (G.neighborFinset x) {x, y} z
  have h2 := card_sdiff_le_card_sdiff_insert_add_one (G.neighborFinset y) {x, y} z
  have heq : (insert z ({x, y} : Finset V)) = {x, y, z} := by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [heq] at h1 h2
  have hz4 : 4 ≤ (G.neighborFinset z \ {x, y, z}).card := by
    have hsub : G.neighborFinset z \ {x, y} ⊆ G.neighborFinset z \ {x, y, z} := fun w hw ↦ by
      rw [Finset.mem_sdiff] at hw ⊢
      have hwz := (G.ne_of_adj ((G.mem_neighborFinset z w).mp hw.1)).symm
      exact ⟨hw.1, fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl <;> simp_all⟩
    exact (by omega : 4 ≤ (G.neighborFinset z \ {x, y}).card).trans (Finset.card_le_card hsub)
  exact hfree (exists_three_k14_of_hall hxy hzx.symm hzy.symm (by omega) (by omega)
    (Or.inr ⟨by omega, by omega, hz4⟩))

private lemma edist_getVert_le {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), G.edist u (p.getVert k) ≤ k
  | _, _, .nil, _ => by simp
  | _, _, .cons _ _, 0 => by simp
  | _, _, .cons hadj q, k + 1 =>
    (G.edist_triangle.trans (add_le_add (le_of_eq (edist_eq_one_iff_adj.mpr hadj))
      (edist_getVert_le q k))).trans_eq (by push_cast; ring)

private lemma edist_mem_support_le_length {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {z : V}, z ∈ p.support → G.edist u z ≤ p.length
  | _, _, .nil, _, hz => by simp_all
  | _, _, .cons hadj q, z, hz => by
    rw [Walk.support_cons] at hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp
    · exact (G.edist_triangle.trans (add_le_add (le_of_eq (edist_eq_one_iff_adj.mpr hadj))
        (edist_mem_support_le_length q hz'))).trans_eq (by simp [add_comm])

private lemma connected_induce_metricBall {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) :
    (G.induce (G.metricBall v r)).Connected := by
  have : Nonempty (G.metricBall v r) := ⟨⟨v, G.self_mem_metricBall v r⟩⟩
  have hr : ∀ z : G.metricBall v r,
      (G.induce (G.metricBall v r)).Reachable ⟨v, G.self_mem_metricBall v r⟩ z := fun ⟨z, hz⟩ ↦ by
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hz
    exact ⟨p.induce _ fun _ hw ↦ (edist_mem_support_le_length p hw).trans (Nat.cast_le.mpr hp)⟩
  exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩

private def sumCopyInduceUnion {V W₁ W₂ : Type*} [DecidableEq V] {H : SimpleGraph V}
    {R₁ : SimpleGraph W₁} {R₂ : SimpleGraph W₂} {A₁ A₂ : Finset V} (hdisj : Disjoint A₁ A₂)
    (r₁ : R₁.Copy (H.induce (A₁ : Set V))) (r₂ : R₂.Copy (H.induce (A₂ : Set V))) :
    (R₁ ⊕g R₂).Copy (H.induce ((A₁ ∪ A₂ : Finset V) : Set V)) :=
  ⟨⟨Sum.elim
    (fun w ↦ ⟨(r₁ w).1, Finset.mem_coe.mpr (Finset.mem_union_left _ (r₁ w).2)⟩)
    (fun w ↦ ⟨(r₂ w).1, Finset.mem_coe.mpr (Finset.mem_union_right _ (r₂ w).2)⟩),
    fun {u v} huv ↦ by rcases u with u | u <;> rcases v with v | v <;> first
      | exact r₁.toHom.map_adj (sum_adj_inl.mp huv)
      | exact r₂.toHom.map_adj (sum_adj_inr.mp huv) | cases huv⟩,
    fun u v heq ↦ by
      have hv := congrArg Subtype.val heq
      rcases u with u | u <;> rcases v with v | v
      · exact congrArg Sum.inl (r₁.injective (Subtype.ext hv))
      · exact (Finset.disjoint_left.mp hdisj (r₁ u).2 (hv ▸ (r₂ v).2)).elim
      · exact (Finset.disjoint_left.mp hdisj (r₁ v).2 (hv.symm ▸ (r₂ u).2)).elim
      · exact congrArg Sum.inr (r₂.injective (Subtype.ext hv))⟩

private lemma component_card_le_of_free_four_five {V : Type*} [Fintype V] {C : SimpleGraph V}
    [DecidableRel C.Adj] (hC : C.Connected) (hdeg : ∀ v : V, C.degree v ≤ 11)
    (hfree : ∀ X₁ X₂ X₃ X₄ : SimpleGraph (Fin 5),
      X₁.Connected → X₂.Connected → X₃.Connected → X₄.Connected →
      ((X₁ ⊕g X₂) ⊕g (X₃ ⊕g X₄)).Free C) :
    Fintype.card V ≤ 4 * 12 ^ 8 := by
  classical
  by_contra! hbig
  have pick : ∀ S : Finset V, S.card ≤ 3 → ∃ w : V, ∀ u ∈ S, w ∉ C.metricBall u 8 := fun S hS ↦ by
    let U : Finset V := S.biUnion fun u ↦ (C.finite_metricBall u 8).toFinset
    have hU : U.card ≤ 3 * 12 ^ 8 := by
      calc U.card ≤ ∑ u ∈ S, ((C.finite_metricBall u 8).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ S, (11 + 1) ^ 8 := Finset.sum_le_sum fun u _ ↦ by
          rw [← Set.ncard_coe_finset, (C.finite_metricBall u 8).coe_toFinset]
          exact C.ncard_metricBall_le hdeg u 8
        _ = S.card * 12 ^ 8 := by
          rw [Finset.sum_const, smul_eq_mul, show (11 + 1 : ℕ) = 12 from rfl]
        _ ≤ 3 * 12 ^ 8 := Nat.mul_le_mul_right _ hS
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_univ]; omega : U.card < (Finset.univ : Finset V).card)
    exact ⟨w, fun u hu hwb ↦
      hw (Finset.mem_biUnion.mpr ⟨u, hu, (C.finite_metricBall u 8).mem_toFinset.mpr hwb⟩)⟩
  obtain ⟨v0⟩ := hC.nonempty
  obtain ⟨v1, hv1⟩ := pick {v0} ((Finset.card_singleton v0).trans_le (by decide))
  obtain ⟨v2, hv2⟩ := pick {v0, v1} (Finset.card_le_two.trans (by decide))
  obtain ⟨v3, hv3⟩ := pick {v0, v1, v2} Finset.card_le_three
  let vs : Fin 4 → V := ![v0, v1, v2, v3]
  have hvis : ∀ i j : Fin 4, i ≠ j → 8 < C.edist (vs i) (vs j) := fun i j hij ↦ by
    have hm : ∀ {a b : V}, b ∉ C.metricBall a 8 → 8 < C.edist a b := fun h ↦ by
      rw [mem_metricBall_iff, not_le] at h; exact h
    have h01 := hm (hv1 v0 (by simp)); have h02 := hm (hv2 v0 (by simp))
    have h12 := hm (hv2 v1 (by simp)); have h03 := hm (hv3 v0 (by simp))
    have h13 := hm (hv3 v1 (by simp)); have h23 := hm (hv3 v2 (by simp))
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
      | exact C.edist_comm ▸ h01 | exact C.edist_comm ▸ h02 | exact C.edist_comm ▸ h03
      | exact C.edist_comm ▸ h12 | exact C.edist_comm ▸ h13 | exact C.edist_comm ▸ h23
  have hball : ∀ i : Fin 4, ∃ T : Finset V, T.card = 5 ∧ (T : Set V) ⊆ C.metricBall (vs i) 4 ∧
      (C.induce (T : Set V)).Connected := fun i ↦ by
    have hb5 : 5 ≤ (C.metricBall (vs i) 4).ncard := by
      by_cases hall : Set.univ ⊆ C.metricBall (vs i) 4
      · have : C.metricBall (vs i) 4 = Set.univ := Set.Subset.antisymm (Set.subset_univ _) hall
        simpa [this, Set.ncard_univ, Nat.card_eq_fintype_card] using (by omega : 5 ≤ Fintype.card V)
      · rw [Set.not_subset] at hall; obtain ⟨y, -, hy⟩ := hall
        rw [mem_metricBall_iff, not_le] at hy; let q := (hC (vs i) y).some.toPath
        have hq5 : 5 ≤ q.1.length := by
          have : ((4 : ℕ) : ℕ∞) < q.1.length := lt_of_lt_of_le hy q.1.edist_le
          exact_mod_cast this
        let f : Fin 5 → C.metricBall (vs i) 4 := fun k ↦ ⟨q.1.getVert k.val, mem_metricBall_iff.mpr
          ((edist_getVert_le q.1 k.val).trans (by exact_mod_cast (by omega : k.val ≤ 4)))⟩
        have hfinj : Function.Injective f := fun a b hab ↦ Fin.ext <|
          q.2.getVert_injOn (by simp; omega) (by simp; omega) (congrArg Subtype.val hab)
        have := Fintype.ofFinite (C.metricBall (vs i) 4)
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact (by simp : 5 = Fintype.card (Fin 5)) ▸ Fintype.card_le_of_injective f hfinj
    have := Fintype.ofFinite (C.metricBall (vs i) 4)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hb5
    obtain ⟨S, hSc, hSconn⟩ := exists_connected_induce_card_eq
      (connected_induce_metricBall C (vs i) 4) rfl (by omega) hb5
    refine ⟨S.map (Function.Embedding.subtype _), by simp [hSc], fun z hz ↦ by
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz); exact w.2, ?_⟩
    have hmS : ∀ {y : V}, y ∈ ((S.map (Function.Embedding.subtype _) : Finset V) : Set V) →
        ∃ hy : y ∈ C.metricBall (vs i) 4, ⟨y, hy⟩ ∈ S := fun hy ↦ by simpa using hy
    exact Iso.connected_iff
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ x.2)⟩
        invFun := fun y ↦
          ⟨⟨y.1, (hmS y.2).elim fun h _ ↦ h⟩, (hmS y.2).elim fun _ h ↦ h⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } |>.mp hSconn
  choose T hTc hTsub hTconn using hball
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (T i) (T j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun z hzi hzj ↦ by
      have htri : C.edist (vs i) (vs j) ≤ 8 := by
        calc C.edist (vs i) (vs j) ≤ C.edist (vs i) z + C.edist z (vs j) := C.edist_triangle
          _ = C.edist (vs i) z + C.edist (vs j) z := by rw [C.edist_comm (u := z) (v := vs j)]
          _ ≤ (4 : ℕ∞) + 4 :=
            add_le_add (mem_metricBall_iff.mp (hTsub i hzi)) (mem_metricBall_iff.mp (hTsub j hzj))
          _ = 8 := by norm_cast
      exact not_le_of_gt (hvis i j hij) htri
  let eqv : ∀ i : Fin 4, Fin 5 ≃ T i := fun i ↦ (T i).equivFinOfCardEq (hTc i) |>.symm
  let X : ∀ i : Fin 4, SimpleGraph (Fin 5) := fun i ↦ (C.induce (T i : Set V)).comap (eqv i)
  let r : ∀ i : Fin 4, (X i).Copy (C.induce (T i : Set V)) := fun i ↦
    ⟨⟨eqv i, fun h ↦ h⟩, (eqv i).injective⟩
  have h0123 : Disjoint (T 0 ∪ T 1) (T 2 ∪ T 3) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hdisj 0 2 (by decide), hdisj 0 3 (by decide)⟩,
      Finset.disjoint_union_right.mpr ⟨hdisj 1 2 (by decide), hdisj 1 3 (by decide)⟩⟩
  exact hfree (X 0) (X 1) (X 2) (X 3)
    (((Iso.comap (eqv 0) _).connected_iff).mpr (hTconn 0))
    (((Iso.comap (eqv 1) _).connected_iff).mpr (hTconn 1))
    (((Iso.comap (eqv 2) _).connected_iff).mpr (hTconn 2))
    (((Iso.comap (eqv 3) _).connected_iff).mpr (hTconn 3))
    ⟨copyInduceVal (sumCopyInduceUnion h0123
      (sumCopyInduceUnion (hdisj 0 1 (by decide)) (r 0) (r 1))
      (sumCopyInduceUnion (hdisj 2 3 (by decide)) (r 2) (r 3)))⟩

private lemma exists_two_disjoint_edges_of_degree_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3)
    {E : Finset (Sym2 V)} (hE_sub : ∀ e ∈ E, e ∈ G.edgeFinset) (hE_card : 6 ≤ E.card) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      s(a, b) ∈ E ∧ s(c, d) ∈ E := by
  classical
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
  induction e₁ using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := G.mem_edgeFinset.mp (hE_sub _ he₁)
  let bad := E.filter fun e ↦ a ∈ e ∨ b ∈ e
  have hbad_sub : bad ⊆ G.incidenceFinset a ∪ G.incidenceFinset b := fun e he ↦ by
    obtain ⟨heE, ha | hb⟩ := Finset.mem_filter.mp he
    · exact Finset.mem_union_left _
        (G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp (hE_sub e heE), ha⟩)
    · exact Finset.mem_union_right _
        (G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp (hE_sub e heE), hb⟩)
  have hinter : (G.incidenceFinset a ∩ G.incidenceFinset b).Nonempty :=
    ⟨s(a, b), Finset.mem_inter.mpr ⟨G.mem_incidenceFinset.mpr ⟨hab, Sym2.mem_mk_left _ _⟩,
      G.mem_incidenceFinset.mpr ⟨hab, Sym2.mem_mk_right _ _⟩⟩⟩
  have hbad_le : bad.card ≤ 5 := by
    have hc := Finset.card_union_add_card_inter (G.incidenceFinset a) (G.incidenceFinset b)
    rw [G.card_incidenceFinset_eq_degree a, G.card_incidenceFinset_eq_degree b] at hc
    have hpos := Finset.card_pos.mpr hinter; have hda := hdeg a; have hdb := hdeg b
    exact (Finset.card_le_card hbad_sub).trans (by omega)
  obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun e ↦ a ∈ e ∨ b ∈ e) E)
    change (E \ bad).card + bad.card = E.card at this; omega : 0 < (E \ bad).card)
  obtain ⟨he₂E, he₂_bad⟩ := Finset.mem_sdiff.mp he₂
  induction e₂ using Sym2.ind with | _ c d =>
  have hcd : G.Adj c d := G.mem_edgeFinset.mp (hE_sub _ he₂E)
  have hnot : ¬ (a ∈ s(c, d) ∨ b ∈ s(c, d)) := fun h ↦ he₂_bad (Finset.mem_filter.mpr ⟨he₂E, h⟩)
  simp only [Sym2.mem_iff, not_or] at hnot
  exact ⟨a, b, c, d, hab.ne, hnot.1.1, hnot.1.2, hnot.2.1, hnot.2.2, hcd.ne, he₁, he₂E⟩

private lemma exists_connected_fin_copy_in_component {V : Type*} [Finite V]
    {H : SimpleGraph V} {R : Set V} (c : (H.induce R).ConnectedComponent)
    {k : ℕ} (hk : 1 ≤ k) (hkc : k ≤ Nat.card ↥c) :
    ∃ (A : Finset V) (X : SimpleGraph (Fin k)), A.card = k ∧
      (∀ a ∈ A, ∃ h : a ∈ R, (H.induce R).connectedComponentMk ⟨a, h⟩ = c) ∧
      X.Connected ∧ Nonempty (X.Copy (H.induce (A : Set V))) := by
  classical
  have := Fintype.ofFinite ↥c; rw [Nat.card_eq_fintype_card] at hkc
  obtain ⟨U, hUc, hUconn⟩ := exists_connected_induce_card_eq c.connected_toSimpleGraph rfl hk hkc
  let eqU : Fin k ≃ U := (U.equivFinOfCardEq hUc).symm
  let φ : ↥c ↪ V := ⟨fun z ↦ z.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
  refine ⟨U.map φ, (c.toSimpleGraph.induce (U : Set ↥c)).comap eqU, by simp [hUc],
    fun a ha ↦ ?_, ((Iso.comap eqU _).connected_iff).mpr hUconn,
    ⟨⟨⟨fun i ↦ ⟨(eqU i).1.1.1, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (eqU i).2)⟩,
      fun hadj ↦ hadj⟩, fun i j h ↦ by
        have hv := congrArg Subtype.val h
        exact eqU.injective (Subtype.ext (Subtype.ext (Subtype.ext hv)))⟩⟩⟩
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp ha
  exact ⟨z.1.2, (ConnectedComponent.mem_supp_iff _ _).mp z.2⟩

private lemma k26_sum_isContained_of_disjoint {V W : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x y : V} (hxy : x ≠ y)
    {A : Finset V} (hxA : x ∉ A) (hyA : y ∉ A)
    (hN : 6 ≤ ((H.neighborFinset x ∩ H.neighborFinset y) \ insert x (insert y A)).card)
    {R : SimpleGraph W} (r : R.Copy (H.induce (A : Set V))) :
    completeBipartiteGraph (Fin 2) (Fin 6) ⊕g R ⊑ H := by
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hN
  let eqS : Fin 6 ≃ S := (S.equivFinOfCardEq hScard).symm
  let gfun : (Fin 2 ⊕ Fin 6) ⊕ W → V := fun
    | .inl (.inl 0) => x
    | .inl (.inl 1) => y
    | .inl (.inr j) => (eqS j).1
    | .inr w => (r w).1
  have hSmem : ∀ j : Fin 6, (eqS j).1 ∈ H.neighborFinset x ∧ (eqS j).1 ∈ H.neighborFinset y ∧
      (eqS j).1 ≠ x ∧ (eqS j).1 ≠ y ∧ (eqS j).1 ∉ A := fun j ↦ by
    have hm := Finset.mem_sdiff.mp (hSsub (eqS j).2)
    rw [Finset.mem_inter] at hm; simp only [Finset.mem_insert, not_or] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  refine ⟨⟨⟨gfun, fun {u v} huv ↦ ?_⟩, fun u v heq ↦ ?_⟩⟩
  · rcases u with (a | j) | w <;> rcases v with (b | k) | z
    · simp at huv
    · fin_cases a <;> [exact (H.mem_neighborFinset x _).mp (hSmem k).1;
        exact (H.mem_neighborFinset y _).mp (hSmem k).2.1]
    · cases huv
    · fin_cases b <;> [exact ((H.mem_neighborFinset x _).mp (hSmem j).1).symm;
        exact ((H.mem_neighborFinset y _).mp (hSmem j).2.1).symm]
    · simp at huv
    · cases huv
    · cases huv
    · cases huv
    · exact r.toHom.map_adj (sum_adj_inr.mp huv)
  · change gfun u = gfun v at heq
    rcases u with (a | j) | w <;> rcases v with (b | k) | z
    · fin_cases a <;> fin_cases b <;> first
        | rfl | exact absurd heq hxy | exact absurd heq hxy.symm
    · fin_cases a <;> [exact absurd heq.symm (hSmem k).2.2.1;
        exact absurd heq.symm (hSmem k).2.2.2.1]
    · fin_cases a
      · have h' : x = (r z).1 := heq; exact absurd (h' ▸ (r z).2) hxA
      · have h' : y = (r z).1 := heq; exact absurd (h' ▸ (r z).2) hyA
    · fin_cases b <;> [exact absurd heq (hSmem j).2.2.1;
        exact absurd heq (hSmem j).2.2.2.1]
    · exact congrArg (Sum.inl ∘ Sum.inr) (eqS.injective (Subtype.ext heq))
    · have h' : (eqS j).1 = (r z).1 := heq; exact absurd (h' ▸ (r z).2) (hSmem j).2.2.2.2
    · fin_cases b
      · have h' : x = (r w).1 := heq.symm; exact absurd (h' ▸ (r w).2) hxA
      · have h' : y = (r w).1 := heq.symm; exact absurd (h' ▸ (r w).2) hyA
    · have h' : (eqS k).1 = (r w).1 := heq.symm; exact absurd (h' ▸ (r w).2) (hSmem k).2.2.2.2
    · exact congrArg Sum.inr (r.injective (Subtype.ext heq))

private lemma c3_c3_cyc_isContained_of_disjoint {V : Type*}
    {H : SimpleGraph V} {x y a b c d : V} {A : Finset V}
    (hxy : x ≠ y) (hxA : x ∉ A) (hyA : y ∉ A)
    (hax : a ≠ x) (hay : a ≠ y) (haA : a ∉ A) (hbx : b ≠ x) (hby : b ≠ y) (hbA : b ∉ A)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcA : c ∉ A) (hdx : d ≠ x) (hdy : d ≠ y) (hdA : d ∉ A)
    (hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hxa : H.Adj x a) (hxb : H.Adj x b) (hab : H.Adj a b)
    (hyc : H.Adj y c) (hyd : H.Adj y d) (hcd : H.Adj c d)
    {m : ℕ} (r : (cycleGraph m).Copy (H.induce (A : Set V))) :
    cycleGraph m ⊕g (cycleGraph 3 ⊕g cycleGraph 3) ⊑ H := by
  rcases hdist with ⟨hab', hac', had', hbc', hbd', hcd'⟩
  let v6 : Fin 3 ⊕ Fin 3 → V := fun
    | .inl 0 => x | .inl 1 => a | .inl 2 => b
    | .inr 0 => y | .inr 1 => c | .inr 2 => d
  have hv_not : ∀ s, v6 s ∉ A := fun s ↦ by
    rcases s with p | p <;> fin_cases p <;> assumption
  have hv_inj : Function.Injective v6 := fun s t h ↦ by
    rcases s with p | p <;> rcases t with q | q <;> fin_cases p <;> fin_cases q <;> first
      | rfl | exact absurd h hxy | exact absurd h hxy.symm
      | exact absurd h hax | exact absurd h hax.symm | exact absurd h hay | exact absurd h hay.symm
      | exact absurd h hbx | exact absurd h hbx.symm | exact absurd h hby | exact absurd h hby.symm
      | exact absurd h hcx | exact absurd h hcx.symm | exact absurd h hcy | exact absurd h hcy.symm
      | exact absurd h hdx | exact absurd h hdx.symm | exact absurd h hdy | exact absurd h hdy.symm
      | exact absurd h hab' | exact absurd h hab'.symm
      | exact absurd h hac' | exact absurd h hac'.symm
      | exact absurd h had' | exact absurd h had'.symm
      | exact absurd h hbc' | exact absurd h hbc'.symm
      | exact absurd h hbd' | exact absurd h hbd'.symm
      | exact absurd h hcd' | exact absurd h hcd'.symm
  refine ⟨⟨⟨Sum.elim (fun i ↦ (r i).1) v6, fun {u v} huv ↦ ?_⟩, fun u v heq ↦ ?_⟩⟩
  · rcases u with i | (p | p) <;> rcases v with j | (q | q)
    · exact r.toHom.map_adj (sum_adj_inl.mp huv)
    · cases huv
    · cases huv
    · cases huv
    · have hne : p ≠ q := (cycleGraph 3).ne_of_adj (sum_adj_inl.mp (sum_adj_inr.mp huv))
      fin_cases p <;> fin_cases q <;> first
        | exact absurd rfl hne | exact hxa | exact hxb | exact hxa.symm
        | exact hab | exact hxb.symm | exact hab.symm
    · cases sum_adj_inr.mp huv
    · cases huv
    · cases sum_adj_inr.mp huv
    · have hne : p ≠ q := (cycleGraph 3).ne_of_adj (sum_adj_inr.mp (sum_adj_inr.mp huv))
      fin_cases p <;> fin_cases q <;> first
        | exact absurd rfl hne | exact hyc | exact hyd | exact hyc.symm
        | exact hcd | exact hyd.symm | exact hcd.symm
  · rcases u with i | s <;> rcases v with j | t
    · exact congrArg Sum.inl (r.injective (Subtype.ext heq))
    · have hv : (r i).1 = v6 t := heq
      exact (hv_not t (hv ▸ (r i).2)).elim
    · have hv : v6 s = (r j).1 := heq
      exact (hv_not s (hv.symm ▸ (r j).2)).elim
    · exact congrArg Sum.inr (hv_inj heq)

private lemma induce_compl_pair_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {d : ℕ}
    (hd : ∀ z, z ≠ x → z ≠ y → (G.neighborFinset z \ {x, y}).card ≤ d)
    (u : ↥(({x, y} : Finset V) : Set V)ᶜ) :
    (G.induce (({x, y} : Finset V) : Set V)ᶜ).degree u ≤ d := by
  classical
  have hun := (by simpa [not_or] using u.2 : u.1 ≠ x ∧ u.1 ≠ y)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ((G.induce (({x, y} : Finset V) : Set V)ᶜ).neighborFinset u).image Subtype.val ⊆
      G.neighborFinset u.1 \ {x, y} := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    have hzn := (by simpa [not_or] using z.2 : z.1 ≠ x ∧ z.1 ≠ y)
    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((SimpleGraph.mem_neighborFinset _ u z).mp hz), by simp [hzn.1, hzn.2]⟩
  calc _ = (((G.induce _).neighborFinset u).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset u.1 \ {x, y}).card := Finset.card_le_card hsub
    _ ≤ d := hd u.1 hun.1 hun.2

private lemma component_degree_le_ce {V : Type*} [Fintype V] {W : SimpleGraph V}
    [DecidableRel W.Adj] {d : ℕ} (hd : ∀ u, W.degree u ≤ d)
    (c : W.ConnectedComponent) (u : ↥c) :
    (by classical exact c.toSimpleGraph.degree u) ≤ d := by
  classical
  rw [← c.toSimpleGraph.card_neighborFinset_eq_degree]
  let emb : ↥c ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (c.toSimpleGraph.neighborFinset u).map emb ⊆ W.neighborFinset u.1 := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact (W.mem_neighborFinset _ _).mpr ((c.toSimpleGraph.mem_neighborFinset u v).mp hv)
  exact ((Finset.card_map emb).symm.trans_le (Finset.card_le_card hsub)).trans
    ((W.card_neighborFinset_eq_degree u.1).symm ▸ hd u.1)

private lemma disj_comp_ce {V : Type*} {R : Set V} {W : SimpleGraph R}
    {c₁ c₂ : W.ConnectedComponent} {A₁ A₂ : Finset V} (hne : c₁ ≠ c₂)
    (h1 : ∀ a ∈ A₁, ∃ h : a ∈ R, W.connectedComponentMk ⟨a, h⟩ = c₁)
    (h2 : ∀ a ∈ A₂, ∃ h : a ∈ R, W.connectedComponentMk ⟨a, h⟩ = c₂) : Disjoint A₁ A₂ :=
  Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
    obtain ⟨_, hc1⟩ := h1 a ha₁; obtain ⟨_, hc2⟩ := h2 a ha₂; exact hne (hc1.symm.trans hc2)

private lemma pair_compl_facts {n : ℕ} (H' : SimpleGraph (Fin n)) [DecidableRel H'.Adj]
    {x y : Fin n} (hxy : x ≠ y) :
    let R : Set (Fin n) := (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ
    let W : SimpleGraph R := H'.induce R
    Fintype.card R = n - 2 ∧
      (∑ c : W.ConnectedComponent, Nat.card ↥c) = n - 2 ∧
      (by classical exact W.edgeFinset.card) =
        ∑ c : W.ConnectedComponent, (by classical exact c.toSimpleGraph.edgeFinset.card) := by
  classical
  intro R W
  have hR_card : Fintype.card R = n - 2 := by
    have := Fintype.card_subtype_compl (fun z : Fin n ↦ z ∈ ({x, y} : Finset (Fin n)))
    change Fintype.card {z : Fin n // ¬ z ∈ ({x, y} : Finset (Fin n))} = n - 2
    rw [this, Fintype.card_coe, Finset.card_pair hxy, Fintype.card_fin]
  refine ⟨hR_card, ?_, ?_⟩
  · rw [← hR_card, Fintype.card_congr W.connectedComponentSigmaIso.toEquiv, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ ↦ Nat.card_eq_fintype_card (α := ↥c)
  · rw [card_edgeFinset_congr_ce _ (fintypeEdgeSet _),
      W.connectedComponentSigmaIso.card_edgeFinset_eq,
      card_edgeFinset_congr_ce _ (fintypeEdgeSet _), card_edgeFinset_sigmaGraph]

private lemma arith_deg_xy_sum {n k eH eXY eW dx dy : ℕ}
    (h1 : 11 * n - 14 ≤ 4 * eH) (h2 : eH + eXY = dx + dy + eW)
    (h3 : 4 * eW ≤ 3 * (n - 2) + 95 * k) (h4 : eXY ≤ 1) (h5 : 96 * k + 50 ≤ n) :
    2 * n - (2 + 24 * k) ≤ dx + dy := by omega
private lemma arith_single_deg13 {n k dx dy nx : ℕ}
    (h1 : 2 * n - (2 + 24 * k) ≤ dx + dy) (h2 : dy ≤ n - 1)
    (h3 : dx ≤ nx + 1) (h4 : 96 * k + 50 ≤ n) : 13 ≤ nx := by omega
private lemma arith_nxy_lb {n k dx dy nx ny nxy u r : ℕ}
    (h1 : 2 * n - (2 + 24 * k) ≤ dx + dy) (h2 : dx ≤ nx + 1) (h3 : dy ≤ ny + 1)
    (h4 : nxy + u = nx + ny) (h5 : u ≤ r) (h6 : r = n - 2) :
    n - (2 + 24 * k) ≤ nxy := by omega
private lemma arith_w_lb {n eH eXY eW dx dy : ℕ}
    (h1 : 11 * n - 14 ≤ 4 * eH) (h2 : eH + eXY = dx + dy + eW)
    (h3 : dx ≤ n - 1) (h4 : dy ≤ n - 1) (h5 : eXY ≤ 1) :
    3 * n - 6 ≤ 4 * eW := by omega
private lemma arith_hadj_xy {n eC eH eW dx dy : ℕ} (hn : 10 ≤ n)
    (hH4 : 4 * eC = 11 * n - 14) (hedge : eC ≤ eH) (hid : eH + 0 = dx + dy + eW)
    (hW_sharp : 4 * eW ≤ 3 * n - 2) (hdx : dx ≤ n - 2) (hdy : dy ≤ n - 2) : False := by omega
private lemma arith_deg11_edge_ub {e v s k : ℕ}
    (h1 : s = 2 * e) (h2 : s ≤ 11 * v) (h3 : v ≤ k) : 4 * e ≤ 3 * v + 19 * k := by omega
private lemma arith_tree_le4_ub {e v : ℕ}
    (h1 : e + 1 = v) (h2 : v ≤ 4) : 4 * e ≤ 3 * v := by omega
private lemma arith_decomp_tight {n eC eH eW dx dy b : ℕ} (hn : 10 ≤ n)
    (hH4 : 4 * eC = 11 * n - 14) (hedge : eC ≤ eH) (hid : eH + 1 = dx + dy + eW)
    (hW_sharp : 4 * eW ≤ 3 * n - 2) (hsum : 4 * eW ≤ 3 * (n - 2) + b * 4)
    (hb : b ≤ 1) (hdx : dx ≤ n - 1) (hdy : dy ≤ n - 1) :
    eH = eC ∧ dx = n - 1 ∧ dy = n - 1 ∧ 4 * eW = 3 * n - 2 ∧ b = 1 := by omega

private lemma card_large_components_le_three {n : ℕ} {H' : SimpleGraph (Fin n)} {R : Set (Fin n)}
    (hfree : ∀ X₁ X₂ X₃ X₄ : SimpleGraph (Fin 5),
      X₁.Connected → X₂.Connected → X₃.Connected → X₄.Connected →
      ((X₁ ⊕g X₂) ⊕g (X₃ ⊕g X₄)).Free H')
    {B₁ : Finset (H'.induce R).ConnectedComponent} (hB₁ : ∀ c ∈ B₁, 5 ≤ Nat.card ↥c) :
    B₁.card ≤ 3 := by
  let W : SimpleGraph R := H'.induce R
  by_contra! h4; obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h4
  let eqS : Fin 4 ≃ S := (S.equivFinOfCardEq hScard).symm
  have hfive : ∀ i : Fin 4, ∃ (A : Finset (Fin n)) (X : SimpleGraph (Fin 5)), A.card = 5 ∧
      (∀ a ∈ A, ∃ h : a ∈ R, W.connectedComponentMk ⟨a, h⟩ = (eqS i).1) ∧
      X.Connected ∧ Nonempty (X.Copy (H'.induce (A : Set (Fin n)))) := fun i ↦
    exists_connected_fin_copy_in_component (eqS i).1 (by decide) (hB₁ _ (hSsub (eqS i).2))
  choose A X _ hA_mem hXc hXcopy using hfive
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (A i) (A j) := fun i j hij ↦
    disj_comp_ce (fun h ↦ hij (eqS.injective (Subtype.ext h))) (hA_mem i) (hA_mem j)
  have h0123 : Disjoint (A 0 ∪ A 1) (A 2 ∪ A 3) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hdisj 0 2 (by decide), hdisj 0 3 (by decide)⟩,
      Finset.disjoint_union_right.mpr ⟨hdisj 1 2 (by decide), hdisj 1 3 (by decide)⟩⟩
  exact hfree (X 0) (X 1) (X 2) (X 3) (hXc 0) (hXc 1) (hXc 2) (hXc 3)
    ⟨copyInduceVal (sumCopyInduceUnion h0123
      (sumCopyInduceUnion (hdisj 0 1 (by decide)) (hXcopy 0).some (hXcopy 1).some)
      (sumCopyInduceUnion (hdisj 2 3 (by decide)) (hXcopy 2).some (hXcopy 3).some))⟩

private lemma card_small_cyclic_components_le_two {n : ℕ} {H' : SimpleGraph (Fin n)}
    {R : Set (Fin n)}
    (hfree : ∀ a b c : ℕ, 3 ≤ a → a ≤ 7 → 3 ≤ b → b ≤ 7 → 3 ≤ c → c ≤ 7 →
      (cycleGraph a ⊕g (cycleGraph b ⊕g cycleGraph c)).Free H')
    {B₂ : Finset (H'.induce R).ConnectedComponent}
    (hB₂ : ∀ c ∈ B₂, Nat.card ↥c ≤ 4 ∧ ¬ c.toSimpleGraph.IsAcyclic) :
    B₂.card ≤ 2 := by
  classical
  let W : SimpleGraph R := H'.induce R
  by_contra! h3; obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h3
  let eqS : Fin 3 ≃ S := (S.equivFinOfCardEq hScard).symm
  have hcyc : ∀ t : Fin 3, ∃ m : ℕ, 3 ≤ m ∧ m ≤ 4 ∧ ∃ A : Finset (Fin n),
      (∀ a ∈ A, ∃ h : a ∈ R, W.connectedComponentMk ⟨a, h⟩ = (eqS t).1) ∧
      Nonempty ((cycleGraph m).Copy (H'.induce (A : Set (Fin n)))) := fun t ↦ by
    have hm := hB₂ _ (hSsub (eqS t).2)
    obtain ⟨m, h3m, hmc, ⟨r⟩⟩ := exists_cycleGraph_copy_of_not_isAcyclic hm.2
    rw [← Nat.card_eq_fintype_card] at hmc
    let A := Finset.univ.image fun k : Fin m ↦ (r k).1.1
    refine ⟨m, h3m, hmc.trans hm.1, A, fun a ha ↦ ?_, ⟨⟨⟨fun k ↦
      ⟨(r k).1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩,
      fun h ↦ r.toHom.map_adj h⟩, fun i j h ↦ by
        have hv := congrArg Subtype.val h
        exact r.injective (Subtype.ext (Subtype.ext hv))⟩⟩⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(r k).1.2, (ConnectedComponent.mem_supp_iff _ _).mp (r k).2⟩
  choose ms hms3 hms4 A hA_mem rcopy using hcyc
  have hdisj : ∀ t s : Fin 3, t ≠ s → Disjoint (A t) (A s) := fun t s hts ↦
    disj_comp_ce (fun h ↦ hts (eqS.injective (Subtype.ext h))) (hA_mem t) (hA_mem s)
  exact hfree (ms 0) (ms 1) (ms 2) (hms3 0) (le_trans (hms4 0) (by norm_num)) (hms3 1)
    (le_trans (hms4 1) (by norm_num)) (hms3 2) (le_trans (hms4 2) (by norm_num))
    ⟨copyInduceVal (sumCopyInduceUnion (Finset.disjoint_union_right.mpr
      ⟨hdisj 0 1 (by decide), hdisj 0 2 (by decide)⟩) (rcopy 0).some
      (sumCopyInduceUnion (hdisj 1 2 (by decide)) (rcopy 1).some (rcopy 2).some))⟩

private lemma four_mul_edges_compl_le_of_deg11 {n : ℕ} {H' : SimpleGraph (Fin n)}
    [DecidableRel H'.Adj] {x y : Fin n} (hxy : x ≠ y)
    (hfree : FamilyFree counterexampleFamily H')
    (hdeg11 : ∀ z, z ≠ x → z ≠ y → (H'.neighborFinset z \ {x, y}).card ≤ 11) :
    4 * (by classical exact
      (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).edgeFinset.card) ≤
      3 * (n - 2) + 95 * (4 * 12 ^ 8) := by
  classical
  have hfp := (familyFree_counterexampleFamily_iff H').mp hfree
  let R : Set (Fin n) := (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ
  let W : SimpleGraph R := H'.induce R
  obtain ⟨_, hcomp_sum, hW_edges_sum⟩ := pair_compl_facts H' hxy
  have hcomp_sum' : (∑ c : W.ConnectedComponent, Nat.card ↥c) = n - 2 :=
    (sum_fintype_congr_ce _ _ _ _ fun _ ↦ rfl).trans hcomp_sum
  have hW_edges_sum' : W.edgeFinset.card =
      ∑ c : W.ConnectedComponent, c.toSimpleGraph.edgeFinset.card :=
    (card_edgeFinset_congr_ce _ _).trans
      (hW_edges_sum.trans (sum_fintype_congr_ce _ _ _ _ fun _ ↦ card_edgeFinset_congr_ce _ _))
  let K₁ : ℕ := 4 * 12 ^ 8
  have hW_deg11 : ∀ u : R, W.degree u ≤ 11 := induce_compl_pair_degree_le hdeg11
  have hc_deg11 : ∀ (c : W.ConnectedComponent) (u : ↥c), c.toSimpleGraph.degree u ≤ 11 :=
    fun c u ↦ degree_congr_ce _ _ ▸ component_degree_le_ce hW_deg11 c u
  have hcomp_le_K1 : ∀ c : W.ConnectedComponent, Nat.card ↥c ≤ K₁ := fun c ↦ by
    rw [Nat.card_eq_fintype_card]
    exact component_card_le_of_free_four_five c.connected_toSimpleGraph (hc_deg11 c)
      fun X₁ X₂ X₃ X₄ h1 h2 h3 h4 ⟨f⟩ ↦ hfp.2.2.2.2.2.1 X₁ X₂ X₃ X₄ h1 h2 h3 h4
        ⟨copyInduceVal (copyInduceVal f)⟩
  let B₁ := Finset.univ.filter fun c : W.ConnectedComponent ↦ 5 ≤ Nat.card ↥c
  let B₂ := Finset.univ.filter fun c : W.ConnectedComponent ↦
    Nat.card ↥c ≤ 4 ∧ ¬ c.toSimpleGraph.IsAcyclic
  have hB₁_le : B₁.card ≤ 3 :=
    card_large_components_le_three hfp.2.2.2.2.2.1 fun c hc ↦ (Finset.mem_filter.mp hc).2
  have hB₂_le : B₂.card ≤ 2 :=
    card_small_cyclic_components_le_two hfp.2.2.2.2.2.2 fun c hc ↦ (Finset.mem_filter.mp hc).2
  let B := B₁ ∪ B₂
  have hB_card : B.card ≤ 5 := (Finset.card_union_le B₁ B₂).trans (Nat.add_le_add hB₁_le hB₂_le)
  have hcomp_ub : ∀ c : W.ConnectedComponent,
      4 * c.toSimpleGraph.edgeFinset.card ≤ 3 * Nat.card ↥c + if c ∈ B then 19 * K₁ else 0 := by
    intro c; by_cases hcB : c ∈ B
    · simp only [hcB, ↓reduceIte]
      have hhand := c.toSimpleGraph.sum_degrees_eq_twice_card_edges
      have hsum_deg : ∑ u : ↥c, c.toSimpleGraph.degree u ≤ 11 * Fintype.card ↥c :=
        (Finset.sum_le_sum fun u _ ↦ hc_deg11 c u).trans (by simp [mul_comm])
      have hK := hcomp_le_K1 c; rw [← Nat.card_eq_fintype_card] at hsum_deg
      exact arith_deg11_edge_ub hhand hsum_deg hK
    · simp only [hcB, ↓reduceIte, add_zero]
      have hle4 : Nat.card ↥c ≤ 4 := by
        by_contra! h5
        exact hcB (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩))
      have hacyc : c.toSimpleGraph.IsAcyclic := fun v p hp ↦
        hcB (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle4, fun h ↦ h p hp⟩))
      have ht := (isTree_iff_connected_and_card.mp ⟨c.connected_toSimpleGraph, hacyc⟩).2
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card] at ht
      exact arith_tree_le4_ub ht hle4
  rw [card_edgeFinset_congr_ce _ (fintypeEdgeSet _)]
  calc 4 * W.edgeFinset.card
      = ∑ c : W.ConnectedComponent, 4 * c.toSimpleGraph.edgeFinset.card := by
          rw [hW_edges_sum', Finset.mul_sum]
    _ ≤ ∑ c : W.ConnectedComponent, (3 * Nat.card ↥c + if c ∈ B then 19 * K₁ else 0) :=
          Finset.sum_le_sum fun c _ ↦ hcomp_ub c
    _ = 3 * (∑ c : W.ConnectedComponent, Nat.card ↥c) + B.card * (19 * K₁) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * (n - 2) + 95 * K₁ := by
          rw [hcomp_sum']
          exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hB_card).trans_eq (by ring)) _

private lemma exists_large_pair_of_familyFree {n : ℕ} (hn : 10 ^ 14 ≤ n)
    {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj]
    (hfree : FamilyFree counterexampleFamily H')
    (hedge : 11 * n - 14 ≤ 4 * H'.edgeFinset.card) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ z, z ≠ x → z ≠ y → (H'.neighborFinset z \ {x, y}).card ≤ 3) ∧
      n - (2 + 24 * (4 * 12 ^ 8)) ≤
        ((H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}).card ∧
      3 * n - 6 ≤ 4 * (by classical exact
        (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).edgeFinset.card) := by
  classical
  have hfp := (familyFree_counterexampleFamily_iff H').mp hfree
  obtain ⟨x, y, hxy, hdeg11⟩ := exists_deg_le_eleven_pair (le_trans (by norm_num) hn) hfp.1
  let K₁ : ℕ := 4 * 12 ^ 8
  have hW_ub : 4 * (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).edgeFinset.card ≤
      3 * (n - 2) + 95 * K₁ := by
    have h0 := four_mul_edges_compl_le_of_deg11 hxy hfree hdeg11
    rw [card_edgeFinset_congr_ce _ (fintypeEdgeSet _)] at h0 ⊢; exact h0
  have hid := card_edgeFinset_add_induce_eq_sum_degree_add_induce_compl H' ({x, y} : Finset (Fin n))
  rw [Finset.sum_pair hxy] at hid
  have hxy_ind_le : (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))).edgeFinset.card ≤ 1 := by
    calc (H'.induce _).edgeFinset.card
        ≤ (Fintype.card (({x, y} : Finset (Fin n)) : Set (Fin n))).choose 2 :=
          card_edgeFinset_le_card_choose_two
      _ = 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
          Finset.card_pair hxy]
        exact Nat.choose_self 2
  have hsdiff : ∀ a b : Fin n, a ≠ b → H'.degree a ≤ (H'.neighborFinset a \ {a, b}).card + 1 :=
    fun a b hab ↦ by
      have hsub : H'.neighborFinset a ⊆ (H'.neighborFinset a \ {a, b}) ∪ {b} := fun w hw ↦ by
        have hwa := (H'.ne_of_adj ((H'.mem_neighborFinset _ _).mp hw)).symm
        by_cases hwb : w = b <;> simp [hw, hwa, hwb]
      rw [← H'.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
  have hx_sdiff := hsdiff x y hxy
  have hy_sdiff : H'.degree y ≤ (H'.neighborFinset y \ {x, y}).card + 1 := by
    simpa [Finset.pair_comm] using hsdiff y x hxy.symm
  have hdx_ub : H'.degree x ≤ n - 1 :=
    Nat.le_sub_one_of_lt (by simpa using H'.degree_lt_card_verts x)
  have hdy_ub : H'.degree y ≤ n - 1 :=
    Nat.le_sub_one_of_lt (by simpa using H'.degree_lt_card_verts y)
  have hK1_lt : 96 * K₁ + 50 ≤ n :=
    le_trans (by norm_num [K₁] : 96 * K₁ + 50 ≤ 10 ^ 14) hn
  have hdeg_xy_sum : 2 * n - (2 + 24 * K₁) ≤ H'.degree x + H'.degree y :=
    arith_deg_xy_sum hedge hid hW_ub hxy_ind_le hK1_lt
  have hx13 : 13 ≤ (H'.neighborFinset x \ {x, y}).card :=
    arith_single_deg13 hdeg_xy_sum hdy_ub hx_sdiff hK1_lt
  have hy13 : 13 ≤ (H'.neighborFinset y \ {x, y}).card :=
    arith_single_deg13 (add_comm (H'.degree x) (H'.degree y) ▸ hdeg_xy_sum) hdx_ub hy_sdiff hK1_lt
  have hdeg3 := forall_deg_le_three_of_large_pair hfp.1 hxy hx13 hy13
  let R_fin : Finset (Fin n) := Finset.univ \ {x, y}
  let Nxy : Finset (Fin n) := (H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}
  have hRfin_card : R_fin.card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hxy]
  have hNxy_card : n - (2 + 24 * (4 * 12 ^ 8)) ≤ Nxy.card := by
    have hsub : (H'.neighborFinset x \ {x, y}) ∪ (H'.neighborFinset y \ {x, y}) ⊆ R_fin :=
      fun w hw ↦ by
      rcases Finset.mem_union.mp hw with h | h <;>
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp h).2⟩
    have hinter_eq : (H'.neighborFinset x \ {x, y}) ∩ (H'.neighborFinset y \ {x, y}) = Nxy := by
      ext w; simp only [Nxy, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, ⟨h2, h3⟩⟩⟩
    have hc := Finset.card_inter_add_card_union
      (H'.neighborFinset x \ {x, y}) (H'.neighborFinset y \ {x, y})
    have hu := Finset.card_le_card hsub; rw [hinter_eq] at hc
    exact arith_nxy_lb hdeg_xy_sum hx_sdiff hy_sdiff hc hu hRfin_card
  have hW_lb : 3 * n - 6 ≤ 4 * (by classical exact
      (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).edgeFinset.card) := by
    rw [card_edgeFinset_congr_ce _ (fintypeEdgeSet _)]
    have h1 := arith_w_lb hedge hid hdx_ub hdy_ub hxy_ind_le
    rwa [card_edgeFinset_congr_ce _ (fintypeEdgeSet _)] at h1
  exact ⟨x, y, hxy, hdeg3, hNxy_card, hW_lb⟩

private lemma exists_two_c3_avoiding {n : ℕ} (hn : 10 ^ 14 ≤ n)
    {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj] {x y : Fin n} (hxy : x ≠ y)
    (hdeg3 : ∀ z, z ≠ x → z ≠ y → (H'.neighborFinset z \ {x, y}).card ≤ 3)
    (hNxy_card : n - (2 + 24 * (4 * 12 ^ 8)) ≤
      ((H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}).card)
    (hW_lb : 3 * n - 6 ≤ 4 * (by classical exact
      (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).edgeFinset.card))
    (A_R : Finset ↥(({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ) (hAR : A_R.card ≤ 7) :
    ∃ a b c d : Fin n,
      a ≠ x ∧ a ≠ y ∧ a ∉ A_R.image Subtype.val ∧ b ≠ x ∧ b ≠ y ∧ b ∉ A_R.image Subtype.val ∧
      c ≠ x ∧ c ≠ y ∧ c ∉ A_R.image Subtype.val ∧ d ≠ x ∧ d ≠ y ∧ d ∉ A_R.image Subtype.val ∧
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      H'.Adj x a ∧ H'.Adj x b ∧ H'.Adj a b ∧ H'.Adj y c ∧ H'.Adj y d ∧ H'.Adj c d := by
  classical
  let R : Set (Fin n) := (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ
  let W : SimpleGraph R := H'.induce R
  let R_fin : Finset (Fin n) := Finset.univ \ {x, y}
  let Nxy : Finset (Fin n) := (H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}
  let K_M : ℕ := 2 + 24 * (4 * 12 ^ 8)
  have hW_deg3 : ∀ u : R, W.degree u ≤ 3 := induce_compl_pair_degree_le hdeg3
  have hNxy_sub : Nxy ⊆ R_fin := fun w hw ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩
  have hRfin_card : R_fin.card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hxy]
  let R_miss := Finset.univ.filter fun u : R ↦ u.1 ∉ Nxy
  have hRmiss_le : R_miss.card ≤ K_M := by
    let emb : R ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub_miss : R_miss.map emb ⊆ R_fin \ Nxy := fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
      have huR : u.1 ∉ ({x, y} : Finset (Fin n)) := by simpa [R] using u.2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huR⟩,
        (Finset.mem_filter.mp hu).2⟩
    have hc := (Finset.card_map emb).symm.trans_le (Finset.card_le_card hsub_miss)
    have hsd := Finset.card_sdiff_add_card_eq_card hNxy_sub
    have hNxy' : n - K_M ≤ Nxy.card := hNxy_card
    have hKM_n : K_M + 2 ≤ n := by
      have hnum : 2 + 24 * (4 * 12 ^ 8) + 2 ≤ 10 ^ 14 := by norm_num
      exact hnum.trans hn
    clear * - hc hsd hRfin_card hNxy' hKM_n; omega
  let E_good := W.edgeFinset.filter fun e ↦ ∀ u ∈ e, u.1 ∈ Nxy ∧ u ∉ A_R
  have hEsd_le : (W.edgeFinset \ E_good).card ≤ 3 * (K_M + 7) := by
    have hE_sdiff : W.edgeFinset \ E_good ⊆ (R_miss ∪ A_R).biUnion (fun u ↦ W.incidenceFinset u) :=
      fun e he ↦ by
        obtain ⟨heW, hnot⟩ := Finset.mem_sdiff.mp he
        have hnot' : ¬ ∀ u ∈ e, u.1 ∈ Nxy ∧ u ∉ A_R := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨heW, h⟩)
        push Not at hnot'
        obtain ⟨u, hue, hu⟩ := hnot'
        refine Finset.mem_biUnion.mpr ⟨u, ?_, W.mem_incidenceFinset.mpr ⟨W.mem_edgeFinset.mp heW,
          hue⟩⟩
        by_cases huN : u.1 ∈ Nxy
        · exact Finset.mem_union_right _ (hu huN)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huN⟩)
    calc (W.edgeFinset \ E_good).card
        ≤ ((R_miss ∪ A_R).biUnion fun u ↦ W.incidenceFinset u).card :=
          Finset.card_le_card hE_sdiff
      _ ≤ ∑ u ∈ R_miss ∪ A_R, (W.incidenceFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ R_miss ∪ A_R, 3 := Finset.sum_le_sum fun u _ ↦ by
          rw [W.card_incidenceFinset_eq_degree]; exact hW_deg3 u
      _ = (R_miss ∪ A_R).card * 3 := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (R_miss.card + A_R.card) * 3 := Nat.mul_le_mul_right 3 (Finset.card_union_le _ _)
      _ ≤ 3 * (K_M + 7) := by clear * - hRmiss_le hAR; omega
  have hE_card : 6 ≤ E_good.card := by
    have hsp := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun e ↦ ∀ u ∈ e, u.1 ∈ Nxy ∧ u ∉ A_R) W.edgeFinset)
    change (W.edgeFinset \ E_good).card + E_good.card = W.edgeFinset.card at hsp
    have hW_lb' : 3 * n - 6 ≤ 4 * W.edgeFinset.card := by
      rwa [card_edgeFinset_congr_ce _ (fintypeEdgeSet _)] at hW_lb
    have hKM_small : 12 * (K_M + 7) + 30 ≤ 3 * n := by
      have hnum : 12 * ((2 + 24 * (4 * 12 ^ 8)) + 7) + 30 ≤ 3 * 10 ^ 14 := by norm_num
      exact hnum.trans (Nat.mul_le_mul_left 3 hn)
    clear * - hsp hW_lb' hEsd_le hKM_small; omega
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsab, hscd⟩ :=
    exists_two_disjoint_edges_of_degree_le_three hW_deg3 (fun _ h ↦ (Finset.mem_filter.mp h).1)
      hE_card
  have hab_g := Finset.mem_filter.mp hsab; have hcd_g := Finset.mem_filter.mp hscd
  have ha := hab_g.2 a (Sym2.mem_mk_left _ _); have hb := hab_g.2 b (Sym2.mem_mk_right _ _)
  have hc := hcd_g.2 c (Sym2.mem_mk_left _ _); have hd := hcd_g.2 d (Sym2.mem_mk_right _ _)
  have hm : ∀ {u : R}, u.1 ∈ Nxy → u.1 ≠ x ∧ u.1 ≠ y ∧ H'.Adj x u.1 ∧ H'.Adj y u.1 := fun hu ↦ by
    simp only [Nxy, Finset.mem_sdiff, Finset.mem_inter, H'.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact ⟨hu.2.1, hu.2.2, hu.1.1, hu.1.2⟩
  have haN := hm ha.1; have hbN := hm hb.1; have hcN := hm hc.1; have hdN := hm hd.1
  have hnotI : ∀ {u : R}, u ∉ A_R → u.1 ∉ A_R.image Subtype.val := fun hu h ↦ by
    obtain ⟨w, hw, hwq⟩ := Finset.mem_image.mp h; exact hu (Subtype.ext hwq ▸ hw)
  exact ⟨a.1, b.1, c.1, d.1, haN.1, haN.2.1, hnotI ha.2, hbN.1, hbN.2.1, hnotI hb.2,
    hcN.1, hcN.2.1, hnotI hc.2, hdN.1, hdN.2.1, hnotI hd.2,
    ⟨Subtype.coe_ne_coe.mpr hab, Subtype.coe_ne_coe.mpr hac, Subtype.coe_ne_coe.mpr had,
     Subtype.coe_ne_coe.mpr hbc, Subtype.coe_ne_coe.mpr hbd, Subtype.coe_ne_coe.mpr hcd⟩,
    haN.2.2.1, hbN.2.2.1, W.mem_edgeFinset.mp hab_g.1,
    hcN.2.2.2, hdN.2.2.2, W.mem_edgeFinset.mp hcd_g.1⟩

private lemma star4_isContained_of_three_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (hu : 3 ≤ G.degree u) :
    starGraph (0 : Fin 4) ⊑ G := by
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (G.neighborFinset u).card by rw [G.card_neighborFinset_eq_degree]; exact hu)
  let eqS : Fin 3 ≃ S := (S.equivFinOfCardEq hScard).symm
  let f : Fin 4 → V := fun i ↦ if h : i = 0 then u else (eqS ⟨i.val - 1, by omega⟩).1
  have hf_ne : ∀ i : Fin 4, i ≠ 0 → f i ≠ u := fun i hi ↦ by
    simp only [f, hi, ↓reduceDIte]
    exact G.ne_of_adj ((G.mem_neighborFinset _ _).mp
      (hSsub (eqS ⟨i.val - 1, by omega⟩).2)).symm
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun a b heq ↦ ?_⟩⟩
  · rw [starGraph_adj] at hab; rcases hab with ⟨hne0, rfl | rfl⟩
    · simp only [f, ↓reduceDIte, hne0.symm]
      exact (G.mem_neighborFinset _ _).mp (hSsub (eqS ⟨b.val - 1, by omega⟩).2)
    · simp only [f, ↓reduceDIte, hne0]
      exact ((G.mem_neighborFinset _ _).mp (hSsub (eqS ⟨a.val - 1, by omega⟩).2)).symm
  · change f a = f b at heq
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · exact ha0.trans hb0.symm
    · have hfa : f a = u := by simp only [f, ha0, ↓reduceDIte]
      exact absurd (hfa.symm.trans heq).symm (hf_ne b hb0)
    · have hfb : f b = u := by simp only [f, hb0, ↓reduceDIte]
      exact absurd (heq.trans hfb) (hf_ne a ha0)
    · simp only [f, ha0, hb0, ↓reduceDIte] at heq
      have hval := congrArg Fin.val (eqS.injective (Subtype.ext heq))
      have ha' : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
      have hb' : b.val ≠ 0 := fun h ↦ hb0 (Fin.ext h)
      exact Fin.ext (by dsimp at hval; omega)

private lemma nxy_sdiff_ge_six {n : ℕ} (hn : 10 ^ 14 ≤ n)
    {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj] {x y : Fin n}
    (hNxy_card : n - (2 + 24 * (4 * 12 ^ 8)) ≤
      ((H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}).card)
    (A : Finset (Fin n)) (hA : A.card ≤ 10) :
    6 ≤ ((H'.neighborFinset x ∩ H'.neighborFinset y) \ insert x (insert y A)).card := by
  let Nxy : Finset (Fin n) := (H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}
  have heq : (H'.neighborFinset x ∩ H'.neighborFinset y) \ insert x (insert y A) = Nxy \ A := by
    ext w; simp only [Nxy, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.1, h2.2.1⟩, h2.2.2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  rw [heq]; have h2 := Finset.card_sdiff_add_card_inter Nxy A
  have h3 : (Nxy ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
  have hNxy' : n - (2 + 24 * (4 * 12 ^ 8)) ≤ Nxy.card := hNxy_card
  have hnum : 2 + 24 * (4 * 12 ^ 8) + 100 ≤ n :=
    le_trans (by norm_num : 2 + 24 * (4 * 12 ^ 8) + 100 ≤ 10 ^ 14) hn
  omega

private lemma component_card_le_eight_of_nxy {n : ℕ} (hn : 10 ^ 14 ≤ n)
    {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj] {x y : Fin n} (hxy : x ≠ y)
    (hfree : ∀ X : SimpleGraph (Fin 9), X.Connected →
      (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g X).Free H')
    (hNxy_card : n - (2 + 24 * (4 * 12 ^ 8)) ≤
      ((H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}).card)
    (c : (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).ConnectedComponent) :
    Nat.card ↥c ≤ 8 := by
  by_contra! h9
  have hR_mem : ∀ z : Fin n, z ∈ (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ ↔ z ≠ x ∧ z ≠ y :=
    fun z ↦ by simp [not_or]
  obtain ⟨A, X, hAc, hAmem, hXc, ⟨r⟩⟩ := exists_connected_fin_copy_in_component c (by decide) h9
  exact hfree X hXc (k26_sum_isContained_of_disjoint hxy
    (fun hx ↦ ((hR_mem x).mp (hAmem x hx).1).1 rfl)
    (fun hy ↦ ((hR_mem y).mp (hAmem y hy).1).2 rfl)
    (nxy_sdiff_ge_six hn hNxy_card A (hAc.le.trans (by decide))) r)

private lemma component_iso_pathGraph8_of_card_eight {n : ℕ} (hn : 10 ^ 14 ≤ n)
    {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj] {x y : Fin n} (hxy : x ≠ y)
    (hfree : ∀ X : SimpleGraph (Fin 8), X.Connected → ¬ Nonempty (X ≃g pathGraph 8) →
      (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g X).Free H')
    (hNxy_card : n - (2 + 24 * (4 * 12 ^ 8)) ≤
      ((H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}).card)
    (c : (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).ConnectedComponent)
    (hc8 : Nat.card ↥c = 8) : Nonempty (c.toSimpleGraph ≃g pathGraph 8) := by
  classical
  by_contra hne; have := Fintype.ofFinite ↥c
  have hR_mem : ∀ z : Fin n, z ∈ (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ ↔ z ≠ x ∧ z ≠ y :=
    fun z ↦ by simp [not_or]
  let eqC : Fin 8 ≃ ↥c :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hc8)).symm
  let X : SimpleGraph (Fin 8) := c.toSimpleGraph.comap eqC
  let A := Finset.univ.image fun z : ↥c ↦ z.1.1
  have hAc : A.card ≤ 8 := (Finset.card_image_le).trans
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc8])
  let r : X.Copy (H'.induce (A : Set (Fin n))) :=
    ⟨⟨fun k ↦ ⟨(eqC k).1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
      fun h ↦ h⟩, fun i j h ↦ by
        have hv := congrArg Subtype.val h
        exact eqC.injective (Subtype.ext (Subtype.ext hv))⟩
  exact hfree X (((Iso.comap eqC _).connected_iff).mpr c.connected_toSimpleGraph)
    (fun ⟨e⟩ ↦ hne ⟨(Iso.comap eqC _).symm.trans e⟩) (k26_sum_isContained_of_disjoint hxy
      (fun hx ↦ by
        obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hx; exact ((hR_mem z.1.1).mp z.1.2).1 hz)
      (fun hy ↦ by
        obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hy; exact ((hR_mem z.1.1).mp z.1.2).2 hz)
      (nxy_sdiff_ge_six hn hNxy_card A (hAc.trans (by decide))) r)

private lemma component_isAcyclic_of_pair {n : ℕ} (hn : 10 ^ 14 ≤ n)
    {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj]
    (hfree : FamilyFree counterexampleFamily H') {x y : Fin n} (hxy : x ≠ y)
    (hdeg3 : ∀ z, z ≠ x → z ≠ y → (H'.neighborFinset z \ {x, y}).card ≤ 3)
    (hNxy_card : n - (2 + 24 * (4 * 12 ^ 8)) ≤
      ((H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}).card)
    (hW_lb : 3 * n - 6 ≤ 4 * (by classical exact
      (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).edgeFinset.card))
    (c : (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).ConnectedComponent) :
    c.toSimpleGraph.IsAcyclic := by
  classical
  have hfp := (familyFree_counterexampleFamily_iff H').mp hfree
  have hR_mem : ∀ z : Fin n, z ∈ (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ ↔ z ≠ x ∧ z ≠ y :=
    fun z ↦ by simp [not_or]
  rcases eq_or_lt_of_le (component_card_le_eight_of_nxy hn hxy hfp.2.2.2.1 hNxy_card c)
    with h8 | h7
  · obtain ⟨e⟩ := component_iso_pathGraph8_of_card_eight hn hxy hfp.2.2.2.2.1 hNxy_card c h8
    exact (isTree_pathGraph_add_one 7).isAcyclic.comap e.toHom e.injective
  · by_contra hnot; have := Fintype.ofFinite ↥c
    obtain ⟨m, h3m, hmc, ⟨r⟩⟩ := exists_cycleGraph_copy_of_not_isAcyclic hnot
    have hmc' : m ≤ Nat.card ↥c := by
      rw [Nat.card_eq_fintype_card]
      exact hmc.trans (Fintype.card_congr (Equiv.refl _)).le
    have hm7 : m ≤ 7 := hmc'.trans (Nat.le_of_lt_succ h7)
    let A_R := Finset.univ.image fun i : Fin m ↦ (r i).1
    let A := A_R.image Subtype.val
    have hAR_le : A_R.card ≤ 7 := (Finset.card_image_le).trans
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hm7)
    obtain ⟨a, b, c', d, hax, hay, haA, hbx, hby, hbA, hcx, hcy, hcA, hdx, hdy, hdA, hdist,
      hxa, hxb, hab, hyc, hyd, hcd⟩ :=
      exists_two_c3_avoiding hn hxy hdeg3 hNxy_card hW_lb A_R hAR_le
    let r' : (cycleGraph m).Copy (H'.induce (A : Set (Fin n))) :=
      ⟨⟨fun i ↦ ⟨(r i).1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩, fun h ↦ r.toHom.map_adj h⟩,
        fun i j h ↦ by
          have hv := congrArg Subtype.val h
          exact r.injective (Subtype.ext (Subtype.ext hv))⟩
    exact hfp.2.2.2.2.2.2 m 3 3 h3m hm7 (by decide) (by decide) (by decide) (by decide)
      (c3_c3_cyc_isContained_of_disjoint hxy
        (fun hx ↦ by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx; exact ((hR_mem u.1).mp u.2).1 hu)
        (fun hy ↦ by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hy; exact ((hR_mem u.1).mp u.2).2 hu)
        hax hay haA hbx hby hbA hcx hcy hcA hdx hdy hdA hdist hxa hxb hab hyc hyd hcd r')

private lemma component_large_unique_of_nxy {n : ℕ} (hn : 10 ^ 14 ≤ n)
    {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj] {x y : Fin n} (hxy : x ≠ y)
    (hfree : ∀ X Y : SimpleGraph (Fin 5), X.Connected → Y.Connected →
      (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g (X ⊕g Y)).Free H')
    (hNxy_card : n - (2 + 24 * (4 * 12 ^ 8)) ≤
      ((H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}).card)
    {c₁ c₂ : (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).ConnectedComponent}
    (h1 : 5 ≤ Nat.card ↥c₁) (h2 : 5 ≤ Nat.card ↥c₂) : c₁ = c₂ := by
  by_contra hne
  have hR_mem : ∀ z : Fin n, z ∈ (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ ↔ z ≠ x ∧ z ≠ y :=
    fun z ↦ by simp [not_or]
  obtain ⟨A₁, X₁, hA1c, hA1m, hX1c, ⟨r₁⟩⟩ :=
    exists_connected_fin_copy_in_component c₁ (by decide) h1
  obtain ⟨A₂, X₂, hA2c, hA2m, hX2c, ⟨r₂⟩⟩ :=
    exists_connected_fin_copy_in_component c₂ (by decide) h2
  have hxA : x ∉ A₁ ∪ A₂ := fun hx ↦ by
    rcases Finset.mem_union.mp hx with h | h
    exacts [((hR_mem x).mp (hA1m x h).1).1 rfl, ((hR_mem x).mp (hA2m x h).1).1 rfl]
  have hyA : y ∉ A₁ ∪ A₂ := fun hy ↦ by
    rcases Finset.mem_union.mp hy with h | h
    exacts [((hR_mem y).mp (hA1m y h).1).2 rfl, ((hR_mem y).mp (hA2m y h).1).2 rfl]
  have hu10 : (A₁ ∪ A₂).card ≤ 10 :=
    (Finset.card_union_le _ _).trans (by rw [hA1c, hA2c])
  exact hfree X₁ X₂ hX1c hX2c (k26_sum_isContained_of_disjoint hxy hxA hyA
    (nxy_sdiff_ge_six hn hNxy_card (A₁ ∪ A₂) hu10)
    (sumCopyInduceUnion (disj_comp_ce hne hA1m hA2m) r₁ r₂))

private lemma component_iso_pathGraph4_of_card_four {n : ℕ} (hn : 10 ^ 14 ≤ n)
    {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj] {x y : Fin n} (hxy : x ≠ y)
    (hfree : ∀ X : SimpleGraph (Fin 5), X.Connected →
      (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g (starGraph (0 : Fin 4) ⊕g X)).Free H')
    (hNxy_card : n - (2 + 24 * (4 * 12 ^ 8)) ≤
      ((H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}).card)
    {c c₀ : (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).ConnectedComponent}
    (hne : c ≠ c₀) (hc4_nat : Nat.card ↥c = 4) (hc₀_5 : 5 ≤ Nat.card ↥c₀)
    (hacyc : c.toSimpleGraph.IsAcyclic) :
    Nonempty (c.toSimpleGraph ≃g pathGraph 4) := by
  classical
  have hR_mem : ∀ z : Fin n, z ∈ (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ ↔ z ≠ x ∧ z ≠ y :=
    fun z ↦ by simp [not_or]
  have hc4 : Fintype.card ↥c = 4 := by rw [← Nat.card_eq_fintype_card]; exact hc4_nat
  have hdeg2 : ∀ u : ↥c, c.toSimpleGraph.degree u ≤ 2 := fun u ↦ by
    by_contra! h3
    obtain ⟨r⟩ := star4_isContained_of_three_le_degree (Nat.succ_le_of_lt h3)
    let A_c := Finset.univ.image fun i : Fin 4 ↦ (r i).1.1
    have hAc_mem : ∀ a ∈ A_c, ∃ h : a ∈ (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ,
        (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).connectedComponentMk ⟨a, h⟩ = c :=
      fun a ha ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨(r i).1.2, (ConnectedComponent.mem_supp_iff _ _).mp (r i).2⟩
    let r_c : (starGraph (0 : Fin 4)).Copy (H'.induce (A_c : Set (Fin n))) :=
      ⟨⟨fun i ↦ ⟨(r i).1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
        fun h ↦ r.toHom.map_adj h⟩, fun i j h ↦ by
          have hv := congrArg Subtype.val h
          exact r.injective (Subtype.ext (Subtype.ext hv))⟩
    obtain ⟨A₀, X₅, hA0c, hA0m, hX5c, ⟨r₀⟩⟩ :=
      exists_connected_fin_copy_in_component c₀ (by decide) hc₀_5
    have hxA : x ∉ A_c ∪ A₀ := fun hx ↦ by
      rcases Finset.mem_union.mp hx with h | h
      exacts [((hR_mem x).mp (hAc_mem x h).1).1 rfl, ((hR_mem x).mp (hA0m x h).1).1 rfl]
    have hyA : y ∉ A_c ∪ A₀ := fun hy ↦ by
      rcases Finset.mem_union.mp hy with h | h
      exacts [((hR_mem y).mp (hAc_mem y h).1).2 rfl, ((hR_mem y).mp (hA0m y h).1).2 rfl]
    have hAc_le4 : A_c.card ≤ 4 := (Finset.card_image_le).trans (by simp)
    have hAc_le10 : (A_c ∪ A₀).card ≤ 10 :=
      (Finset.card_union_le _ _).trans (by clear * - hAc_le4 hA0c; omega)
    exact hfree X₅ hX5c (k26_sum_isContained_of_disjoint hxy hxA hyA
      (nxy_sdiff_ge_six hn hNxy_card (A_c ∪ A₀) hAc_le10)
      (sumCopyInduceUnion (disj_comp_ce hne hAc_mem hA0m) r_c r₀))
  obtain ⟨e⟩ := SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two
    ⟨c.connected_toSimpleGraph, hacyc⟩ hdeg2
  exact ⟨e.trans { toEquiv := finCongr hc4, map_rel_iff' := by simp [pathGraph_adj] }⟩

private lemma arith_tree_le8_ub {e v : ℕ}
    (h1 : e + 1 = v) (h2 : v ≤ 8) : 4 * e ≤ 3 * v + 4 := by omega
private lemma arith_tree_eq8 {e v : ℕ}
    (h1 : e + 1 = v) (h2 : 4 * e = 3 * v + 4) : v = 8 := by omega
private lemma arith_tree_eq4 {e v : ℕ}
    (h1 : e + 1 = v) (h2 : 4 * e = 3 * v) : v = 4 := by omega
private lemma arith_w_sharp {n w b : ℕ}
    (hn : 10 ≤ n) (hsum : 4 * w ≤ 3 * (n - 2) + b * 4) (hb : b ≤ 1) :
    4 * w ≤ 3 * n - 2 := by omega
private lemma arith_h_edges4 {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    4 * (2 * (n - 2) + 1 + 7 + (n - 10) / 4 * 3) = 11 * n - 14 := by omega
private lemma arith_three_sub_two {n : ℕ} (hn : 10 ≤ n) :
    3 * n - 2 = 3 * (n - 2) + 1 * 4 := by omega
private lemma arith_crest_card {n k : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2)
    (h : 8 + 4 * k = n - 2) : k = (n - 10) / 4 := by omega
private lemma arith_card_x {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    8 + (n - 10) / 4 * 4 = n - 2 := by omega
private lemma arith_two_add_sub {n : ℕ} (hn : 10 ≤ n) : 2 + (n - 2) = n := by omega

private lemma exists_component_decomposition_of_pair {n : ℕ} (hn : 10 ^ 14 ≤ n)
    (hmod : n % 4 = 2) {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj]
    (hfree : FamilyFree counterexampleFamily H') {x y : Fin n} (hxy : x ≠ y)
    (hdeg3 : ∀ z, z ≠ x → z ≠ y → (H'.neighborFinset z \ {x, y}).card ≤ 3)
    (hNxy_card : n - (2 + 24 * (4 * 12 ^ 8)) ≤
      ((H'.neighborFinset x ∩ H'.neighborFinset y) \ {x, y}).card)
    (hW_lb : 3 * n - 6 ≤ 4 * (by classical exact
      (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ).edgeFinset.card))
    (hedge : (by classical exact (counterexampleH n).edgeFinset.card) ≤ H'.edgeFinset.card) :
    H'.edgeFinset.card = (by classical exact (counterexampleH n).edgeFinset.card) ∧
      H'.degree x = n - 1 ∧ H'.degree y = n - 1 ∧
      let R : Set (Fin n) := (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ
      let W : SimpleGraph R := H'.induce R
      ∃ c₀ : W.ConnectedComponent, Nonempty (c₀.toSimpleGraph ≃g pathGraph 8) ∧
        ∀ c : W.ConnectedComponent, c ≠ c₀ → Nonempty (c.toSimpleGraph ≃g pathGraph 4) := by
  classical
  have hfp := (familyFree_counterexampleFamily_iff H').mp hfree
  have hn10 : 10 ≤ n := le_trans (by norm_num) hn
  have hH_edges4_raw :
      4 * (by classical exact (counterexampleH n).edgeFinset.card) = 11 * n - 14 := by
    rw [card_edgeFinset_counterexampleH hn10 hmod]; exact arith_h_edges4 hn10 hmod
  have hH_edges4 : 4 * (counterexampleH n).edgeFinset.card = 11 * n - 14 :=
    (congrArg (4 * ·) (card_edgeFinset_congr_ce _ _)).trans hH_edges4_raw
  have hedge' : (counterexampleH n).edgeFinset.card ≤ H'.edgeFinset.card :=
    (card_edgeFinset_congr_ce _ _).trans_le hedge
  let R : Set (Fin n) := (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ
  let W : SimpleGraph R := H'.induce R
  obtain ⟨_, hcomp_sum, hW_edges_sum⟩ := pair_compl_facts H' hxy
  have hcomp_sum' : (∑ c : W.ConnectedComponent, Nat.card ↥c) = n - 2 :=
    (sum_fintype_congr_ce _ _ _ _ fun _ ↦ rfl).trans hcomp_sum
  have hW_edges_sum' : W.edgeFinset.card =
      ∑ c : W.ConnectedComponent, c.toSimpleGraph.edgeFinset.card :=
    (card_edgeFinset_congr_ce _ _).trans
      (hW_edges_sum.trans (sum_fintype_congr_ce _ _ _ _ fun _ ↦ card_edgeFinset_congr_ce _ _))
  have hc_le_8 : ∀ c : W.ConnectedComponent, Nat.card ↥c ≤ 8 :=
    component_card_le_eight_of_nxy hn hxy hfp.2.2.2.1 hNxy_card
  have hc_iso_p8 : ∀ c : W.ConnectedComponent, Nat.card ↥c = 8 →
      Nonempty (c.toSimpleGraph ≃g pathGraph 8) :=
    component_iso_pathGraph8_of_card_eight hn hxy hfp.2.2.2.2.1 hNxy_card
  have hc_acyc : ∀ c : W.ConnectedComponent, c.toSimpleGraph.IsAcyclic :=
    component_isAcyclic_of_pair hn hfree hxy hdeg3 hNxy_card hW_lb
  have hc_uniq : ∀ c₁ c₂ : W.ConnectedComponent, 5 ≤ Nat.card ↥c₁ → 5 ≤ Nat.card ↥c₂ → c₁ = c₂ :=
    fun _ _ h1 h2 ↦ component_large_unique_of_nxy hn hxy hfp.2.1 hNxy_card h1 h2
  let B₁ := Finset.univ.filter fun c : W.ConnectedComponent ↦ 5 ≤ Nat.card ↥c
  have hcomp_tree_ub : ∀ c : W.ConnectedComponent,
      4 * c.toSimpleGraph.edgeFinset.card ≤ 3 * Nat.card ↥c + if c ∈ B₁ then 4 else 0 := fun c ↦ by
    have ht := (isTree_iff_connected_and_card.mp ⟨c.connected_toSimpleGraph, hc_acyc c⟩).2
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card] at ht
    by_cases h5 : c ∈ B₁
    · simp only [h5, ↓reduceIte]; exact arith_tree_le8_ub ht (hc_le_8 c)
    · simp only [h5, ↓reduceIte, add_zero]
      have hle4 : Nat.card ↥c ≤ 4 := by
        by_contra! hgt; exact h5 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact arith_tree_le4_ub ht hle4
  have hB1_le1 : B₁.card ≤ 1 := Finset.card_le_one.mpr fun c₁ h₁ c₂ h₂ ↦
    hc_uniq c₁ c₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hsum_le : 4 * W.edgeFinset.card ≤ 3 * (n - 2) + B₁.card * 4 := by
    calc 4 * W.edgeFinset.card
        = ∑ c : W.ConnectedComponent, 4 * c.toSimpleGraph.edgeFinset.card := by
            rw [hW_edges_sum', Finset.mul_sum]
      _ ≤ ∑ c : W.ConnectedComponent, (3 * Nat.card ↥c + if c ∈ B₁ then 4 else 0) :=
            Finset.sum_le_sum fun c _ ↦ hcomp_tree_ub c
      _ = 3 * (n - 2) + B₁.card * 4 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcomp_sum', Finset.sum_ite_mem,
              Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  have hW_sharp : 4 * W.edgeFinset.card ≤ 3 * n - 2 := arith_w_sharp hn10 hsum_le hB1_le1
  have hid : H'.edgeFinset.card +
      (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      H'.degree x + H'.degree y + W.edgeFinset.card := by
    have h0 := card_edgeFinset_add_induce_eq_sum_degree_add_induce_compl H'
      ({x, y} : Finset (Fin n))
    rw [Finset.sum_pair hxy] at h0
    exact (congrArg (H'.edgeFinset.card + ·) (card_edgeFinset_congr_ce _ _)).trans
      (h0.trans (congrArg (H'.degree x + H'.degree y + ·) (card_edgeFinset_congr_ce _ _)))
  have hxy_ind_le : (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))).edgeFinset.card ≤ 1 := by
    calc (H'.induce _).edgeFinset.card
        ≤ (Fintype.card (({x, y} : Finset (Fin n)) : Set (Fin n))).choose 2 :=
          card_edgeFinset_le_card_choose_two
      _ = 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
          Finset.card_pair hxy]
        exact Nat.choose_self 2
  have hdx_ub : H'.degree x ≤ n - 1 :=
    Nat.le_sub_one_of_lt (by simpa using H'.degree_lt_card_verts x)
  have hdy_ub : H'.degree y ≤ n - 1 :=
    Nat.le_sub_one_of_lt (by simpa using H'.degree_lt_card_verts y)
  have hadj_xy : H'.Adj x y := by
    by_contra hna
    have hz : (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))).edgeFinset.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        have h := mem_edgeFinset.mp he
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first
          | exact H'.irrefl h | exact hna h | exact hna h.symm)
    have hno : ∀ a b : Fin n, a ≠ b → ¬ H'.Adj a b → H'.degree a ≤ n - 2 := fun a b hab hnab ↦ by
      have hsub : H'.neighborFinset a ⊆ (Finset.univ.erase a).erase b := fun w hw ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hnab (h ▸ (H'.mem_neighborFinset _ _).mp hw),
          Finset.mem_erase.mpr ⟨(H'.ne_of_adj ((H'.mem_neighborFinset _ _).mp hw)).symm,
            Finset.mem_univ _⟩⟩
      have hc := Finset.card_le_card hsub
      rw [H'.card_neighborFinset_eq_degree, Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have hdx2 := hno x y hxy hna
    have hdy2 := hno y x hxy.symm (fun h ↦ hna h.symm)
    have hid0 := hid; rw [hz] at hid0
    exact arith_hadj_xy hn10 hH_edges4 hedge' hid0 hW_sharp hdx2 hdy2
  have hxy_ind_one : (H'.induce (({x, y} : Finset (Fin n)) : Set (Fin n))).edgeFinset.card = 1 :=
    le_antisymm hxy_ind_le (Finset.card_pos.mpr ⟨s(⟨x, by simp⟩, ⟨y, by simp⟩),
      mem_edgeFinset.mpr hadj_xy⟩)
  have hid1 := hid; rw [hxy_ind_one] at hid1
  obtain ⟨hedge_eq', hdx_eq, hdy_eq, hW_eq, hB1_eq1⟩ :=
    arith_decomp_tight hn10 hH_edges4 hedge' hid1 hW_sharp hsum_le hB1_le1 hdx_ub hdy_ub
  have hedge_eq : H'.edgeFinset.card =
      (by classical exact (counterexampleH n).edgeFinset.card) :=
    hedge_eq'.trans (card_edgeFinset_congr_ce _ _)
  have hsum_eq : ∑ c : W.ConnectedComponent, 4 * c.toSimpleGraph.edgeFinset.card =
      ∑ c : W.ConnectedComponent, (3 * Nat.card ↥c + if c ∈ B₁ then 4 else 0) := by
    rw [← Finset.mul_sum, ← hW_edges_sum', hW_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
      hcomp_sum', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hB1_eq1]
    exact arith_three_sub_two hn10
  have hcomp_eq : ∀ c : W.ConnectedComponent,
      4 * c.toSimpleGraph.edgeFinset.card = 3 * Nat.card ↥c + if c ∈ B₁ then 4 else 0 :=
    fun c ↦ (Finset.sum_eq_sum_iff_of_le (fun d _ ↦ hcomp_tree_ub d)).mp hsum_eq c
      (Finset.mem_univ c)
  obtain ⟨c₀, hc₀_mem⟩ := Finset.card_pos.mp (hB1_eq1 ▸ Nat.zero_lt_one)
  have hc₀_5 : 5 ≤ Nat.card ↥c₀ := (Finset.mem_filter.mp hc₀_mem).2
  have hc₀_8 : Nat.card ↥c₀ = 8 := by
    have h0 := hcomp_eq c₀
    have ht := (isTree_iff_connected_and_card.mp ⟨c₀.connected_toSimpleGraph, hc_acyc c₀⟩).2
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card] at ht
    simp only [hc₀_mem, ↓reduceIte] at h0
    exact arith_tree_eq8 ht h0
  obtain ⟨iso₀⟩ := hc_iso_p8 c₀ hc₀_8
  have hrest_4 : ∀ c : W.ConnectedComponent, c ≠ c₀ → Nat.card ↥c = 4 := fun c hne ↦ by
    have hnot : c ∉ B₁ := fun hc ↦ hne (hc_uniq c c₀ (Finset.mem_filter.mp hc).2 hc₀_5)
    have h0 := hcomp_eq c
    have ht := (isTree_iff_connected_and_card.mp ⟨c.connected_toSimpleGraph, hc_acyc c⟩).2
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card] at ht
    simp only [hnot, ↓reduceIte, add_zero] at h0
    exact arith_tree_eq4 ht h0
  have hrest_iso : ∀ c : W.ConnectedComponent, c ≠ c₀ →
      Nonempty (c.toSimpleGraph ≃g pathGraph 4) := fun c hne ↦
    component_iso_pathGraph4_of_card_four hn hxy hfp.2.2.1 hNxy_card hne (hrest_4 c hne)
      hc₀_5 (hc_acyc c)
  exact ⟨hedge_eq, hdx_eq, hdy_eq, c₀, ⟨iso₀⟩, hrest_iso⟩

private theorem extremal_structure_of_familyFree {n : ℕ} (hn : 10 ^ 14 ≤ n) (hmod : n % 4 = 2)
    {H' : SimpleGraph (Fin n)} [DecidableRel H'.Adj]
    (hfree : FamilyFree counterexampleFamily H')
    (hedge : (by classical exact (counterexampleH n).edgeFinset.card) ≤ H'.edgeFinset.card) :
    H'.edgeFinset.card = (by classical exact (counterexampleH n).edgeFinset.card) ∧
      Nonempty (H' ≃g counterexampleH n) := by
  classical
  have hn10 : 10 ≤ n := le_trans (by norm_num) hn
  have hH_edges4_raw :
      4 * (by classical exact (counterexampleH n).edgeFinset.card) = 11 * n - 14 := by
    rw [card_edgeFinset_counterexampleH hn10 hmod]; exact arith_h_edges4 hn10 hmod
  have hH_edges4 : 4 * (counterexampleH n).edgeFinset.card = 11 * n - 14 :=
    (congrArg (4 * ·) (card_edgeFinset_congr_ce _ _)).trans hH_edges4_raw
  have hedge' : (counterexampleH n).edgeFinset.card ≤ H'.edgeFinset.card :=
    (card_edgeFinset_congr_ce _ _).trans_le hedge
  have h11 : 11 * n - 14 ≤ 4 * H'.edgeFinset.card := by
    have h4 := Nat.mul_le_mul_left 4 hedge'
    rw [hH_edges4] at h4; exact h4
  obtain ⟨x, y, hxy, hdeg3, hNxy_card, hW_lb⟩ :=
    exists_large_pair_of_familyFree hn hfree h11
  let R : Set (Fin n) := (({x, y} : Finset (Fin n)) : Set (Fin n))ᶜ
  let W : SimpleGraph R := H'.induce R
  have hR_mem : ∀ z : Fin n, z ∈ R ↔ z ≠ x ∧ z ≠ y := fun z ↦ by simp [R, not_or]
  obtain ⟨hR_card0, hcomp_sum0, _⟩ := pair_compl_facts H' hxy
  have hR_card : Fintype.card R = n - 2 := (Fintype.card_congr (Equiv.refl R)).trans hR_card0
  have hcomp_sum : (∑ c : W.ConnectedComponent, Nat.card ↥c) = n - 2 :=
    (sum_fintype_congr_ce _ _ _ _ fun _ ↦ rfl).trans hcomp_sum0
  obtain ⟨hedge_eq, hdx_eq, hdy_eq, c₀, ⟨iso₀⟩, hrest_iso⟩ :=
    exists_component_decomposition_of_pair hn hmod hfree hxy hdeg3 hNxy_card hW_lb hedge
  refine ⟨hedge_eq, ?_⟩
  have hc₀_8 : Nat.card ↥c₀ = 8 := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr iso₀.toEquiv).trans (Fintype.card_fin 8)
  have hrest_4 : ∀ c : W.ConnectedComponent, c ≠ c₀ → Nat.card ↥c = 4 := fun c hne ↦ by
    obtain ⟨e⟩ := hrest_iso c hne
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin 4)
  let C_rest := (Finset.univ : Finset W.ConnectedComponent).erase c₀
  have hCrest_card : C_rest.card = (n - 10) / 4 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun c : W.ConnectedComponent ↦ Nat.card ↥c)
      (Finset.mem_univ c₀)
    have hsum4 : ∑ c ∈ C_rest, Nat.card ↥c = 4 * C_rest.card :=
      (Finset.sum_congr rfl fun c hc ↦ hrest_4 c (Finset.mem_erase.mp hc).1).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    rw [hcomp_sum, hc₀_8, hsum4] at hsp
    exact arith_crest_card hn10 hmod hsp
  let eRest := C_rest.equivFinOfCardEq hCrest_card
  let iso_i : ∀ i : Fin ((n - 10) / 4), (eRest.symm i).1.toSimpleGraph ≃g pathGraph 4 :=
    fun i ↦ (hrest_iso (eRest.symm i).1 (Finset.mem_erase.mp (eRest.symm i).2).1).some
  let q := (n - 10) / 4
  let fwdX : Fin 8 ⊕ (Σ _ : Fin q, Fin 4) → R := fun
    | .inl k => (iso₀.symm k).1 | .inr ⟨i, k⟩ => ((iso_i i).symm k).1
  have hc_eq : ∀ {c₁ c₂ : W.ConnectedComponent} {a : ↥c₁} {b : ↥c₂}, a.1 = b.1 → c₁ = c₂ :=
    fun {c₁ c₂ a b} h ↦ by
      have ha := (ConnectedComponent.mem_supp_iff c₁ a.1).mp a.2
      have hb := (ConnectedComponent.mem_supp_iff c₂ b.1).mp b.2
      rw [h] at ha; exact ha.symm.trans hb
  have hfwdX_inj : Function.Injective fwdX := fun u v heq ↦ by
    rcases u with k₁ | ⟨i₁, k₁⟩ <;> rcases v with k₂ | ⟨i₂, k₂⟩ <;> dsimp only [fwdX] at heq
    · exact congrArg Sum.inl (iso₀.symm.injective (Subtype.ext heq))
    · exact absurd (hc_eq heq).symm (Finset.mem_erase.mp (eRest.symm i₂).2).1
    · exact absurd (hc_eq heq) (Finset.mem_erase.mp (eRest.symm i₁).2).1
    · obtain rfl : i₁ = i₂ := eRest.symm.injective (Subtype.ext (hc_eq heq))
      obtain rfl : k₁ = k₂ := (iso_i i₁).symm.injective (Subtype.ext heq)
      rfl
  have hcardX : Fintype.card (Fin 8 ⊕ (Σ _ : Fin q, Fin 4)) = Fintype.card R := by
    rw [Fintype.card_sum, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, hR_card]
    exact arith_card_x hn10 hmod
  let isoX : counterexampleXModel q ≃g W :=
    { toEquiv := Equiv.ofBijective fwdX ((Fintype.bijective_iff_injective_and_card fwdX).mpr
        ⟨hfwdX_inj, hcardX⟩)
      map_rel_iff' := fun {u v} ↦ by
        rcases u with k₁ | ⟨i₁, k₁⟩ <;> rcases v with k₂ | ⟨i₂, k₂⟩ <;>
          dsimp only [Equiv.coe_ofBijective, fwdX]
        · rw [counterexampleXModel_adj_inl]
          exact iso₀.symm.map_rel_iff
        · refine ⟨fun h ↦ absurd (((ConnectedComponent.mem_supp_iff _ _).mp
            (iso₀.symm k₁).2).symm.trans ((ConnectedComponent.eq.mpr h.reachable).trans
            ((ConnectedComponent.mem_supp_iff _ _).mp ((iso_i i₂).symm k₂).2))).symm
            (Finset.mem_erase.mp (eRest.symm i₂).2).1,
            fun h ↦ (counterexampleXModel_adj_inl_inr k₁ ⟨i₂, k₂⟩ h).elim⟩
        · refine ⟨fun h ↦ absurd (((ConnectedComponent.mem_supp_iff _ _).mp
            ((iso_i i₁).symm k₁).2).symm.trans ((ConnectedComponent.eq.mpr h.reachable).trans
            ((ConnectedComponent.mem_supp_iff _ _).mp (iso₀.symm k₂).2)))
            (Finset.mem_erase.mp (eRest.symm i₁).2).1,
            fun h ↦ (counterexampleXModel_adj_inr_inl ⟨i₁, k₁⟩ k₂ h).elim⟩
        · by_cases hi : i₁ = i₂
          · subst hi; simp only [counterexampleXModel_adj_inr, sigmaGraph_adj_mk_mk]
            exact (iso_i i₁).symm.map_rel_iff
          · refine ⟨fun h ↦ absurd
              (eRest.symm.injective (Subtype.ext (((ConnectedComponent.mem_supp_iff _ _).mp
              ((iso_i i₁).symm k₁).2).symm.trans ((ConnectedComponent.eq.mpr h.reachable).trans
              ((ConnectedComponent.mem_supp_iff _ _).mp ((iso_i i₂).symm k₂).2))))) hi,
              fun h ↦ (sigmaGraph_adj_of_fst_ne _ hi (counterexampleXModel_adj_inr.mp h)).elim⟩ }
  have hfull : ∀ (a : Fin n) (ha : H'.degree a = n - 1) (z : Fin n), z ≠ a → H'.Adj a z := by
    intro a ha z hza
    have hne : H'.neighborFinset a = Finset.univ.erase a := Finset.eq_of_subset_of_card_le
      (fun w hw ↦ Finset.mem_erase.mpr
        ⟨(H'.ne_of_adj ((H'.mem_neighborFinset _ _).mp hw)).symm, Finset.mem_univ _⟩)
      (by rw [H'.card_neighborFinset_eq_degree, ha, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin])
    exact (H'.mem_neighborFinset _ _).mp (hne.symm ▸ Finset.mem_erase.mpr ⟨hza, Finset.mem_univ _⟩)
  have hadj_xy : H'.Adj x y := hfull x hdx_eq y hxy.symm
  let fwdH : Fin 2 ⊕ R → Fin n := fun | .inl 0 => x | .inl 1 => y | .inr u => u.1
  have hfwdH_inj : Function.Injective fwdH := fun u v heq ↦ by
    rcases u with a | u <;> rcases v with b | v <;> dsimp only [fwdH] at heq
    · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd heq hxy | exact absurd heq hxy.symm
    · fin_cases a <;> [exact absurd heq.symm ((hR_mem v.1).mp v.2).1;
        exact absurd heq.symm ((hR_mem v.1).mp v.2).2]
    · fin_cases b <;> [exact absurd heq ((hR_mem u.1).mp u.2).1;
        exact absurd heq ((hR_mem u.1).mp u.2).2]
    · exact congrArg Sum.inr (Subtype.ext heq)
  let isoJW : (⊤ : SimpleGraph (Fin 2)).join W ≃g H' :=
    { toEquiv := Equiv.ofBijective fwdH ((Fintype.bijective_iff_injective_and_card fwdH).mpr
        ⟨hfwdH_inj, by
          rw [Fintype.card_sum, Fintype.card_fin, hR_card, Fintype.card_fin]
          exact arith_two_add_sub hn10⟩)
      map_rel_iff' := fun {u v} ↦ by
        rcases u with a | u <;> rcases v with b | v <;> dsimp only [Equiv.coe_ofBijective, fwdH]
        · fin_cases a <;> fin_cases b
          · simp
          · simp [hadj_xy]
          · simp [hadj_xy.symm]
          · simp
        · fin_cases a <;> [simpa using hfull x hdx_eq v.1 ((hR_mem v.1).mp v.2).1;
            simpa using hfull y hdy_eq v.1 ((hR_mem v.1).mp v.2).2]
        · fin_cases b <;> [simpa using (hfull x hdx_eq u.1 ((hR_mem u.1).mp u.2).1).symm;
            simpa using (hfull y hdy_eq u.1 ((hR_mem u.1).mp u.2).2).symm]
        · rfl }
  exact ⟨isoJW.symm.trans ((Iso.joinCongr Iso.refl isoX.symm).trans
    (counterexampleHIso hn10 hmod).symm)⟩

/-- **Lemma 2.17 (`\label{extremal graphs for counterexample}`, `main2.tex` line 513)**:
for sufficiently large `n ≡ 2 (mod 4)`, `counterexampleH n` is the unique extremal graph (up to
isomorphism) for `counterexampleFamily`. -/
theorem extremal_graphs_for_counterexample :
    ∀ᶠ n : ℕ in Filter.atTop, n % 4 = 2 →
      counterexampleH n ∈ EXFamily n counterexampleFamily ∧
        ∀ H' : SimpleGraph (Fin n),
          H' ∈ EXFamily n counterexampleFamily ↔ Nonempty (H' ≃g counterexampleH n) := by
  classical
  refine Filter.eventually_atTop.mpr ⟨10 ^ 14, fun n hn hmod ↦ ?_⟩
  have h10 : 10 ≤ n := le_trans (by norm_num) hn
  have hH_free := familyFree_counterexampleH h10 hmod
  have hex_le : exFamily n counterexampleFamily ≤
      (by classical exact (counterexampleH n).edgeFinset.card) := by
    rw [exFamily_le_iff]; intro H' _ hH'_free; by_contra! hgt
    exact ne_of_gt hgt
      ((extremal_structure_of_familyFree hn hmod hH'_free
        ((card_edgeFinset_congr_ce _ _).trans_le hgt.le)).1.trans (card_edgeFinset_congr_ce _ _))
  have hex_eq : exFamily n counterexampleFamily =
      (by classical exact (counterexampleH n).edgeFinset.card) :=
    le_antisymm hex_le (card_edgeFinset_le_exFamily hH_free)
  have hH_mem : counterexampleH n ∈ EXFamily n counterexampleFamily :=
    mem_EXFamily_iff.mpr ⟨hH_free, by rw [hex_eq]⟩
  refine ⟨hH_mem, fun H' ↦ ⟨fun hH' ↦ ?_, fun ⟨e⟩ ↦ mem_EXFamily_of_iso hH_mem e.symm⟩⟩
  obtain ⟨hH'_free, hH'_card⟩ := mem_EXFamily_iff.mp hH'
  have hH'_ge : (by classical exact (counterexampleH n).edgeFinset.card) ≤ H'.edgeFinset.card :=
    (card_edgeFinset_congr_ce _ _).trans_le (hH'_card.trans hex_eq).ge
  exact (extremal_structure_of_familyFree hn hmod hH'_free hH'_ge).2

end Papers.arxiv_2401_07266
