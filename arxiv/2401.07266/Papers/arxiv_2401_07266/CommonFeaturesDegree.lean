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

public import Papers.arxiv_2401_07266.CommonFeatures

/-!
# Common Features of Spectral Extremal Graphs: Eigenweight Equations and `|L'| = k`

Second part of Section 2.2 of Byrne, Desai, and Tait (`arXiv:2401.07266`, `main2.tex`,
lines 309–370): Lemma 2.7 (`vertex_eigenweight_inequality`), Lemma 2.8
(`large_weight_initial_degree_ge`), Lemma 2.9 (`max_vertex_interedges_bounds`), Lemma 2.10
(`large_weight_eigenweight_and_degree`), and Lemma 2.11 (`card_large_weight_eq`).
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-- Disjoint vertex sets `A, B` of cardinalities `r, s` with every pair adjacent in `G` witness
`completeBipartiteGraph (Fin r) (Fin s) ⊑ G`. -/
theorem completeBipartiteGraph_isContained_of_disjoint {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {r s : ℕ} (hdisj : Disjoint A B) (hr : A.card = r) (hs : B.card = s)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : completeBipartiteGraph (Fin r) (Fin s) ⊑ G := by
  let eA : Fin r ≃ A := (A.equivFinOfCardEq hr).symm
  let eB : Fin s ≃ B := (B.equivFinOfCardEq hs).symm
  refine ⟨⟨⟨Sum.elim (fun i ↦ (eA i).1) (fun j ↦ (eB j).1), fun {x y} hxy ↦ ?_⟩,
    fun x y hxy ↦ ?_⟩⟩
  · rcases x with i | j <;> rcases y with i' | j'
    · simp at hxy
    · exact hadj (eA i).1 (eA i).2 (eB j').1 (eB j').2
    · exact (hadj (eA i').1 (eA i').2 (eB j).1 (eB j).2).symm
    · simp at hxy
  · rcases x with i | j <;> rcases y with i' | j'
    · exact congrArg Sum.inl (eA.injective (Subtype.ext hxy))
    · change (eA i).1 = (eB j').1 at hxy
      exact (Finset.disjoint_left.mp hdisj (eA i).2 (hxy ▸ (eB j').2)).elim
    · change (eB j).1 = (eA i').1 at hxy
      exact (Finset.disjoint_left.mp hdisj (eA i').2 (hxy.symm ▸ (eB j).2)).elim
    · exact congrArg Sum.inr (eB.injective (Subtype.ext hxy))

private lemma sum_union_le_nn {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (s t : Finset α) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f),
    Finset.sum_nonneg fun x (_ : x ∈ s ∩ t) ↦ hf x]

private lemma sum_neighbor_inter_eq_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u ∩ B).card = (G.interedges A B).card := by
  rw [interedges_def, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.card_filter]; congr 1; ext w
  simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]; exact and_comm

private lemma sum_sum_neighbor_inter_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} {c : ℝ} (A B : Finset V)
    (hb : ∀ w ∈ B, x w ≤ c) :
    ∑ u ∈ A, ∑ w ∈ G.neighborFinset u ∩ B, x w ≤ c * ((G.interedges A B).card : ℝ) := by
  calc ∑ u ∈ A, ∑ w ∈ G.neighborFinset u ∩ B, x w
      ≤ ∑ u ∈ A, c * ((G.neighborFinset u ∩ B).card : ℝ) := Finset.sum_le_sum fun u _ ↦
        (Finset.sum_le_sum fun w hw ↦ hb w (Finset.mem_inter.mp hw).2).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    _ = c * ((G.interedges A B).card : ℝ) := by
        rw [← Finset.mul_sum]; congr 1; exact_mod_cast sum_neighbor_inter_eq_interedges G A B

private lemma sdiff_inter_union_inter {V : Type*} [Fintype V] [DecidableEq V] (L N : Finset V) :
    Disjoint ((Finset.univ \ L) ∩ N) (L ∩ N) ∧ ((Finset.univ \ L) ∩ N) ∪ (L ∩ N) = N :=
  ⟨Finset.disjoint_left.mpr fun _ huS huL ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp huS).1).2 (Finset.mem_inter.mp huL).1,
    by ext u; by_cases huL : u ∈ L <;> simp [huL]⟩

private lemma notMem_L1_union_L2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (v : V) :
    v ∉ (L ∩ G.neighborFinset v) ∪ (L ∩ distTwoFinset G v) := fun hv_mem ↦ by
  rcases Finset.mem_union.mp hv_mem with hv1 | hv2
  · exact G.notMem_neighborFinset_self v (Finset.mem_inter.mp hv1).2
  · exact (mem_distTwoFinset.mp (Finset.mem_inter.mp hv2).2).1 rfl

private lemma interedges_degree_split_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {S₁ B L : Finset V}
    (hBL : B ⊆ L) : ((G.interedges S₁ B).card : ℝ) ≤ ((k : ℝ) - 1) * (S₁.card : ℝ) +
      (L.card : ℝ) * ((S₁.filter fun u ↦ k ≤ (G.neighborFinset u ∩ B).card).card : ℝ) := by
  set D := S₁.filter fun u ↦ k ≤ (G.neighborFinset u ∩ B).card
  have hd : D ⊆ S₁ := Finset.filter_subset _ S₁
  have b1 : ∑ u ∈ S₁ \ D, (G.neighborFinset u ∩ B).card ≤ (k - 1) * S₁.card := by
    calc ∑ u ∈ S₁ \ D, (G.neighborFinset u ∩ B).card
        ≤ ∑ _u ∈ S₁ \ D, (k - 1) := Finset.sum_le_sum fun u hu ↦ by
          have hnot := (Finset.mem_sdiff.mp hu).2
          simp only [D, Finset.mem_filter, (Finset.mem_sdiff.mp hu).1, true_and, not_le] at hnot
          omega
      _ ≤ (k - 1) * S₁.card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          exact Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)
  have b2 : ∑ u ∈ D, (G.neighborFinset u ∩ B).card ≤ L.card * D.card :=
    (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card (Finset.inter_subset_right.trans hBL)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
  have hnat : (G.interedges S₁ B).card ≤ (k - 1) * S₁.card + L.card * D.card := by
    rw [← sum_neighbor_inter_eq_interedges G S₁ B, ← Finset.sum_sdiff hd]; omega
  have hcast : ((G.interedges S₁ B).card : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * (S₁.card : ℝ) + (L.card : ℝ) * (D.card : ℝ) := by exact_mod_cast hnat
  rwa [Nat.cast_sub hk, Nat.cast_one] at hcast

private lemma adjSpectralRadius_sq_ge {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hkn : k ≤ Fintype.card V) {C : ℝ} (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    (hfree_bip : FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))))
    (hG : IsGraphInSPEX ℱ G) :
    (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) ≤ G.adjSpectralRadius ^ 2 := by
  have hnn : 0 ≤ (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hkn))
  exact (Real.sq_sqrt hnn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (initial_lambda_estimate hkn hC_ex hfree_bip hG).1 2)

private lemma eps_lt_one_of_hvi {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hvi : ε < (2 / 5 - 1 / 4) / (k : ℝ) ^ 3) : ε < 1 := by
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hk)
  linarith [show (2 / 5 - 1 / 4 : ℝ) / (k : ℝ) ^ 3 ≤ 3 / 20 from by
    rw [show (2 / 5 - 1 / 4 : ℝ) = 3 / 20 by ring]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)]

private lemma pigeonhole_k_plus_one_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : FamilyFree ℱ G) {F : Σ m : ℕ, SimpleGraph (Fin m)} (hF : F ∈ ℱ)
    {k m : ℕ} (hm : 1 ≤ m) (hF_sub : F.2 ⊑ completeBipartiteGraph (Fin (k + 1)) (Fin m))
    (L : Finset V) (v : V) (D : Finset V) (hD_sub : D ⊆ (Finset.univ \ L) ∩ G.neighborFinset v)
    (hD_deg : ∀ u ∈ D, k ≤
      (G.neighborFinset u ∩ ((L ∩ G.neighborFinset v) ∪ (L ∩ distTwoFinset G v))).card)
    (hD_card : (m - 1) * L.card.choose k < D.card) : False := by
  let L₁₂ : Finset V := (L ∩ G.neighborFinset v) ∪ (L ∩ distTwoFinset G v)
  have hL₁₂_sub : L₁₂ ⊆ L := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  let φ : V → Finset V := fun u ↦
    if h : k ≤ (G.neighborFinset u ∩ L₁₂).card then
      Classical.choose (Finset.exists_subset_card_eq h) else ∅
  have hφ_spec : ∀ {u : V}, u ∈ D → φ u ⊆ G.neighborFinset u ∩ L₁₂ ∧ (φ u).card = k :=
    fun {u} hu ↦ by
      have hd : k ≤ (G.neighborFinset u ∩ L₁₂).card := hD_deg u hu
      simp only [φ, hd, ↓reduceDIte]; exact Classical.choose_spec (Finset.exists_subset_card_eq hd)
  have hφ_maps : ∀ u ∈ D, φ u ∈ L.powersetCard k := fun u hu ↦
    Finset.mem_powersetCard.mpr ⟨(hφ_spec hu).1.trans (Finset.inter_subset_right.trans hL₁₂_sub),
      (hφ_spec hu).2⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (f := fun _ ↦ 1) hφ_maps
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
  have hex_K : ∃ K₀ ∈ L.powersetCard k, m ≤ (D.filter fun u ↦ φ u = K₀).card := by
    by_contra! hall
    have hle : D.card ≤ (L.powersetCard k).card * (m - 1) := by
      rw [← hfib, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun K hK ↦ Nat.le_sub_one_of_lt (hall K hK)
    rw [Finset.card_powersetCard, Nat.mul_comm] at hle; omega
  obtain ⟨K₀, hK₀, hK₀_m⟩ := hex_K
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hK₀_m
  obtain ⟨u₀, hu₀B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hu₀_filt := Finset.mem_filter.mp (hB_sub hu₀B)
  have hK₀_sub : K₀ ⊆ L₁₂ := hu₀_filt.2 ▸ (hφ_spec hu₀_filt.1).1.trans Finset.inter_subset_right
  have hcard_ins : (insert v K₀).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (fun hvK ↦ notMem_L1_union_L2 G L v (hK₀_sub hvK)),
      (Finset.mem_powersetCard.mp hK₀).2]
  have hB_D : B ⊆ D := fun b hb ↦ (Finset.mem_filter.mp (hB_sub hb)).1
  have hdisj : Disjoint (insert v K₀) B := Finset.disjoint_left.mpr fun a ha hb ↦ by
    rcases Finset.mem_insert.mp ha with rfl | haK
    · exact G.notMem_neighborFinset_self a (Finset.mem_inter.mp (hD_sub (hB_D hb))).2
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hD_sub (hB_D hb))).1).2
        ((Finset.mem_powersetCard.mp hK₀).1 haK)
  have hadj : ∀ a ∈ insert v K₀, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ by
    rcases Finset.mem_insert.mp ha with rfl | haK
    · exact (mem_neighborFinset G a b).mp (Finset.mem_inter.mp (hD_sub (hB_D hb))).2
    · have hb_f := Finset.mem_filter.mp (hB_sub hb)
      exact ((mem_neighborFinset G b a).mp
        (Finset.mem_inter.mp ((hφ_spec hb_f.1).1 (hb_f.2.symm ▸ haK))).1).symm
  exact hG F hF (hF_sub.trans
    (completeBipartiteGraph_isContained_of_disjoint hdisj hcard_ins hB_card hadj))

private lemma sum_subset_L_le_sq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx_le : ∀ u, x u ≤ 1) {A B L : Finset V}
    (hA : A ⊆ L) (hB : B ⊆ L) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hL : (L.card : ℝ) ≤ C₁) :
    ∑ u ∈ A, ∑ w ∈ G.neighborFinset u ∩ B, x w ≤ C₁ ^ 2 := by
  calc ∑ u ∈ A, ∑ w ∈ G.neighborFinset u ∩ B, x w
      ≤ 1 * ((G.interedges A B).card : ℝ) := sum_sum_neighbor_inter_le G A B fun w _ ↦ hx_le w
    _ ≤ ((G.interedges L L).card : ℝ) := by
        rw [one_mul]; exact Nat.cast_le.mpr (Finset.card_le_card (G.interedges_mono hA hB))
    _ ≤ (L.card : ℝ) * (L.card : ℝ) := by exact_mod_cast G.card_interedges_le_mul L L
    _ ≤ C₁ ^ 2 := by rw [sq]; exact mul_le_mul hL hL (Nat.cast_nonneg _) hC₁

/-! ### Lemma 2.7 (`\label{vertex eigenweight equation}`) -/

private lemma vertex_eigenweight_sum_inequality {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {C ε σ β : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hβ : 0 < β)
    (hi : β < (k : ℝ) / (2 * C)) (hii : 10 * C * σ < ε ^ 2)
    (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) →
      IsGraphInSPEX ℱ G → ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x → ∀ v : V,
          let L : Finset V := Finset.univ.filter fun u ↦ σ ≤ x u
          let S₁ : Finset V := (Finset.univ \ L) ∩ G.neighborFinset v
          let L₁ : Finset V := L ∩ G.neighborFinset v
          let L₂ : Finset V := L ∩ distTwoFinset G v
          (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) * x v ≤ (G.degree v : ℝ) * x v +
            (∑ u ∈ S₁, ∑ w ∈ G.neighborFinset u ∩ (L₁ ∪ L₂), x w) +
            ε ^ 2 * (Fintype.card V : ℝ) / 2 := by
  obtain ⟨N_L, hN_L⟩ := large_eigenweight_card_bdd hk hC hσ hβ hi hC_ex
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let C₁ : ℝ := 8 * C * (1 + 3 * C) / (σ * (k : ℝ))
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  obtain ⟨N₁_nat, hN₁_nat⟩ := exists_nat_gt (max (k : ℝ) (2 * C₁ ^ 2 / (C * σ)))
  refine ⟨max N_L N₁_nat, fun {V} _ _ G _ hn hfree_bip hG {x} hx_nn hx_le heig v ↦ ?_⟩
  set n := Fintype.card V
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  have hn_gt : max (k : ℝ) (2 * C₁ ^ 2 / (C * σ)) < (n : ℝ) :=
    lt_of_lt_of_le hN₁_nat (Nat.cast_le.mpr ((le_max_right N_L N₁_nat).trans hn))
  have hkn : k ≤ n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn_gt).le
  have h2C₁ : 2 * C₁ ^ 2 ≤ C * (n : ℝ) * σ := by
    have := (div_lt_iff₀ (mul_pos hC hσ)).mp (lt_of_le_of_lt (le_max_right _ _) hn_gt); linarith
  have hL_bdd : ((Finset.univ.filter fun u : V ↦ σ ≤ x u).card : ℝ) ≤ C₁ :=
    hN_L G ((le_max_left N_L N₁_nat).trans hn) hfree_bip hG hx_nn hx_le heig
  intro L S₁ L₁ L₂
  let S := Finset.univ \ L; let N₁ := G.neighborFinset v; let S₂ := S ∩ distTwoFinset G v
  have hlhs := mul_le_mul_of_nonneg_right (adjSpectralRadius_sq_ge hkn hC_ex hfree_bip hG) (hx_nn v)
  have hN₁_part : Disjoint S₁ L₁ ∧ S₁ ∪ L₁ = N₁ := sdiff_inter_union_inter L N₁
  have hsub_nb : ∀ u ∈ N₁, G.neighborFinset u \ {v} ⊆ (G.neighborFinset u ∩ (L₁ ∪ L₂)) ∪
      ((G.neighborFinset u ∩ S₁) ∪ (G.neighborFinset u ∩ S₂)) := fun u hu w hw ↦ by
    obtain ⟨hwu, hw_ne⟩ := Finset.mem_sdiff.mp hw
    simp only [Finset.mem_union, Finset.mem_inter, L₁, L₂, S₁, S₂, hwu, true_and]
    by_cases hw1 : w ∈ N₁
    · by_cases hwL : w ∈ L
      · exact Or.inl (Or.inl ⟨hwL, hw1⟩)
      · exact Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩, hw1⟩)
    · have hw2 : w ∈ distTwoFinset G v := mem_distTwoFinset.mpr
        ⟨Finset.notMem_singleton.mp hw_ne, fun hvw ↦ hw1 ((mem_neighborFinset G v w).mpr hvw),
          u, (mem_neighborFinset G v u).mp hu, (mem_neighborFinset G u w).mp hwu⟩
      by_cases hwL : w ∈ L
      · exact Or.inl (Or.inr ⟨hwL, hw2⟩)
      · exact Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩, hw2⟩)
  have hx_S : ∀ {w : V}, w ∈ S → x w ≤ σ := fun hw ↦ by
    have hnL := (Finset.mem_sdiff.mp hw).2
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnL; exact hnL.le
  have hsum_v : ∑ u ∈ N₁, ∑ w ∈ G.neighborFinset u, x w =
      (G.degree v : ℝ) * x v + ∑ u ∈ N₁, ∑ w ∈ G.neighborFinset u \ {v}, x w := by
    have hsplit : ∀ u ∈ N₁, ∑ w ∈ G.neighborFinset u, x w =
        x v + ∑ w ∈ G.neighborFinset u \ {v}, x w := fun u hu ↦ by
      rw [Finset.sdiff_singleton_eq_erase, Finset.add_sum_erase _ _
        ((mem_neighborFinset G u v).mpr ((mem_neighborFinset G v u).mp hu).symm)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
      G.card_neighborFinset_eq_degree v, nsmul_eq_mul]
  have hrem_u : ∑ u ∈ N₁, ∑ w ∈ G.neighborFinset u \ {v}, x w ≤
      (∑ u ∈ N₁, ∑ w ∈ G.neighborFinset u ∩ (L₁ ∪ L₂), x w) +
        σ * ((G.interedges S₁ S₁).card : ℝ) + σ * ((G.interedges L₁ S₁).card : ℝ) +
        σ * ((G.interedges N₁ S₂).card : ℝ) := by
    have hstep : ∀ u ∈ N₁, ∑ w ∈ G.neighborFinset u \ {v}, x w ≤
        (∑ w ∈ G.neighborFinset u ∩ (L₁ ∪ L₂), x w) +
          (∑ w ∈ G.neighborFinset u ∩ S₁, x w) + ∑ w ∈ G.neighborFinset u ∩ S₂, x w := fun u hu ↦ by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (hsub_nb u hu) fun w _ _ ↦ hx_nn w
      linarith [sum_union_le_nn hx_nn (G.neighborFinset u ∩ (L₁ ∪ L₂))
        ((G.neighborFinset u ∩ S₁) ∪ (G.neighborFinset u ∩ S₂)),
        sum_union_le_nn hx_nn (G.neighborFinset u ∩ S₁) (G.neighborFinset u ∩ S₂)]
    have hs := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    have bS₁ := sum_sum_neighbor_inter_le G N₁ S₁ fun _ hw ↦ hx_S (Finset.mem_inter.mp hw).1
    have bS₂ := sum_sum_neighbor_inter_le G N₁ S₂ fun _ hw ↦ hx_S (Finset.mem_inter.mp hw).1
    have hN₁S₁ : ((G.interedges N₁ S₁).card : ℝ) =
        ((G.interedges S₁ S₁).card : ℝ) + ((G.interedges L₁ S₁).card : ℝ) := by
      exact_mod_cast (by rw [← sum_neighbor_inter_eq_interedges G N₁ S₁, ← hN₁_part.2,
        Finset.sum_union hN₁_part.1, sum_neighbor_inter_eq_interedges,
        sum_neighbor_inter_eq_interedges])
    rw [hN₁S₁, mul_add] at bS₁; linarith
  have hsum_L₁ := sum_subset_L_le_sq G hx_le (A := L₁) (B := L₁ ∪ L₂) Finset.inter_subset_left
    (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) hC₁_pos.le hL_bdd
  have he_S₁S₁ := mul_le_mul_of_nonneg_left ((card_interedges_self_le_two_mul_linear hG_free
    hC_ex S₁).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ S₁))
      (by positivity))) hσ.le
  have he_L₁S₁ := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ).mpr
    ((card_interedges_disjoint_le_card_edgeFinset G hN₁_part.1.symm).trans
      (card_edgeFinset_le_exFamily_of_fintype hG_free))).trans (hC_ex n)) hσ.le
  have hd_S₂ : Disjoint N₁ S₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
    (mem_distTwoFinset.mp (Finset.mem_inter.mp hu2).2).2.1 ((mem_neighborFinset G v u).mp hu1)
  have he_N₁S₂ := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ).mpr
    ((card_interedges_disjoint_le_card_edgeFinset G hd_S₂).trans
      (card_edgeFinset_le_exFamily_of_fintype hG_free))).trans (hC_ex n)) hσ.le
  have hsplit_N₁ : ∑ u ∈ N₁, ∑ w ∈ G.neighborFinset u ∩ (L₁ ∪ L₂), x w =
      (∑ u ∈ S₁, ∑ w ∈ G.neighborFinset u ∩ (L₁ ∪ L₂), x w) +
        ∑ u ∈ L₁, ∑ w ∈ G.neighborFinset u ∩ (L₁ ∪ L₂), x w := by
    rw [← hN₁_part.2, Finset.sum_union hN₁_part.1]
  have h5C : 5 * C * (n : ℝ) * σ ≤ ε ^ 2 * (n : ℝ) / 2 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 5 * C * σ ≤ ε ^ 2 / 2) (Nat.cast_nonneg n)]
  have := sq_mul_eq_sum_neighborFinset_sum_of_eigenvector heig v
  linarith [sq_nonneg C₁]

/-- **Lemma 2.7 (`\label{vertex eigenweight equation}`, `main2.tex` lines 309–324)**: for
sufficiently large `n = Fintype.card V` and every `v : V`,
`k (n - k) x v ≤ d(v) x v + e(S₁(v), L₁(v) ∪ L₂(v)) + ε² n / 2`. -/
theorem vertex_eigenweight_inequality {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {C ε σ β : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hβ : 0 < β)
    (hi : β < (k : ℝ) / (2 * C)) (hii : 10 * C * σ < ε ^ 2)
    (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) →
      IsGraphInSPEX ℱ G → ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x → ∀ v : V,
          let L : Finset V := Finset.univ.filter fun u ↦ σ ≤ x u
          let S₁ : Finset V := (Finset.univ \ L) ∩ G.neighborFinset v
          let L₁ : Finset V := L ∩ G.neighborFinset v
          let L₂ : Finset V := L ∩ distTwoFinset G v
          (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) * x v ≤
            (G.degree v : ℝ) * x v + ((G.interedges S₁ (L₁ ∪ L₂)).card : ℝ) +
              ε ^ 2 * (Fintype.card V : ℝ) / 2 := by
  obtain ⟨N₀, hN₀⟩ := vertex_eigenweight_sum_inequality hk hC hσ hβ hi hii hC_ex
  refine ⟨N₀, fun {V} _ _ G _ hn hfree_bip hG {x} hx_nn hx_le heig v ↦ ?_⟩
  have hbase := hN₀ G hn hfree_bip hG hx_nn hx_le heig v
  intro L S₁ L₁ L₂
  linarith [hbase, sum_sum_neighbor_inter_le G S₁ (L₁ ∪ L₂) fun w _ ↦ hx_le w]

/-! ### Lemma 2.8 and Lemma 2.9 -/

/-- **Lemma 2.8 (`main2.tex` lines 326–336)**: for sufficiently large `n = Fintype.card V`, every
vertex `v ∈ L' = {v | η ≤ x v}` satisfies `d(v) ≥ (x v - ε) n`. -/
theorem large_weight_initial_degree_ge {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {C η ε σ β : ℝ} (hC : 0 < C) (hε : 0 < ε) (hσ : 0 < σ) (hβ : 0 < β)
    (hi : β < (k : ℝ) / (2 * C)) (hii : 10 * C * σ < ε ^ 2)
    (hv_ineq : (8 * (k : ℝ) ^ 3 + 2) * ε < η) (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) →
      IsGraphInSPEX ℱ G → ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        ∀ v : V, η ≤ x v → (x v - ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) := by
  obtain ⟨F, hF, m, hm, hF_sub⟩ :=
    exists_isContained_completeBipartite_fin_of_not_familyFree_infinite hnot_bip
  obtain ⟨N_eq, hN_eq⟩ := vertex_eigenweight_inequality hk hC hσ hβ hi hii hC_ex
  obtain ⟨N_L, hN_L⟩ := large_eigenweight_card_bdd hk hC hσ hβ hi hC_ex
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  let C₁ : ℝ := 8 * C * (1 + 3 * C) / (σ * (k : ℝ))
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  let B_ch : ℕ := (Nat.floor C₁).choose k
  have h2ε_lt_η : 2 * ε < η := by linarith [show 0 ≤ 8 * (k : ℝ) ^ 3 * ε by positivity]
  obtain ⟨N₂_nat, hN₂_nat⟩ := exists_nat_gt (max ((k : ℝ) ^ 2 / ε ^ 2)
    (max ((2 * C₁ / ε ^ 2 + 1) ^ 2) (((m * B_ch + 1 : ℕ) : ℝ) ^ 2)))
  refine ⟨max N_eq (max N_L (N₂_nat + 1)),
    fun {V} _ G _ hn hfree_bip hG {x} hx_nn hx_le heig v hv_η ↦ ?_⟩
  classical
  set n := Fintype.card V
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  have hn_gt : max ((k : ℝ) ^ 2 / ε ^ 2)
      (max ((2 * C₁ / ε ^ 2 + 1) ^ 2) (((m * B_ch + 1 : ℕ) : ℝ) ^ 2)) < (n : ℝ) :=
    lt_of_lt_of_le hN₂_nat (Nat.cast_le.mpr ((Nat.le_add_right N₂_nat 1).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (by positivity) (lt_of_le_of_lt (le_max_left _ _) hn_gt)
  have hk2_le : (k : ℝ) ^ 2 ≤ ε ^ 2 * (n : ℝ) := by
    have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (lt_of_le_of_lt (le_max_left _ _) hn_gt); linarith
  have hsqrt_C₁ : C₁ * Real.sqrt (n : ℝ) < ε ^ 2 * (n : ℝ) / 2 := by
    have hsq := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn_gt
    have hm2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hε)).mp
      (by linarith [Real.le_sqrt_of_sq_le hsq.le] : 2 * C₁ / ε ^ 2 < Real.sqrt (n : ℝ)))
      (Real.sqrt_pos.mpr hn_pos)
    linarith [show ε ^ 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = ε ^ 2 * (n : ℝ) by
      rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]]
  have hsqrt_pigeon : ((m * B_ch + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn_gt).le
  by_contra! hd_lt
  let L := Finset.univ.filter fun u : V ↦ σ ≤ x u
  let S₁ := (Finset.univ \ L) ∩ G.neighborFinset v
  let L₁ := L ∩ G.neighborFinset v; let L₂ := L ∩ distTwoFinset G v
  have hv_eq := hN_eq G ((le_max_left _ _).trans hn) hfree_bip hG hx_nn hx_le heig v
  have hL_bdd : (L.card : ℝ) ≤ C₁ :=
    hN_L G ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) hfree_bip hG hx_nn hx_le heig
  have he_lb : ((k : ℝ) - 1) * (n : ℝ) * x v + ε ^ 2 * (n : ℝ) / 2 ≤
      ((G.interedges S₁ (L₁ ∪ L₂)).card : ℝ) := by
    linarith [hv_eq, mul_le_mul_of_nonneg_right hd_lt.le (hx_nn v),
      mul_nonneg (sub_nonneg.mpr (hx_le v)) (mul_nonneg hn_pos.le (hx_nn v)),
      mul_le_mul_of_nonneg_left (h2ε_lt_η.le.trans hv_η) (mul_pos hε hn_pos).le,
      show x v * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 by
        simpa using mul_le_mul_of_nonneg_right (hx_le v) (sq_nonneg (k : ℝ))]
  let D : Finset V := S₁.filter fun u ↦ k ≤ (G.neighborFinset u ∩ (L₁ ∪ L₂)).card
  have hD_sqrt : Real.sqrt (n : ℝ) ≤ (D.card : ℝ) := by
    by_contra! hD_lt
    have hS₁_le_d : (S₁.card : ℝ) ≤ (G.degree v : ℝ) := by
      rw [← G.card_neighborFinset_eq_degree v]
      exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have hub_r := interedges_degree_split_le G hk (S₁ := S₁)
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left : L₁ ∪ L₂ ⊆ L)
    linarith [he_lb, hub_r, hsqrt_C₁,
      mul_le_mul_of_nonneg_left (hS₁_le_d.trans hd_lt.le) (by linarith : 0 ≤ (k : ℝ) - 1),
      mul_le_mul hL_bdd hD_lt.le (Nat.cast_nonneg _) hC₁_pos.le,
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ (k : ℝ) - 1) hε.le) hn_pos.le]
  have hmB_le : m * B_ch + 1 ≤ D.card := by exact_mod_cast (hsqrt_pigeon.trans hD_sqrt)
  have h1 : (m - 1) * L.card.choose k ≤ m * B_ch :=
    Nat.mul_le_mul (Nat.sub_le m 1) (Nat.choose_le_choose k (Nat.le_floor hL_bdd))
  exact pigeonhole_k_plus_one_bipartite hG_free hF hm hF_sub L v D
    (Finset.filter_subset _ S₁) (fun u hu ↦ (Finset.mem_filter.mp hu).2) (by omega)

/-- **Lemma 2.9 (`\label{z vertex lemma}`, `main2.tex` lines 338–346)**: at a max-weight vertex `z`
with `x z = 1`, `(1 - ε) k n ≤ e(S₁(z), {z} ∪ L₁(z) ∪ L₂(z)) ≤ (k + ε) n`. -/
theorem max_vertex_interedges_bounds {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {C ε σ β : ℝ} (hC : 0 < C) (hε : 0 < ε) (hσ : 0 < σ) (hβ : 0 < β)
    (hi : β < (k : ℝ) / (2 * C)) (hii : 10 * C * σ < ε ^ 2)
    (hvi : ε < (2 / 5 - 1 / 4) / (k : ℝ) ^ 3) (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) →
      IsGraphInSPEX ℱ G →
      ∀ {x : V → ℝ} {z : V}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        let L : Finset V := Finset.univ.filter fun u ↦ σ ≤ x u
        let S₁ : Finset V := (Finset.univ \ L) ∩ G.neighborFinset z
        let L₁ : Finset V := L ∩ G.neighborFinset z
        let L₂ : Finset V := L ∩ distTwoFinset G z
        (1 - ε) * (k : ℝ) * (Fintype.card V : ℝ) ≤
            ((G.interedges S₁ ({z} ∪ L₁ ∪ L₂)).card : ℝ) ∧
          ((G.interedges S₁ ({z} ∪ L₁ ∪ L₂)).card : ℝ) ≤
            ((k : ℝ) + ε) * (Fintype.card V : ℝ) := by
  obtain ⟨F, hF, m, hm, hF_sub⟩ :=
    exists_isContained_completeBipartite_fin_of_not_familyFree_infinite hnot_bip
  obtain ⟨N_eq, hN_eq⟩ := vertex_eigenweight_inequality hk hC hσ hβ hi hii hC_ex
  obtain ⟨N_L, hN_L⟩ := large_eigenweight_card_bdd hk hC hσ hβ hi hC_ex
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_r
  let C₁ : ℝ := 8 * C * (1 + 3 * C) / (σ * (k : ℝ))
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hε_lt_1 : ε < 1 := eps_lt_one_of_hvi hk hvi
  have hkε_pos : 0 < (k : ℝ) * ε - ε ^ 2 / 2 := by
    linarith [mul_lt_mul_of_pos_left (by linarith : ε / 2 < (k : ℝ)) hε]
  let B_ch : ℕ := (Nat.floor C₁).choose k; let γ : ℝ := ε / C₁
  have hγ_pos : 0 < γ := div_pos hε hC₁_pos
  obtain ⟨N₂_nat, hN₂_nat⟩ := exists_nat_gt
    (max ((C₁ + (k : ℝ) ^ 2) / ((k : ℝ) * ε - ε ^ 2 / 2)) (((m * B_ch + 1 : ℕ) : ℝ) / γ))
  refine ⟨max N_eq (max N_L (N₂_nat + 1)),
    fun {V} _ _ G _ hn hfree_bip hG {x z} hx_nn hx_le hxz heig ↦ ?_⟩
  set n := Fintype.card V
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  have hn_gt : max ((C₁ + (k : ℝ) ^ 2) / ((k : ℝ) * ε - ε ^ 2 / 2))
      (((m * B_ch + 1 : ℕ) : ℝ) / γ) < (n : ℝ) :=
    lt_of_lt_of_le hN₂_nat (Nat.cast_le.mpr ((Nat.le_add_right N₂_nat 1).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hC₁_absorb : C₁ + ε ^ 2 * (n : ℝ) / 2 ≤ (k : ℝ) * ε * (n : ℝ) - (k : ℝ) ^ 2 := by
    have := (div_lt_iff₀ hkε_pos).mp (lt_of_le_of_lt (le_max_left _ _) hn_gt); linarith
  have hγ_pigeon : ((m * B_ch + 1 : ℕ) : ℝ) < γ * (n : ℝ) := by
    have := (div_lt_iff₀ hγ_pos).mp (lt_of_le_of_lt (le_max_right _ _) hn_gt); linarith
  have hz_eq := hN_eq G ((le_max_left _ _).trans hn) hfree_bip hG hx_nn hx_le heig z
  have hL_bdd : ((Finset.univ.filter fun u : V ↦ σ ≤ x u).card : ℝ) ≤ C₁ :=
    hN_L G ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) hfree_bip hG hx_nn hx_le heig
  intro L S₁ L₁ L₂
  have he_z : (G.interedges S₁ {z}).card = S₁.card := by
    rw [← sum_neighbor_inter_eq_interedges G S₁ {z}]
    have h1 : ∀ u ∈ S₁, (G.neighborFinset u ∩ {z}).card = 1 := fun u hu ↦ by
      rw [Finset.inter_singleton_of_mem ((mem_neighborFinset G u z).mpr
        ((mem_neighborFinset G z u).mp (Finset.mem_inter.mp hu).2).symm), Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have he_split_r : ((G.interedges S₁ ({z} ∪ L₁ ∪ L₂)).card : ℝ) =
      (S₁.card : ℝ) + ((G.interedges S₁ (L₁ ∪ L₂)).card : ℝ) := by
    have hun : G.interedges S₁ ({z} ∪ (L₁ ∪ L₂)) =
        G.interedges S₁ {z} ∪ G.interedges S₁ (L₁ ∪ L₂) := by
      ext p; simp [mem_interedges_iff, or_and_right, and_or_left]
    exact_mod_cast (by rw [Finset.union_assoc, hun, Finset.card_union_of_disjoint
      (G.interedges_disjoint_right S₁ (Finset.disjoint_singleton_left.mpr
        (notMem_L1_union_L2 G L z))), he_z])
  constructor
  · have hpart := sdiff_inter_union_inter L (G.neighborFinset z)
    have hcast : (G.degree z : ℝ) = (S₁.card : ℝ) + (L₁.card : ℝ) := by
      exact_mod_cast (by rw [← G.card_neighborFinset_eq_degree z, ← hpart.2,
        Finset.card_union_of_disjoint hpart.1])
    have hL₁_L : (L₁.card : ℝ) ≤ C₁ :=
      (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card Finset.inter_subset_left)).trans hL_bdd
    have hz_eq1 : (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≤
        (G.degree z : ℝ) + ((G.interedges S₁ (L₁ ∪ L₂)).card : ℝ) + ε ^ 2 * (n : ℝ) / 2 := by
      simpa only [hxz, mul_one] using hz_eq
    linarith
  · by_contra! hub_gt
    let D : Finset V := S₁.filter fun u ↦ k ≤ (G.neighborFinset u ∩ (L₁ ∪ L₂)).card
    have hD_γ : γ * (n : ℝ) ≤ (D.card : ℝ) := by
      by_contra! hD_lt
      have hub_r := interedges_degree_split_le G hk (S₁ := S₁)
        (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left : L₁ ∪ L₂ ⊆ L)
      have hLD_lt : (L.card : ℝ) * (D.card : ℝ) < ε * (n : ℝ) :=
        (mul_le_mul_of_nonneg_right hL_bdd (Nat.cast_nonneg _)).trans_lt
          ((mul_lt_mul_of_pos_left hD_lt hC₁_pos).trans_eq
            (by dsimp only [γ]; rw [← mul_assoc, mul_div_cancel₀ _ hC₁_pos.ne']))
      have hkS₁ : (S₁.card : ℝ) + ((k : ℝ) - 1) * (S₁.card : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr (Finset.card_le_univ S₁))
          hk_pos.le]
      linarith
    have hmB_le : m * B_ch + 1 ≤ D.card := by exact_mod_cast (hγ_pigeon.le.trans hD_γ)
    have h1 : (m - 1) * L.card.choose k ≤ m * B_ch :=
      Nat.mul_le_mul (Nat.sub_le m 1) (Nat.choose_le_choose k (Nat.le_floor hL_bdd))
    exact pigeonhole_k_plus_one_bipartite hG_free hF hm hF_sub L z D
      (Finset.filter_subset _ S₁) (fun u hu ↦ (Finset.mem_filter.mp hu).2) (by omega)

/-! ### Lemma 2.10 and Lemma 2.11 -/

/-- **Lemma 2.10 (`\label{large-weight-vertex-degree}`, `main2.tex` lines 348–360)**: for
sufficiently large `n = Fintype.card V` and every `v ∈ L' = {v | η ≤ x v}`,
`x v ≥ 1 - 1 / (4 k³)` and `d(v) ≥ (1 - 2 / (5 k³)) n`. -/
theorem large_weight_eigenweight_and_degree {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {C η ε σ β : ℝ} (hC : 0 < C) (hε : 0 < ε) (hσ : 0 < σ) (hβ : 0 < β)
    (hi : β < (k : ℝ) / (2 * C)) (hii : 10 * C * σ < ε ^ 2)
    (hiv : σ < ε ^ 2 / (30 * (k : ℝ))) (hv_ineq : (8 * (k : ℝ) ^ 3 + 2) * ε < η)
    (hvi : ε < (2 / 5 - 1 / 4) / (k : ℝ) ^ 3) (hvii : ((k : ℝ) + ε) * η + ε ^ 2 / 2 < 1 / 2)
    (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) →
      IsGraphInSPEX ℱ G →
      ∀ {x : V → ℝ} {z : V}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x → ∀ v : V, η ≤ x v →
          1 - 1 / (4 * (k : ℝ) ^ 3) ≤ x v ∧
            (1 - 2 / (5 * (k : ℝ) ^ 3)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) := by
  obtain ⟨N_deg, hN_deg⟩ :=
    large_weight_initial_degree_ge hk hC hε hσ hβ hi hii hv_ineq hC_ex hnot_bip
  obtain ⟨N_z, hN_z⟩ := max_vertex_interedges_bounds hk hC hε hσ hβ hi hii hvi hC_ex hnot_bip
  obtain ⟨N_L, hN_L⟩ := large_eigenweight_card_bdd hk hC hσ hβ hi hC_ex
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_r
  let C₁ : ℝ := 8 * C * (1 + 3 * C) / (σ * (k : ℝ))
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hv_ineq.le
  have hη_le_1 : η ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (k : ℝ) + ε) hη_pos.le,
      sq_nonneg ε]
  have hε_lt_1 : ε < 1 := eps_lt_one_of_hvi hk hvi
  have hσ_lt_η : σ < η := by
    have h1 : ε ^ 2 / (30 * (k : ℝ)) < ε := (div_lt_iff₀ (by positivity)).mpr
      (by linarith [mul_lt_mul_of_pos_left hε_lt_1 hε, mul_le_mul_of_nonneg_left hk_r hε.le])
    linarith [show 0 ≤ 8 * (k : ℝ) ^ 3 * ε by positivity]
  obtain ⟨N₂_nat, hN₂_nat⟩ := exists_nat_gt
    (max (k : ℝ) (max (10 * C₁ ^ 2 / (3 * ε ^ 2)) (2 * (C₁ + (k : ℝ) ^ 2) / ε)))
  refine ⟨max N_deg (max N_z (max N_L (N₂_nat + 1))),
    fun {V} _ G _ hn hfree_bip hG {x z} hx_nn hx_le hxz heig v hv_η ↦ ?_⟩
  classical
  set n := Fintype.card V
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  have hn_gt : max (k : ℝ) (max (10 * C₁ ^ 2 / (3 * ε ^ 2)) (2 * (C₁ + (k : ℝ) ^ 2) / ε)) <
      (n : ℝ) :=
    lt_of_lt_of_le hN₂_nat (Nat.cast_le.mpr ((Nat.le_add_right N₂_nat 1).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))))
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le hk_pos (lt_of_le_of_lt (le_max_left _ _) hn_gt).le
  have hkn : k ≤ n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn_gt).le
  have hC₁_sq : C₁ ^ 2 < (3 / 10) * ε ^ 2 * (n : ℝ) := by
    have := (div_lt_iff₀ (by positivity : 0 < 3 * ε ^ 2)).mp
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn_gt); linarith
  have hC₁_k2 : C₁ + (k : ℝ) ^ 2 < (ε / 2) * (n : ℝ) := by
    have := (div_lt_iff₀ hε).mp
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn_gt); linarith
  have hxv_lb : 1 - 1 / (4 * (k : ℝ) ^ 3) ≤ x v := by
    by_contra! hxv_lt
    have hv_ne_z : v ≠ z := fun hvz ↦ by
      subst hvz; rw [hxz] at hxv_lt; linarith [show (0 : ℝ) < 1 / (4 * (k : ℝ) ^ 3) by positivity]
    let L := Finset.univ.filter fun u : V ↦ σ ≤ x u; let S := Finset.univ \ L
    let N₁z := G.neighborFinset z; let N₁v := G.neighborFinset v
    let S₁z := S ∩ N₁z; let L₁z := L ∩ N₁z; let L₂z := L ∩ distTwoFinset G z
    let Bz : Finset V := {z} ∪ L₁z ∪ L₂z
    have hv_in_L : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hσ_lt_η.le.trans hv_η⟩
    have hL_bdd : (L.card : ℝ) ≤ C₁ :=
      hN_L G ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
        hfree_bip hG hx_nn hx_le heig
    have hz_ie := (hN_z G ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
      hfree_bip hG hx_nn hx_le hxz heig).2
    have hlam_sq := adjSpectralRadius_sq_ge hkn hC_ex hfree_bip hG
    have hN₁z_part : Disjoint S₁z L₁z ∧ S₁z ∪ L₁z = N₁z := sdiff_inter_union_inter L N₁z
    have hS₁z_nb : ∀ u ∈ S₁z, G.neighborFinset u \ {v} ⊆
        (G.neighborFinset u ∩ (Bz \ {v})) ∪ (G.neighborFinset u ∩ S) := fun u hu w hw ↦ by
      obtain ⟨hwu, hw_ne⟩ := Finset.mem_sdiff.mp hw
      by_cases hwL : w ∈ L
      · refine Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hwu, Finset.mem_sdiff.mpr ⟨?_, hw_ne⟩⟩)
        by_cases hwz : w = z
        · subst hwz; simp [Bz]
        · by_cases hw1 : w ∈ N₁z
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hwL, hw1⟩))
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwL, mem_distTwoFinset.mpr
              ⟨hwz, fun hzw ↦ hw1 ((mem_neighborFinset G z w).mpr hzw),
                u, (mem_neighborFinset G z u).mp (Finset.mem_inter.mp hu).2,
                (mem_neighborFinset G u w).mp hwu⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hwu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩⟩)
    have hL₁z_nb : ∀ u ∈ L₁z, G.neighborFinset u \ {v} ⊆
        (G.neighborFinset u ∩ L) ∪ (G.neighborFinset u ∩ S) := fun _ _ w hw ↦ by
      by_cases hwL : w ∈ L
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hwL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hw).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩⟩)
    have hx_S : ∀ {w : V}, w ∈ S → x w ≤ σ := fun hw ↦ by
      have hnL := (Finset.mem_sdiff.mp hw).2
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnL; exact hnL.le
    have hsplit_v : ∑ u ∈ N₁z, ∑ w ∈ G.neighborFinset u, x w =
        ((N₁z ∩ N₁v).card : ℝ) * x v + ∑ u ∈ N₁z, ∑ w ∈ G.neighborFinset u \ {v}, x w := by
      have hterm : ∀ u ∈ N₁z, ∑ w ∈ G.neighborFinset u, x w =
          (if u ∈ N₁v then x v else 0) + ∑ w ∈ G.neighborFinset u \ {v}, x w := fun u _ ↦ by
        by_cases huv : u ∈ N₁v
        · simp only [huv, ↓reduceIte]; rw [Finset.sdiff_singleton_eq_erase, Finset.add_sum_erase _ _
            ((mem_neighborFinset G u v).mpr ((mem_neighborFinset G v u).mp huv).symm)]
        · simp only [huv, ↓reduceIte, zero_add, Finset.sdiff_singleton_eq_erase,
            Finset.erase_eq_of_notMem fun h ↦
              huv ((mem_neighborFinset G v u).mpr ((mem_neighborFinset G u v).mp h).symm)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
    have hS_weight : ∑ u ∈ N₁z, ∑ w ∈ G.neighborFinset u ∩ S, x w ≤ 2 * C * (n : ℝ) * σ := by
      have b1 := sum_sum_neighbor_inter_le G N₁z S fun _ hw ↦ hx_S hw
      have h1 := card_interedges_self_le_two_mul_linear hG_free hC_ex (Finset.univ : Finset V)
      rw [Finset.card_univ] at h1
      linarith [mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ).mpr (Finset.card_le_card
        (G.interedges_mono (Finset.subset_univ N₁z) (Finset.subset_univ S)))).trans h1) hσ.le]
    have hL_weight := sum_subset_L_le_sq G hx_le (A := L₁z) Finset.inter_subset_left
      (Finset.Subset.refl L) hC₁_pos.le hL_bdd
    have hBz_weight := sum_sum_neighbor_inter_le G S₁z (Bz \ {v}) fun w _ ↦ hx_le w
    have hBz_sub_v : (G.interedges S₁z (Bz \ {v})).card + (S₁z ∩ N₁v).card ≤
        (G.interedges S₁z Bz).card := by
      let Ev : Finset (V × V) := (S₁z ∩ N₁v).image fun u ↦ (u, v)
      have hEv_card : Ev.card = (S₁z ∩ N₁v).card :=
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
      have hEv_sub : Ev ⊆ G.interedges S₁z Bz := fun p hp ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨huS₁, huv⟩ := Finset.mem_inter.mp hu
        have hu_adj_v : G.Adj u v := ((mem_neighborFinset G v u).mp huv).symm
        refine G.mk_mem_interedges_iff.mpr ⟨huS₁, ?_, hu_adj_v⟩
        by_cases hzv : G.Adj z v
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hv_in_L, (mem_neighborFinset G z v).mpr hzv⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv_in_L,
            mem_distTwoFinset.mpr ⟨hv_ne_z, hzv, u,
              (mem_neighborFinset G z u).mp (Finset.mem_inter.mp huS₁).2, hu_adj_v⟩⟩)
      have hd_Ev : Disjoint (G.interedges S₁z (Bz \ {v})) Ev := Finset.disjoint_left.mpr
        fun p hp1 hp2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp2
          exact (Finset.mem_sdiff.mp (G.mk_mem_interedges_iff.mp hp1).2.1).2
            (Finset.mem_singleton_self v)
      have hun := Finset.card_le_card (Finset.union_subset
        (G.interedges_mono (Finset.Subset.refl S₁z) (Finset.sdiff_subset (s := Bz) (t := {v})))
        hEv_sub)
      rwa [Finset.card_union_of_disjoint hd_Ev, hEv_card] at hun
    have hrem_bound : ∑ u ∈ N₁z, ∑ w ∈ G.neighborFinset u \ {v}, x w <
        ((G.interedges S₁z (Bz \ {v})).card : ℝ) + ε ^ 2 * (n : ℝ) / 2 := by
      have h1 : ∑ u ∈ N₁z, ∑ w ∈ G.neighborFinset u \ {v}, x w =
          (∑ u ∈ S₁z, ∑ w ∈ G.neighborFinset u \ {v}, x w) +
            ∑ u ∈ L₁z, ∑ w ∈ G.neighborFinset u \ {v}, x w := by
        rw [← hN₁z_part.2, Finset.sum_union hN₁z_part.1]
      have hS₁_le := (Finset.sum_le_sum fun u hu ↦
        (Finset.sum_le_sum_of_subset_of_nonneg (hS₁z_nb u hu) fun w _ _ ↦ hx_nn w).trans
          (sum_union_le_nn hx_nn _ _)).trans_eq Finset.sum_add_distrib
      have hL₁_le := (Finset.sum_le_sum fun u hu ↦
        (Finset.sum_le_sum_of_subset_of_nonneg (hL₁z_nb u hu) fun w _ _ ↦ hx_nn w).trans
          (sum_union_le_nn hx_nn _ _)).trans_eq Finset.sum_add_distrib
      have hS_comb : (∑ u ∈ S₁z, ∑ w ∈ G.neighborFinset u ∩ S, x w) +
          ∑ u ∈ L₁z, ∑ w ∈ G.neighborFinset u ∩ S, x w =
          ∑ u ∈ N₁z, ∑ w ∈ G.neighborFinset u ∩ S, x w := by
        rw [← hN₁z_part.2, Finset.sum_union hN₁z_part.1]
      linarith [mul_lt_mul_of_pos_right hii hn_pos]
    have hlam2_eq : G.adjSpectralRadius ^ 2 = ∑ u ∈ N₁z, ∑ w ∈ G.neighborFinset u, x w := by
      simpa only [hxz, mul_one] using sq_mul_eq_sum_neighborFinset_sum_of_eigenvector heig z
    have hinter_r : ((N₁z ∩ N₁v).card : ℝ) =
        ((S₁z ∩ N₁v).card : ℝ) + ((L₁z ∩ N₁v).card : ℝ) := by
      have h1 : N₁z ∩ N₁v = (S₁z ∩ N₁v) ∪ (L₁z ∩ N₁v) := by
        rw [← Finset.union_inter_distrib_right, hN₁z_part.2]
      exact_mod_cast (congrArg Finset.card h1).trans (Finset.card_union_of_disjoint
        (hN₁z_part.1.mono Finset.inter_subset_left Finset.inter_subset_left))
    have hL₁_inter_le : ((L₁z ∩ N₁v).card : ℝ) ≤ C₁ :=
      (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card
        (Finset.inter_subset_left.trans Finset.inter_subset_left))).trans hL_bdd
    have hBz_r : ((G.interedges S₁z (Bz \ {v})).card : ℝ) + ((S₁z ∩ N₁v).card : ℝ) ≤
        ((G.interedges S₁z Bz).card : ℝ) := by exact_mod_cast hBz_sub_v
    have hcommon_ub : ((N₁z ∩ N₁v).card : ℝ) * (1 / (4 * (k : ℝ) ^ 3)) < 2 * ε * (n : ℝ) := by
      linarith [hlam_sq, hlam2_eq, hsplit_v, hrem_bound,
        mul_le_mul_of_nonneg_left hxv_lt.le (Nat.cast_nonneg (N₁z ∩ N₁v).card), hBz_r, hinter_r,
        hz_ie, hL₁_inter_le, hC₁_k2, mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hε_lt_1.le hε.le) hn_pos.le]
    have hdz : (1 - ε) * (n : ℝ) ≤ (G.degree z : ℝ) := by
      simpa only [hxz] using hN_deg G ((le_max_left _ _).trans hn) hfree_bip hG
        hx_nn hx_le heig z (hxz.symm ▸ hη_le_1)
    have hdv : (η - ε) * (n : ℝ) ≤ (G.degree v : ℝ) :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hv_η ε) hn_pos.le).trans
        (hN_deg G ((le_max_left _ _).trans hn) hfree_bip hG hx_nn hx_le heig v hv_η)
    have hcommon_lb : (η - 2 * ε) * (n : ℝ) ≤ ((N₁z ∩ N₁v).card : ℝ) := by
      have hie := Finset.card_union_add_card_inter N₁z N₁v
      have hun_le : (N₁z ∪ N₁v).card ≤ n := Finset.card_le_univ _
      rw [G.card_neighborFinset_eq_degree z, G.card_neighborFinset_eq_degree v] at hie
      have hcast : (G.degree z : ℝ) + (G.degree v : ℝ) ≤ (n : ℝ) + ((N₁z ∩ N₁v).card : ℝ) := by
        exact_mod_cast (by omega : G.degree z + G.degree v ≤ n + (N₁z ∩ N₁v).card)
      linarith
    have hlt_comb := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcommon_lb (by positivity))
      hcommon_ub
    have hlt_n := lt_of_mul_lt_mul_right
      (by linarith [mul_right_comm (η - 2 * ε) (n : ℝ) (1 / (4 * (k : ℝ) ^ 3))] :
        ((η - 2 * ε) * (1 / (4 * (k : ℝ) ^ 3))) * (n : ℝ) < (2 * ε) * (n : ℝ)) hn_pos.le
    linarith [(div_lt_iff₀ (by positivity : 0 < 4 * (k : ℝ) ^ 3)).mp
      (by rwa [mul_one_div] at hlt_n), hv_ineq]
  refine ⟨hxv_lb, ?_⟩
  have hdv := hN_deg G ((le_max_left _ _).trans hn) hfree_bip hG hx_nn hx_le heig v hv_η
  have hsub_ge : 1 - 2 / (5 * (k : ℝ) ^ 3) ≤ x v - ε := by
    linarith [hvi, show (2 / 5 - 1 / 4 : ℝ) / (k : ℝ) ^ 3 =
      2 / (5 * (k : ℝ) ^ 3) - 1 / (4 * (k : ℝ) ^ 3) by ring]
  exact (mul_le_mul_of_nonneg_right hsub_ge hn_pos.le).trans hdv

/-- **Lemma 2.11 (`main2.tex` lines 362–370)**: for sufficiently large `n = Fintype.card V`,
`|L'| = |{v | η ≤ x v}| = k`. -/
theorem card_large_weight_eq {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {C η ε σ β : ℝ} (hC : 0 < C) (hη : 0 < η) (hε : 0 < ε)
    (hσ : 0 < σ) (hβ : 0 < β) (hi : β < (k : ℝ) / (2 * C)) (hii : 10 * C * σ < ε ^ 2)
    (hiv : σ < ε ^ 2 / (30 * (k : ℝ))) (hv_ineq : (8 * (k : ℝ) ^ 3 + 2) * ε < η)
    (hvi : ε < (2 / 5 - 1 / 4) / (k : ℝ) ^ 3) (hvii : ((k : ℝ) + ε) * η + ε ^ 2 / 2 < 1 / 2)
    (hC_ex : ∀ m : ℕ, (exFamily m ℱ : ℝ) ≤ C * (m : ℝ))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) →
      IsGraphInSPEX ℱ G →
      ∀ {x : V → ℝ} {z : V}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (Finset.univ.filter fun v : V ↦ η ≤ x v).card = k := by
  obtain ⟨F, hF, m, hm, hF_sub⟩ :=
    exists_isContained_completeBipartite_fin_of_not_familyFree_infinite hnot_bip
  obtain ⟨N_lw, hN_lw⟩ := large_weight_eigenweight_and_degree hk hC hε hσ hβ hi hii hiv hv_ineq
    hvi hvii hC_ex hnot_bip
  obtain ⟨N_sum, hN_sum⟩ := vertex_eigenweight_sum_inequality hk hC hσ hβ hi hii hC_ex
  obtain ⟨N_z, hN_z⟩ := max_vertex_interedges_bounds hk hC hε hσ hβ hi hii hvi hC_ex hnot_bip
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    calc (k : ℝ) = (k : ℝ) * 1 * 1 := by ring
      _ ≤ (k : ℝ) * (k : ℝ) * (k : ℝ) := mul_le_mul
          (mul_le_mul_of_nonneg_left hk_r (by positivity)) hk_r zero_le_one (by positivity)
      _ = (k : ℝ) ^ 3 := by ring
  have hη_le_1 : η ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (k : ℝ) + ε) hη.le, sq_nonneg ε]
  obtain ⟨N₂_nat, hN₂_nat⟩ := exists_nat_gt (max (5 * ((m : ℝ) + (k : ℝ) + 1)) (2 * (k : ℝ) ^ 2))
  refine ⟨max N_lw (max N_sum (max N_z (N₂_nat + 1))),
    fun {V} _ G _ hn hfree_bip hG {x z} hx_nn hx_le hxz heig ↦ ?_⟩
  classical
  set n := Fintype.card V; set L' := Finset.univ.filter fun v : V ↦ η ≤ x v
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  have hn_gt : max (5 * ((m : ℝ) + (k : ℝ) + 1)) (2 * (k : ℝ) ^ 2) < (n : ℝ) :=
    lt_of_lt_of_le hN₂_nat (Nat.cast_le.mpr ((Nat.le_add_right N₂_nat 1).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))))
  have hn_5m : 5 * ((m : ℝ) + (k : ℝ) + 1) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn_2k2 : 2 * (k : ℝ) ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  apply le_antisymm
  · by_contra! hgt
    obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ L'.card)
    let nonNbr : V → Finset V := fun v ↦ Finset.univ \ G.neighborFinset v
    let U : Finset V := (Finset.univ \ K) \ K.biUnion nonNbr
    have hnonNbr_ub : ∀ v ∈ K, ((nonNbr v).card : ℝ) ≤ (2 / (5 * (k : ℝ) ^ 3)) * (n : ℝ) :=
      fun v hv ↦ by
        have hdv := (hN_lw G ((le_max_left _ _).trans hn) hfree_bip hG hx_nn hx_le hxz heig v
          (Finset.mem_filter.mp (hK_sub hv)).2).2
        have hcard : (nonNbr v).card + G.degree v = n := by
          dsimp only [n]; rw [← G.card_neighborFinset_eq_degree v, ← Finset.card_univ (α := V)]
          exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
        have hcast : ((nonNbr v).card : ℝ) + (G.degree v : ℝ) = (n : ℝ) := by exact_mod_cast hcard
        linarith
    have hbi_ub : ((K.biUnion nonNbr).card : ℝ) ≤ (4 / 5) * (n : ℝ) := by
      have hcast : ((K.biUnion nonNbr).card : ℝ) ≤ ∑ v ∈ K, ((nonNbr v).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hsum_le := (Finset.sum_le_sum hnonNbr_ub).trans_eq
        (by rw [Finset.sum_const, hK_card, nsmul_eq_mul])
      have hfrac : ((k + 1 : ℕ) : ℝ) * (2 / (5 * (k : ℝ) ^ 3)) ≤ 4 / 5 :=
        (mul_le_mul_of_nonneg_right (by push_cast; linarith [one_le_pow₀ hk_r (n := 3)] :
          ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 3) (by positivity)).trans_eq (by field_simp; ring)
      linarith [mul_le_mul_of_nonneg_right hfrac hn_pos.le]
    have hU_m : m ≤ U.card := by
      have s1 : Finset.univ ⊆ (U ∪ K) ∪ K.biUnion nonNbr := fun w _ ↦ by
        by_cases hwK : w ∈ K
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwK)
        · by_cases hwB : w ∈ K.biUnion nonNbr
          · exact Finset.mem_union_right _ hwB
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwK⟩, hwB⟩))
      have hc1 := Finset.card_le_card s1; rw [Finset.card_univ] at hc1
      have hc2 := Finset.card_union_le (U ∪ K) (K.biUnion nonNbr)
      have hc3 := Finset.card_union_le U K
      have hu1_r : (n : ℝ) ≤ (U.card : ℝ) + ((k + 1 : ℕ) : ℝ) + ((K.biUnion nonNbr).card : ℝ) := by
        exact_mod_cast (by omega : n ≤ U.card + (k + 1) + (K.biUnion nonNbr).card)
      exact_mod_cast (by push_cast at hu1_r; linarith : (m : ℝ) < (U.card : ℝ)).le
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hU_m
    have hdisj : Disjoint K B := Finset.disjoint_left.mpr fun a ha hb ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hB_sub hb)).1).2 ha
    have hadj : ∀ a ∈ K, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ by
      have hnot_nn : b ∉ nonNbr a := fun h ↦
        (Finset.mem_sdiff.mp (hB_sub hb)).2 (Finset.mem_biUnion.mpr ⟨a, ha, h⟩)
      simp only [nonNbr, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hnot_nn
      exact (mem_neighborFinset G a b).mp hnot_nn
    exact hG_free F hF (hF_sub.trans
      (completeBipartiteGraph_isContained_of_disjoint hdisj hK_card hB_card hadj))
  · by_contra! hlt
    have hz_L' : z ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz.symm ▸ hη_le_1⟩
    have hk2 : 2 ≤ k := by have := Finset.card_pos.mpr ⟨z, hz_L'⟩; omega
    let L := Finset.univ.filter fun u : V ↦ σ ≤ x u
    let S₁ := (Finset.univ \ L) ∩ G.neighborFinset z
    let L₁ := L ∩ G.neighborFinset z; let L₂ := L ∩ distTwoFinset G z
    have hsum_z := hN_sum G ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
      hfree_bip hG hx_nn hx_le heig z
    have hz_ie := (hN_z G ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hn))) hfree_bip hG hx_nn hx_le hxz heig).2
    have hsplit_w : ∑ u ∈ S₁, ∑ w ∈ G.neighborFinset u ∩ (L₁ ∪ L₂), x w ≤
        ((G.interedges S₁ (L'.erase z)).card : ℝ) +
          η * ((G.interedges S₁ ((L₁ ∪ L₂) \ L')).card : ℝ) := by
      have hsub : ∀ u ∈ S₁, G.neighborFinset u ∩ (L₁ ∪ L₂) ⊆
          (G.neighborFinset u ∩ (L'.erase z)) ∪ (G.neighborFinset u ∩ ((L₁ ∪ L₂) \ L')) :=
        fun _ _ w hw ↦ by
          obtain ⟨hwu, hw12⟩ := Finset.mem_inter.mp hw
          by_cases hwL' : w ∈ L'
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwu, Finset.mem_erase.mpr
              ⟨fun h ↦ notMem_L1_union_L2 G L z (by subst h; exact hw12), hwL'⟩⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hwu, Finset.mem_sdiff.mpr ⟨hw12, hwL'⟩⟩)
      have hs := (Finset.sum_le_sum fun u hu ↦
        (Finset.sum_le_sum_of_subset_of_nonneg (hsub u hu) fun w _ _ ↦ hx_nn w).trans
          (sum_union_le_nn hx_nn _ _)).trans_eq Finset.sum_add_distrib
      have b1 := sum_sum_neighbor_inter_le G S₁ (L'.erase z) fun w _ ↦ hx_le w
      have b2 := sum_sum_neighbor_inter_le G S₁ ((L₁ ∪ L₂) \ L') fun w hw ↦ by
        have hnL' := (Finset.mem_sdiff.mp hw).2
        simp only [L', Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnL'
        exact hnL'.le
      linarith
    have hdz_le : (G.degree z : ℝ) + ((G.interedges S₁ (L'.erase z)).card : ℝ) ≤
        ((k : ℝ) - 1) * (n : ℝ) := by
      have hd1 : G.degree z ≤ n := (G.degree_lt_card_verts z).le
      have her_card : (L'.erase z).card ≤ k - 2 := by rw [Finset.card_erase_of_mem hz_L']; omega
      have hie_le : (G.interedges S₁ (L'.erase z)).card ≤ n * (k - 2) :=
        (G.card_interedges_le_mul S₁ (L'.erase z)).trans
          (Nat.mul_le_mul (Finset.card_le_univ S₁) her_card)
      have hnat : G.degree z + (G.interedges S₁ (L'.erase z)).card ≤ (k - 1) * n := by
        have : n + n * (k - 2) = (k - 1) * n := by
          rw [show k - 1 = 1 + (k - 2) by omega, Nat.add_mul, Nat.one_mul, Nat.mul_comm n (k - 2)]
        omega
      have hcast : (G.degree z : ℝ) + ((G.interedges S₁ (L'.erase z)).card : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub hk, Nat.cast_one] at hcast
    have hie_η_le : η * ((G.interedges S₁ ((L₁ ∪ L₂) \ L')).card : ℝ) ≤
        η * (((k : ℝ) + ε) * (n : ℝ)) := by
      have hsub : (L₁ ∪ L₂) \ L' ⊆ {z} ∪ L₁ ∪ L₂ := fun w hw ↦ by
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hw).1 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
        · exact Finset.mem_union_right _ h2
      exact mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ).mpr (Finset.card_le_card
        (G.interedges_mono (Finset.Subset.refl _) hsub))).trans hz_ie) hη.le
    have hsum_z1 : (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≤
        (G.degree z : ℝ) + (∑ u ∈ S₁, ∑ w ∈ G.neighborFinset u ∩ (L₁ ∪ L₂), x w) +
          ε ^ 2 * (n : ℝ) / 2 := by simpa only [hxz, mul_one] using hsum_z
    linarith [mul_lt_mul_of_pos_right hvii hn_pos]

end Papers.arxiv_2401_07266
