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

public import PaperLib.Combinatorics.LabeledTree.EdgeCompletion
public import Papers.arxiv_2401_07266.CommonFeaturesFinish

/-!
# Trees with a Cherry in the Larger Part and Labeled-Tree Completion Counts

Deterministic tree-extremal results and labeled-tree edge-completion counts for Section 1.2
("Almost all trees", `main2.tex`, line 147) and Section 2.6 ("Forbidden trees", `main2.tex`,
lines 556–570) of Byrne, Desai, and Tait (`arXiv:2401.07266`):

- `exists_bipartition_of_isTree`, `exFamily_isAcyclic_isBigO`,
  `not_familyFree_completeBipartite_succ_of_bipartition`, `free_completeBipartite_of_bipartition`.
- `familySaturated_completeBipartite_of_cherry_in_larger_part`,
  `familySaturated_completeBipartite_nat_of_cherry_in_larger_part`,
  `eventually_isGraphInEXContains_completeBipartite_of_cherry`.
- `spex_tree_of_cherry_in_larger_part` (`main2.tex`, line 147), `DoubleCherryEdge` (`A_{ij}`,
  `main2.tex`, line 559), `spex_tree_of_double_cherry_edge`, and concrete `Fin 6` witness
  `exists_tree_fin6_spex_completeBipartite` (`D_{2,2}`).
- Lemma 2.18 (`\label{tree completion}`): `tree_completion_single`, `tree_completion_share`,
  `tree_completion_disjoint`, and `tree_completion_counts` (`main2.tex`, lines 563–569).
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

/-! ### 1. Tree Bipartitions, Linear Turán Bound, and `K_{k, ∞}`-Freeness -/

/-- Every finite tree admits a proper 2-coloring `W = A ⊔ B` with `A.card ≤ B.card`. -/
theorem exists_bipartition_of_isTree {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ A B : Finset W, Disjoint A B ∧ A ∪ B = Finset.univ ∧
      T.IsIndepSet (A : Set W) ∧ T.IsIndepSet (B : Set W) ∧ A.card ≤ B.card := by
  obtain ⟨c⟩ := hT.isBipartite
  let S₀ : Finset W := Finset.univ.filter fun w ↦ c w = 0
  let S₁ : Finset W := Finset.univ.filter fun w ↦ c w = 1
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun w h0 h1 ↦
    absurd (((Finset.mem_filter.mp h0).2).symm.trans (Finset.mem_filter.mp h1).2) (by decide)
  have hcov : S₀ ∪ S₁ = Finset.univ := by
    ext w; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases c w with ⟨_ | _ | _, hlt⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have hind₀ : T.IsIndepSet (S₀ : Set W) := fun x hx y hy _ hadj ↦
    c.valid hadj (((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm)
  have hind₁ : T.IsIndepSet (S₁ : Set W) := fun x hx y hy _ hadj ↦
    c.valid hadj (((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm)
  exact if hle : S₀.card ≤ S₁.card then ⟨S₀, S₁, hdisj, hcov, hind₀, hind₁, hle⟩
    else ⟨S₁, S₀, hdisj.symm, Finset.union_comm S₀ S₁ ▸ hcov, hind₁, hind₀, by omega⟩

/-- For any finite acyclic graph `T`, `exFamily n {toFinGraphSigma T} = O(n)`. -/
theorem exFamily_isAcyclic_isBigO {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsAcyclic) :
    (fun n : ℕ ↦ (exFamily n {toFinGraphSigma T} : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isBigO_exFamily_iff]
  refine ⟨max 1 (Fintype.card W : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hW : 2 ≤ Fintype.card W
  · rw [exFamily_singleton_toFinGraphSigma]
    have hnat : extremalNumber n T ≤ Fintype.card W * n :=
      (extremalNumber_le_of_isAcyclic n hT hW).trans (Nat.mul_le_mul_right n (Nat.sub_le _ _))
    exact (Nat.cast_le (α := ℝ).mpr hnat).trans (by
      push_cast; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))
  · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hzero : exFamily n {toFinGraphSigma T} = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact exFamily_zero _
      · refine Nat.eq_zero_of_le_zero (exFamily_le_iff.mpr fun G _ hfree ↦ ?_)
        rw [familyFree_singleton_toFinGraphSigma] at hfree
        exact (hfree ⟨⟨⟨fun _ ↦ ⟨0, hn⟩, fun {x y} hxy ↦
          (T.ne_of_adj hxy (Subsingleton.elim x y)).elim⟩, fun x y _ ↦ Subsingleton.elim x y⟩⟩).elim
    rw [hzero, Nat.cast_zero]; positivity

private lemma mem_right_iff_not_mem_left {W : Type*} [Fintype W] [DecidableEq W] {A B : Finset W}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) (w : W) : w ∈ B ↔ w ∉ A :=
  ⟨fun hwB hwA ↦ Finset.disjoint_left.mp hdisj hwA hwB,
    fun hwA ↦ (Finset.mem_union.mp (hcov ▸ Finset.mem_univ w)).resolve_left hwA⟩

private lemma adj_bipartition_iff {W : Type*} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    {A B : Finset W} (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hA_ind : T.IsIndepSet (A : Set W)) (hB_ind : T.IsIndepSet (B : Set W))
    {x y : W} (hxy : T.Adj x y) : x ∈ A ↔ y ∉ A :=
  ⟨fun hxA hyA ↦ hA_ind hxA hyA hxy.ne hxy, fun hyA ↦ Classical.not_not.mp fun hxA ↦
    hB_ind ((mem_right_iff_not_mem_left hdisj hcov x).mpr hxA)
      ((mem_right_iff_not_mem_left hdisj hcov y).mpr hyA) hxy.ne hxy⟩

/-- If `T` has a proper 2-coloring `W = A ⊔ B` with `A.card = k + 1`, then `K_{k + 1, ∞}` is not
`{toFinGraphSigma T}`-free. -/
theorem not_familyFree_completeBipartite_succ_of_bipartition {W : Type*} [Fintype W]
    [DecidableEq W] {T : SimpleGraph W} {A B : Finset W} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) (hA_ind : T.IsIndepSet (A : Set W))
    (hB_ind : T.IsIndepSet (B : Set W)) {k : ℕ} (hA_card : A.card = k + 1) :
    ¬ FamilyFree {toFinGraphSigma T} (completeBipartiteGraph (Fin (k + 1)) ℕ) := by
  rw [familyFree_singleton_toFinGraphSigma]; intro hfree
  let eA : A ≃ Fin (k + 1) := A.equivFinOfCardEq hA_card
  let f : W → Fin (k + 1) ⊕ ℕ := fun w ↦
    if hw : w ∈ A then .inl (eA ⟨w, hw⟩)
    else .inr (B.equivFin ⟨w, (mem_right_iff_not_mem_left hdisj hcov w).mpr hw⟩).val
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    dsimp only [f] at hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [hx, hy, ↓reduceDIte, Sum.inl.injEq] at hxy
      exact congrArg Subtype.val (eA.injective hxy)
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · simp only [hx, hy, ↓reduceDIte, Sum.inr.injEq, Fin.val_inj] at hxy
      exact congrArg Subtype.val (B.equivFin.injective hxy)
  refine hfree ⟨⟨⟨f, fun {x y} hadj ↦ ?_⟩, hf_inj⟩⟩
  have hside := adj_bipartition_iff hdisj hcov hA_ind hB_ind hadj
  dsimp only [f]
  by_cases hx : x ∈ A
  · simp [hx, hside.mp hx]
  · simp [hx, Classical.not_not.mp (mt hside.mpr hx)]

/-- If `T` is connected and has a proper 2-coloring `W = A ⊔ B` with `k + 1 = A.card ≤ B.card`,
then `completeBipartiteGraph (Fin k) α` is `T`-free for every vertex type `α`. -/
theorem free_completeBipartite_of_bipartition {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hconn : T.Connected) {A B : Finset W} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) (hA_ind : T.IsIndepSet (A : Set W))
    (hB_ind : T.IsIndepSet (B : Set W)) {k : ℕ} (hA_card : A.card = k + 1) (hAB : A.card ≤ B.card)
    (α : Type*) : T.Free (completeBipartiteGraph (Fin k) α) := by
  rintro ⟨f⟩; obtain ⟨w₀⟩ := hconn.nonempty
  have hwalk : ∀ {x y : W}, T.Walk x y →
      ((x ∈ A ↔ (f x).isLeft = true) ↔ (y ∈ A ↔ (f y).isLeft = true)) := by
    intro x y p; induction p with
    | nil => exact Iff.rfl
    | @cons a b c hab _ ih =>
      have h1 := adj_bipartition_iff hdisj hcov hA_ind hB_ind hab
      have hmap := f.toHom.map_adj hab; simp only [Copy.toHom_apply] at hmap
      have h2 : (f a).isLeft = true ↔ ¬ ((f b).isLeft = true) := by
        cases hfa : f a <;> cases hfb : f b <;> simp_all
      exact (by tauto : (a ∈ A ↔ (f a).isLeft = true) ↔ (b ∈ A ↔ (f b).isLeft = true)).trans ih
  have hsame : ∀ w : W, (w₀ ∈ A ↔ (f w₀).isLeft = true) ↔ (w ∈ A ↔ (f w).isLeft = true) :=
    fun w ↦ hwalk (hconn w₀ w).some
  have hcard_le : ∀ S : Finset W, (∀ w ∈ S, (f w).isLeft = true) → S.card ≤ k := fun S hS ↦ by
    let g : S → Fin k := fun w ↦ match hfw : f w.1 with
      | .inl i => i | .inr _ => False.elim (by have := hS w.1 w.2; rw [hfw] at this; simp at this)
    have hg : ∀ w : S, f w.1 = .inl (g w) := fun w ↦ by
      dsimp only [g]; split
      · rename_i i hfw; exact hfw.symm ▸ rfl
      · rename_i r hfw; exfalso; have := hS w.1 w.2; rw [hfw] at this; simp at this
    have hg_inj : Function.Injective g := fun u v huv ↦
      Subtype.ext (f.injective ((hg u).trans (congrArg Sum.inl huv) |>.trans (hg v).symm))
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj
  by_cases hw₀ : w₀ ∈ A ↔ (f w₀).isLeft = true
  · have := hcard_le A fun w hw ↦ ((hsame w).mp hw₀).mp hw; omega
  · have hB_left : ∀ w ∈ B, (f w).isLeft = true := fun w hw ↦ by
      have hnotA := (mem_right_iff_not_mem_left hdisj hcov w).mp hw
      have hiff : ¬ (w ∈ A ↔ (f w).isLeft = true) := mt (hsame w).mpr hw₀
      exact if hl : (f w).isLeft = true then hl
        else (hiff ⟨fun h ↦ (hnotA h).elim, fun h ↦ (hl h).elim⟩).elim
    have := hcard_le B hB_left; omega

/-! ### 2. Saturation of `K_{k, ∞}` and `K_{k, n - k}` -/

private lemma neighborFinset_subset_left_of_mem_right {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] {A B : Finset W} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) (hB_ind : T.IsIndepSet (B : Set W)) {b : W} (hb : b ∈ B) :
    T.neighborFinset b ⊆ A := fun w hw ↦ by
  have hadj := (mem_neighborFinset T b w).mp hw
  exact Classical.not_not.mp fun hwA ↦
    hB_ind hb ((mem_right_iff_not_mem_left hdisj hcov w).mpr hwA) hadj.ne hadj

private lemma adj_iff_eq_of_degree_eq_one {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] {ℓ b : W} (hdeg : T.degree ℓ = 1) (hadj : T.Adj b ℓ) (w : W) :
    T.Adj ℓ w ↔ w = b := by
  classical
  have hmem : b ∈ T.neighborFinset ℓ := (mem_neighborFinset T ℓ b).mpr hadj.symm
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (T.card_neighborFinset_eq_degree ℓ ▸ hdeg)
  have hzb : b = z := Finset.mem_singleton.mp (hz ▸ hmem)
  rw [← mem_neighborFinset, hz, ← hzb, Finset.mem_singleton]

private lemma exists_inj_avoid_two {α : Type*} {n : ℕ} (ι : Fin (n + 2) ↪ α) (r₁ r₂ : α) :
    Nonempty (Fin n ↪ {r : α // r ≠ r₁ ∧ r ≠ r₂}) := by
  classical
  let img : Finset α := Finset.univ.image ι
  have himg_card : img.card = n + 2 := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_fin]
  let rem : Finset α := (img.erase r₁).erase r₂
  have hrem_card : n ≤ rem.card := by
    have h1 := Finset.pred_card_le_card_erase (s := img) (a := r₁)
    have h2 := Finset.pred_card_le_card_erase (s := img.erase r₁) (a := r₂)
    dsimp only [rem]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hrem_card
  let eS : Fin n ≃ S := (S.equivFinOfCardEq hS_card).symm
  refine ⟨⟨fun i ↦ ⟨(eS i).1, ?_⟩, fun i j hij ↦ eS.injective (Subtype.ext (Subtype.mk.inj hij))⟩⟩
  have hmem : (eS i).1 ∈ rem := hS_sub (eS i).2
  exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1, (Finset.mem_erase.mp hmem).1⟩

private lemma injective_of_two_special {W β : Type*} {s₁ s₂ : W} (f : W → β) {v₁ v₂ : β}
    (hs₁ : f s₁ = v₁) (hs₂ : f s₂ = v₂)
    (ho₁ : ∀ {w}, f w = v₁ → w = s₁) (ho₂ : ∀ {w}, f w = v₂ → w = s₂)
    (hrest : ∀ {x y}, x ≠ s₁ → y ≠ s₁ → x ≠ s₂ → y ≠ s₂ → f x = f y → x = y) :
    Function.Injective f := fun x y hxy ↦ by
  if hx1 : x = s₁ then exact hx1.trans (ho₁ (hxy.symm.trans (hx1 ▸ hs₁))).symm
  else if hy1 : y = s₁ then exact (ho₁ (hxy.trans (hy1 ▸ hs₁))).trans hy1.symm
  else if hx2 : x = s₂ then exact hx2.trans (ho₂ (hxy.symm.trans (hx2 ▸ hs₂))).symm
  else if hy2 : y = s₂ then exact (ho₂ (hxy.trans (hy2 ▸ hs₂))).trans hy2.symm
  else exact hrest hx1 hy1 hx2 hy2 hxy

private lemma isContained_sup_right_edge_of_cherry {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] {A B : Finset W} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) (hA_ind : T.IsIndepSet (A : Set W))
    (hB_ind : T.IsIndepSet (B : Set W)) {k : ℕ} (hA_card : A.card = k + 1)
    {b₀ : W} (hb₀ : b₀ ∈ B) (hdeg_b₀ : 3 ≤ T.degree b₀)
    (huniq : ∃! u : W, T.Adj b₀ u ∧ T.degree u ≠ 1)
    {α : Type*} (ι : Fin (A.card + B.card) ↪ α) {r₁ r₂ : α} (hr : r₁ ≠ r₂) :
    T ⊑ completeBipartiteGraph (Fin k) α ⊔ SimpleGraph.edge (.inr r₁) (.inr r₂) := by
  obtain ⟨u₁, ⟨hadj_u₁, _⟩, huniq_u₁⟩ := huniq
  have hnb_sub := neighborFinset_subset_left_of_mem_right hdisj hcov hB_ind hb₀
  have hnb_card : 3 ≤ (T.neighborFinset b₀).card := T.card_neighborFinset_eq_degree b₀ ▸ hdeg_b₀
  have hu₁_mem : u₁ ∈ T.neighborFinset b₀ := (mem_neighborFinset T b₀ u₁).mpr hadj_u₁
  obtain ⟨ℓ₁, hℓ₁_er⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hu₁_mem]; omega : 0 < ((T.neighborFinset b₀).erase u₁).card)
  have hℓ₁_ne_u₁ : ℓ₁ ≠ u₁ := (Finset.mem_erase.mp hℓ₁_er).1
  have hℓ₁_nb : ℓ₁ ∈ T.neighborFinset b₀ := (Finset.mem_erase.mp hℓ₁_er).2
  have hadj_ℓ₁ : T.Adj b₀ ℓ₁ := (mem_neighborFinset T b₀ ℓ₁).mp hℓ₁_nb
  have hℓ₁_A : ℓ₁ ∈ A := hnb_sub hℓ₁_nb
  have hℓ₁_deg : T.degree ℓ₁ = 1 :=
    Classical.not_not.mp fun hne1 ↦ hℓ₁_ne_u₁ (huniq_u₁ ℓ₁ ⟨hadj_ℓ₁, hne1⟩)
  have hℓ₁_ne_b₀ : ℓ₁ ≠ b₀ := fun h ↦ Finset.disjoint_left.mp hdisj hℓ₁_A (h ▸ hb₀)
  have hAe_card : (A.erase ℓ₁).card = k := by rw [Finset.card_erase_of_mem hℓ₁_A, hA_card]; omega
  let eA : A.erase ℓ₁ ≃ Fin k := (A.erase ℓ₁).equivFinOfCardEq hAe_card
  have hBe_le : (B.erase b₀).card + 2 ≤ A.card + B.card := by
    rw [Finset.card_erase_of_mem hb₀]
    have := hnb_card.trans (Finset.card_le_card hnb_sub)
    have : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hb₀⟩; omega
  obtain ⟨gR⟩ := exists_inj_avoid_two ((Fin.castLEEmb hBe_le).trans ι) r₁ r₂
  let eB : B.erase b₀ ≃ Fin (B.erase b₀).card := (B.erase b₀).equivFin
  let f : W → Fin k ⊕ α := fun w ↦
    if hwℓ : w = ℓ₁ then .inr r₁
    else if hwb : w = b₀ then .inr r₂
    else if hwA : w ∈ A then .inl (eA ⟨w, Finset.mem_erase.mpr ⟨hwℓ, hwA⟩⟩)
    else .inr (gR (eB ⟨w, Finset.mem_erase.mpr
      ⟨hwb, (mem_right_iff_not_mem_left hdisj hcov w).mpr hwA⟩⟩)).1
  have hf_ℓ : f ℓ₁ = .inr r₁ := by simp only [f, ↓reduceDIte]
  have hf_b : f b₀ = .inr r₂ := by simp only [f, hℓ₁_ne_b₀.symm, ↓reduceDIte]
  have hf_A : ∀ {w : W} (hwℓ : w ≠ ℓ₁) (hwA : w ∈ A),
      f w = .inl (eA ⟨w, Finset.mem_erase.mpr ⟨hwℓ, hwA⟩⟩) := fun {w} hwℓ hwA ↦ by
    have hwb : w ≠ b₀ := fun h ↦ Finset.disjoint_left.mp hdisj hwA (h ▸ hb₀)
    simp only [f, hwℓ, hwb, hwA, ↓reduceDIte]
  have hf_B : ∀ {w : W} (hwb : w ≠ b₀) (hwA : w ∉ A),
      f w = .inr (gR (eB ⟨w, Finset.mem_erase.mpr
        ⟨hwb, (mem_right_iff_not_mem_left hdisj hcov w).mpr hwA⟩⟩)).1 := fun {w} hwb hwA ↦ by
    have hwℓ : w ≠ ℓ₁ := fun h ↦ hwA (h ▸ hℓ₁_A)
    simp only [f, hwℓ, hwb, hwA, ↓reduceDIte]
  have hf_r₁ : ∀ {w : W}, f w = .inr r₁ → w = ℓ₁ := fun {w} hw ↦ by
    by_contra hwℓ; by_cases hwb : w = b₀
    · exact hr (Sum.inr.inj (hw.symm.trans (hwb ▸ hf_b)))
    · by_cases hwA : w ∈ A
      · rw [hf_A hwℓ hwA] at hw; simp at hw
      · exact (gR _).2.1 (Sum.inr.inj (hf_B hwb hwA ▸ hw))
  have hf_r₂ : ∀ {w : W}, f w = .inr r₂ → w = b₀ := fun {w} hw ↦ by
    by_contra hwb; by_cases hwℓ : w = ℓ₁
    · exact hr (Sum.inr.inj ((hwℓ ▸ hf_ℓ).symm.trans hw))
    · by_cases hwA : w ∈ A
      · rw [hf_A hwℓ hwA] at hw; simp at hw
      · exact (gR _).2.2 (Sum.inr.inj (hf_B hwb hwA ▸ hw))
  have hf_inj : Function.Injective f :=
    injective_of_two_special f hf_ℓ hf_b hf_r₁ hf_r₂ fun {x y} hxℓ hyℓ hxb hyb hxy ↦ by
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · rw [hf_A hxℓ hxA, hf_A hyℓ hyA, Sum.inl.injEq] at hxy
        exact congrArg Subtype.val (eA.injective hxy)
      · rw [hf_A hxℓ hxA, hf_B hyb hyA] at hxy; simp at hxy
      · rw [hf_B hxb hxA, hf_A hyℓ hyA] at hxy; simp at hxy
      · rw [hf_B hxb hxA, hf_B hyb hyA, Sum.inr.injEq] at hxy
        exact congrArg Subtype.val (eB.injective (gR.injective (Subtype.ext hxy)))
  have hadj_AB : ∀ {x y : W}, x ∈ A → y ∈ B → T.Adj x y →
      (completeBipartiteGraph (Fin k) α ⊔ SimpleGraph.edge (.inr r₁) (.inr r₂)).Adj
        (f x) (f y) := by
    intro x y hxA hyB hxy
    have hy_notA : y ∉ A := (mem_right_iff_not_mem_left hdisj hcov y).mp hyB
    by_cases hxℓ : x = ℓ₁
    · have hyb : y = b₀ := (adj_iff_eq_of_degree_eq_one hℓ₁_deg hadj_ℓ₁ y).mp (hxℓ ▸ hxy)
      rw [hxℓ, hyb, hf_ℓ, hf_b, sup_adj, edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Sum.inr_injective.ne hr⟩
    · obtain ⟨r, hfy⟩ : ∃ r : α, f y = .inr r :=
        if hyb : y = b₀ then ⟨r₂, hyb ▸ hf_b⟩ else ⟨_, hf_B hyb hy_notA⟩
      rw [hf_A hxℓ hxA, hfy, sup_adj]; exact Or.inl (by simp)
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩⟩
  have hside := adj_bipartition_iff hdisj hcov hA_ind hB_ind hxy
  by_cases hxA : x ∈ A
  · exact hadj_AB hxA ((mem_right_iff_not_mem_left hdisj hcov y).mpr (hside.mp hxA)) hxy
  · have hyA : y ∈ A := Classical.not_not.mp (mt hside.mpr hxA)
    exact (hadj_AB hyA ((mem_right_iff_not_mem_left hdisj hcov x).mpr hxA) hxy.symm).symm

private lemma isContained_sup_left_edge_of_cherry {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] {A B : Finset W} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) (hA_ind : T.IsIndepSet (A : Set W))
    (hB_ind : T.IsIndepSet (B : Set W)) {k : ℕ} (hA_card : A.card = k + 1)
    {b₀ : W} (hb₀ : b₀ ∈ B) (hdeg_b₀ : 3 ≤ T.degree b₀)
    (huniq : ∃! u : W, T.Adj b₀ u ∧ T.degree u ≠ 1)
    {α : Type*} (ι : Fin (A.card + B.card) ↪ α) {l₁ l₂ : Fin k} (hl : l₁ ≠ l₂) :
    T ⊑ completeBipartiteGraph (Fin k) α ⊔ SimpleGraph.edge (.inl l₁) (.inl l₂) := by
  obtain ⟨u₁, ⟨hadj_u₁, _⟩, huniq_u₁⟩ := huniq
  have hnb_sub := neighborFinset_subset_left_of_mem_right hdisj hcov hB_ind hb₀
  have hnb_card : 3 ≤ (T.neighborFinset b₀).card := T.card_neighborFinset_eq_degree b₀ ▸ hdeg_b₀
  have hu₁_nb : u₁ ∈ T.neighborFinset b₀ := (mem_neighborFinset T b₀ u₁).mpr hadj_u₁
  have hu₁_A : u₁ ∈ A := hnb_sub hu₁_nb
  let L_b : Finset W := (T.neighborFinset b₀).erase u₁
  have hLb_sub_A : L_b ⊆ A := (Finset.erase_subset _ _).trans hnb_sub
  have hLb_deg : ∀ w ∈ L_b, T.degree w = 1 := fun w hw ↦ Classical.not_not.mp fun hne1 ↦
    (Finset.mem_erase.mp hw).1
      (huniq_u₁ w ⟨(mem_neighborFinset T b₀ w).mp (Finset.mem_erase.mp hw).2, hne1⟩)
  let A_rem : Finset W := A \ T.neighborFinset b₀
  have hArem_le : A_rem.card + 2 ≤ k := by
    have hadd := Finset.card_sdiff_add_card_eq_card hnb_sub
    change A_rem.card + (T.neighborFinset b₀).card = A.card at hadd; omega
  obtain ⟨gL⟩ := exists_inj_avoid_two (Fin.castLEEmb hArem_le) l₁ l₂
  let eArem : A_rem ≃ Fin A_rem.card := A_rem.equivFin
  let R_set : Finset W := L_b ∪ B.erase b₀
  have hR_le : R_set.card ≤ A.card + B.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_le_card hLb_sub_A)
      (Finset.card_le_card (Finset.erase_subset _ _)))
  let gR : R_set ↪ α := R_set.equivFin.toEmbedding.trans ((Fin.castLEEmb hR_le).trans ι)
  have hu₁_ne_b₀ : u₁ ≠ b₀ := fun h ↦ Finset.disjoint_left.mp hdisj hu₁_A (h ▸ hb₀)
  have hmem_R : ∀ w : W, w ≠ b₀ → w ≠ u₁ → w ∉ A_rem → w ∈ R_set := fun w hwb hwu hwArem ↦
    if hwA : w ∈ A then Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu,
      Classical.not_not.mp fun hnot ↦ hwArem (Finset.mem_sdiff.mpr ⟨hwA, hnot⟩)⟩)
    else Finset.mem_union_right _
      (Finset.mem_erase.mpr ⟨hwb, (mem_right_iff_not_mem_left hdisj hcov w).mpr hwA⟩)
  let f : W → Fin k ⊕ α := fun w ↦
    if hwb : w = b₀ then .inl l₁
    else if hwu : w = u₁ then .inl l₂
    else if hwA : w ∈ A_rem then .inl (gL (eArem ⟨w, hwA⟩)).1
    else .inr (gR ⟨w, hmem_R w hwb hwu hwA⟩)
  have hf_b : f b₀ = .inl l₁ := by simp only [f, ↓reduceDIte]
  have hf_u : f u₁ = .inl l₂ := by simp only [f, hu₁_ne_b₀, ↓reduceDIte]
  have hf_Arem : ∀ {w : W} (hwA : w ∈ A_rem), f w = .inl (gL (eArem ⟨w, hwA⟩)).1 :=
    fun {w} hwA ↦ by
      have hwb : w ≠ b₀ := fun h ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hwA).1 (h ▸ hb₀)
      have hwu : w ≠ u₁ := fun h ↦ (Finset.mem_sdiff.mp hwA).2 (h ▸ hu₁_nb)
      simp only [f, hwb, hwu, hwA, ↓reduceDIte]
  have hf_R : ∀ {w : W} (hwb : w ≠ b₀) (hwu : w ≠ u₁) (hwA : w ∉ A_rem),
      f w = .inr (gR ⟨w, hmem_R w hwb hwu hwA⟩) := fun {w} hwb hwu hwA ↦ by
    simp only [f, hwb, hwu, hwA, ↓reduceDIte]
  have hf_l₁ : ∀ {w : W}, f w = .inl l₁ → w = b₀ := fun {w} hw ↦ by
    by_contra hwb; by_cases hwu : w = u₁
    · exact hl (Sum.inl.inj (hw.symm.trans (hwu ▸ hf_u)))
    · by_cases hwA : w ∈ A_rem
      · exact (gL _).2.1 (Sum.inl.inj (hf_Arem hwA ▸ hw))
      · rw [hf_R hwb hwu hwA] at hw; simp at hw
  have hf_l₂ : ∀ {w : W}, f w = .inl l₂ → w = u₁ := fun {w} hw ↦ by
    by_contra hwu; by_cases hwb : w = b₀
    · exact hl (Sum.inl.inj ((hwb ▸ hf_b).symm.trans hw))
    · by_cases hwA : w ∈ A_rem
      · exact (gL _).2.2 (Sum.inl.inj (hf_Arem hwA ▸ hw))
      · rw [hf_R hwb hwu hwA] at hw; simp at hw
  have hf_inj : Function.Injective f :=
    injective_of_two_special f hf_b hf_u hf_l₁ hf_l₂ fun {x y} hxb hyb hxu hyu hxy ↦ by
      by_cases hxA : x ∈ A_rem <;> by_cases hyA : y ∈ A_rem
      · rw [hf_Arem hxA, hf_Arem hyA, Sum.inl.injEq] at hxy
        exact congrArg Subtype.val (eArem.injective (gL.injective (Subtype.ext hxy)))
      · rw [hf_Arem hxA, hf_R hyb hyu hyA] at hxy; simp at hxy
      · rw [hf_R hxb hxu hxA, hf_Arem hyA] at hxy; simp at hxy
      · rw [hf_R hxb hxu hxA, hf_R hyb hyu hyA, Sum.inr.injEq] at hxy
        exact congrArg Subtype.val (gR.injective hxy)
  have hadj_AB : ∀ {x y : W}, x ∈ A → y ∈ B → T.Adj x y →
      (completeBipartiteGraph (Fin k) α ⊔ SimpleGraph.edge (.inl l₁) (.inl l₂)).Adj
        (f x) (f y) := by
    intro x y hxA hyB hxy
    have hxb : x ≠ b₀ := fun h ↦ Finset.disjoint_left.mp hdisj hxA (h ▸ hb₀)
    have hyu : y ≠ u₁ := fun h ↦ Finset.disjoint_left.mp hdisj hu₁_A (h ▸ hyB)
    have hy_notArem : y ∉ A_rem := fun h ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h).1 hyB
    by_cases hyb : y = b₀
    · have hx_nb : x ∈ T.neighborFinset b₀ := (mem_neighborFinset T b₀ x).mpr (hyb ▸ hxy.symm)
      by_cases hxu : x = u₁
      · rw [hxu, hyb, hf_u, hf_b, sup_adj, edge_adj]
        exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Sum.inl_injective.ne hl.symm⟩
      · have hx_notArem : x ∉ A_rem := fun h ↦ (Finset.mem_sdiff.mp h).2 hx_nb
        rw [hf_R hxb hxu hx_notArem, hyb, hf_b, sup_adj]; exact Or.inl (by simp)
    · have hfy := hf_R hyb hyu hy_notArem
      have hx_not_Lb : x ∉ L_b := fun hxLb ↦
        hyb ((adj_iff_eq_of_degree_eq_one (hLb_deg x hxLb)
          ((mem_neighborFinset T b₀ x).mp (Finset.mem_erase.mp hxLb).2) y).mp hxy)
      obtain ⟨l, hfx⟩ : ∃ l : Fin k, f x = .inl l :=
        if hxu : x = u₁ then ⟨l₂, hxu ▸ hf_u⟩
        else ⟨_, hf_Arem (Finset.mem_sdiff.mpr ⟨hxA, fun hx_nb ↦
          hx_not_Lb (Finset.mem_erase.mpr ⟨hxu, hx_nb⟩)⟩)⟩
      rw [hfx, hfy, sup_adj]; exact Or.inl (by simp)
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩⟩
  have hside := adj_bipartition_iff hdisj hcov hA_ind hB_ind hxy
  by_cases hxA : x ∈ A
  · exact hadj_AB hxA ((mem_right_iff_not_mem_left hdisj hcov y).mpr (hside.mp hxA)) hxy
  · have hyA : y ∈ A := Classical.not_not.mp (mt hside.mpr hxA)
    exact (hadj_AB hyA ((mem_right_iff_not_mem_left hdisj hcov x).mpr hxA) hxy.symm).symm

/-- If a connected graph `T` has proper 2-coloring `W = A ⊔ B` with `k + 1 = A.card ≤ B.card` and
`b₀ ∈ B` of degree `≥ 3` with a unique non-leaf neighbor, then `completeBipartiteGraph (Fin k) α`
is `{toFinGraphSigma T}`-saturated whenever `α` has at least `A.card + B.card` vertices. -/
theorem familySaturated_completeBipartite_of_cherry_in_larger_part {W : Type*} [Fintype W]
    [DecidableEq W] {T : SimpleGraph W} [DecidableRel T.Adj] (hconn : T.Connected)
    {A B : Finset W} (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hA_ind : T.IsIndepSet (A : Set W)) (hB_ind : T.IsIndepSet (B : Set W))
    {k : ℕ} (hA_card : A.card = k + 1) (hAB : A.card ≤ B.card)
    {b₀ : W} (hb₀ : b₀ ∈ B) (hdeg_b₀ : 3 ≤ T.degree b₀)
    (huniq : ∃! u : W, T.Adj b₀ u ∧ T.degree u ≠ 1)
    {α : Type*} (ι : Fin (A.card + B.card) ↪ α) :
    IsFamilySaturated {toFinGraphSigma T} (completeBipartiteGraph (Fin k) α) := by
  refine ⟨(familyFree_singleton_toFinGraphSigma T _).mpr
    (free_completeBipartite_of_bipartition hconn hdisj hcov hA_ind hB_ind hA_card hAB α),
    fun u v huv hnot_adj hfree ↦ ?_⟩
  rw [familyFree_singleton_toFinGraphSigma] at hfree
  rcases u with l₁ | r₁ <;> rcases v with l₂ | r₂
  · exact hfree (isContained_sup_left_edge_of_cherry hdisj hcov hA_ind hB_ind hA_card hb₀ hdeg_b₀
      huniq ι (fun h ↦ huv (congrArg Sum.inl h)))
  · exact hnot_adj (by simp)
  · exact hnot_adj (by simp)
  · exact hfree (isContained_sup_right_edge_of_cherry hdisj hcov hA_ind hB_ind hA_card hb₀ hdeg_b₀
      huniq ι (fun h ↦ huv (congrArg Sum.inr h)))

/-- `K_{k, ∞}` is `{toFinGraphSigma T}`-saturated (`main2.tex`, line 147). -/
theorem familySaturated_completeBipartite_nat_of_cherry_in_larger_part {W : Type*} [Fintype W]
    [DecidableEq W] {T : SimpleGraph W} [DecidableRel T.Adj] (hconn : T.Connected)
    {A B : Finset W} (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hA_ind : T.IsIndepSet (A : Set W)) (hB_ind : T.IsIndepSet (B : Set W))
    {k : ℕ} (hA_card : A.card = k + 1) (hAB : A.card ≤ B.card)
    {b₀ : W} (hb₀ : b₀ ∈ B) (hdeg_b₀ : 3 ≤ T.degree b₀)
    (huniq : ∃! u : W, T.Adj b₀ u ∧ T.degree u ≠ 1) :
    IsFamilySaturated {toFinGraphSigma T} (completeBipartiteGraph (Fin k) ℕ) :=
  familySaturated_completeBipartite_of_cherry_in_larger_part hconn hdisj hcov hA_ind hB_ind
    hA_card hAB hb₀ hdeg_b₀ huniq Fin.valEmbedding

private lemma isGraphInEXContains_self_of_familySaturated {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H₀ : SimpleGraph V}
    (hsat : IsFamilySaturated ℱ H₀) : IsGraphInEXContains H₀ ℱ H₀ := by
  classical
  rw [isGraphInEXContains_isExtremal_iff]
  refine ⟨⟨IsContained.rfl, hsat.1⟩, fun K _ ⟨⟨f⟩, hK_free⟩ ↦ ?_⟩
  let e : V ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
  let K' : SimpleGraph V := K.comap e
  let ψ : K' ≃g K := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hK'_free : FamilyFree ℱ K' := ψ.familyFree_iff.mpr hK_free
  have hsub : K' ≤ H₀ := fun u v huv ↦ by
    by_contra hnot
    have hedg : SimpleGraph.edge u v ≤ K' := fun a b hab ↦ by
      rw [edge_adj] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    exact hsat.not_familyFree_sup_edge (K'.ne_of_adj huv) hnot
      (hK'_free.of_le (sup_le (fun a b hab ↦ f.toHom.map_adj hab) hedg))
  rw [← ψ.card_edgeFinset_eq]
  exact Finset.card_le_card (edgeFinset_mono hsub)

/-- Eventually `K_{k, n - k} ∈ EX^{K_{k, n - k}}(n, {toFinGraphSigma T})` when `T` has a cherry in
its larger color class `B`. -/
theorem eventually_isGraphInEXContains_completeBipartite_of_cherry {W : Type*} [Fintype W]
    [DecidableEq W] {T : SimpleGraph W} [DecidableRel T.Adj] (hconn : T.Connected)
    {A B : Finset W} (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hA_ind : T.IsIndepSet (A : Set W)) (hB_ind : T.IsIndepSet (B : Set W))
    {k : ℕ} (hA_card : A.card = k + 1) (hAB : A.card ≤ B.card)
    {b₀ : W} (hb₀ : b₀ ∈ B) (hdeg_b₀ : 3 ≤ T.degree b₀)
    (huniq : ∃! u : W, T.Adj b₀ u ∧ T.degree u ≠ 1) :
    ∀ᶠ n in Filter.atTop, IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (n - k))) {toFinGraphSigma T}
      (completeBipartiteGraph (Fin k) (Fin (n - k))) := by
  refine Filter.eventually_atTop.mpr ⟨k + (A.card + B.card), fun n hn ↦ ?_⟩
  apply isGraphInEXContains_self_of_familySaturated
  exact familySaturated_completeBipartite_of_cherry_in_larger_part hconn hdisj hcov hA_ind hB_ind
    hA_card hAB hb₀ hdeg_b₀ huniq (Fin.castLEEmb (by omega))

/-! ### 3. "Almost All Trees" Theorem and Double-Cherry-Edge Bridge -/

/-- **"Almost all trees" spectral extremal theorem (`main2.tex`, line 147)**: if `T` is a tree with
proper 2-coloring `W = A ⊔ B` (`k + 1 = A.card ≤ B.card`) and `b₀ ∈ B` has `T.degree b₀ ≥ 3` with
exactly one non-leaf neighbor, then eventually `SPEX(n, T) = K_{k, n - k}`. -/
theorem spex_tree_of_cherry_in_larger_part {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) {A B : Finset W}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hA_ind : T.IsIndepSet (A : Set W)) (hB_ind : T.IsIndepSet (B : Set W))
    {k : ℕ} (hA_card : A.card = k + 1) (hAB : A.card ≤ B.card)
    {b₀ : W} (hb₀ : b₀ ∈ B) (hdeg_b₀ : 3 ≤ T.degree b₀)
    (huniq : ∃! u : W, T.Adj b₀ u ∧ T.degree u ≠ 1) :
    ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n {toFinGraphSigma T} ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (n - k))) := by
  have hnb_sub := neighborFinset_subset_left_of_mem_right hdisj hcov hB_ind hb₀
  have hA3 : 3 ≤ A.card :=
    (T.card_neighborFinset_eq_degree b₀ ▸ hdeg_b₀).trans (Finset.card_le_card hnb_sub)
  exact spexFamily_case_a (by omega : 1 ≤ k) (exFamily_isAcyclic_isBigO hT.isAcyclic)
    (not_familyFree_completeBipartite_succ_of_bipartition hdisj hcov hA_ind hB_ind hA_card)
    (eventually_isGraphInEXContains_completeBipartite_of_cherry hT.connected hdisj hcov
      hA_ind hB_ind hA_card hAB hb₀ hdeg_b₀ huniq)

/-- Event `A_{ij}` from `main2.tex`, line 559: `i` and `j` are adjacent in `T`, `i` has a neighbor
`u ≠ j` adjacent precisely to `i` and two leaves of `T`, and `j` has a neighbor `v ≠ i` adjacent
precisely to `j` and two leaves of `T`. -/
def DoubleCherryEdge {W : Type*} (T : SimpleGraph W) (i j : W) : Prop :=
  T.Adj i j ∧
    (∃ u ≠ j, ∃ l₁ l₂ : W, l₁ ≠ l₂ ∧
      (T.neighborSet l₁).ncard = 1 ∧ (T.neighborSet l₂).ncard = 1 ∧
      T.neighborSet u = {i, l₁, l₂}) ∧
    (∃ v ≠ i, ∃ l₃ l₄ : W, l₃ ≠ l₄ ∧
      (T.neighborSet l₃).ncard = 1 ∧ (T.neighborSet l₄).ncard = 1 ∧
      T.neighborSet v = {j, l₃, l₄})

theorem doubleCherryEdge_def {W : Type*} (T : SimpleGraph W) (i j : W) :
    DoubleCherryEdge T i j = (T.Adj i j ∧
      (∃ u ≠ j, ∃ l₁ l₂ : W, l₁ ≠ l₂ ∧
        (T.neighborSet l₁).ncard = 1 ∧ (T.neighborSet l₂).ncard = 1 ∧
        T.neighborSet u = {i, l₁, l₂}) ∧
      (∃ v ≠ i, ∃ l₃ l₄ : W, l₃ ≠ l₄ ∧
        (T.neighborSet l₃).ncard = 1 ∧ (T.neighborSet l₄).ncard = 1 ∧
        T.neighborSet v = {j, l₃, l₄})) := by rfl

/-- Symmetry of `DoubleCherryEdge`. -/
theorem DoubleCherryEdge.symm {W : Type*} {T : SimpleGraph W} {i j : W}
    (h : DoubleCherryEdge T i j) : DoubleCherryEdge T j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private lemma cherry_degree_props {W : Type*} [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]
    {x y u l₁ l₂ : W} (hxy : T.Adj x y) (huy : u ≠ y) (hl12 : l₁ ≠ l₂)
    (hl1 : (T.neighborSet l₁).ncard = 1) (hl2 : (T.neighborSet l₂).ncard = 1)
    (hnu : T.neighborSet u = {x, l₁, l₂}) :
    2 ≤ T.degree x ∧ T.degree u = 3 ∧ T.degree l₁ = 1 ∧ T.degree l₂ = 1 ∧
      T.Adj u x ∧ T.Adj u l₁ ∧ T.Adj u l₂ ∧
      (∃! w : W, T.Adj u w ∧ T.degree w ≠ 1) := by
  classical
  have hnc_eq : ∀ z : W, (T.neighborSet z).ncard = T.degree z := fun z ↦ by
    have h := Set.ncard_coe_finset (T.neighborFinset z)
    rwa [T.coe_neighborFinset, T.card_neighborFinset_eq_degree] at h
  have hd1 : T.degree l₁ = 1 := hnc_eq l₁ ▸ hl1
  have hd2 : T.degree l₂ = 1 := hnc_eq l₂ ▸ hl2
  have hux : T.Adj u x := by rw [← mem_neighborSet, hnu]; simp
  have hul1 : T.Adj u l₁ := by rw [← mem_neighborSet, hnu]; simp
  have hul2 : T.Adj u l₂ := by rw [← mem_neighborSet, hnu]; simp
  have hdx : 2 ≤ T.degree x := by
    rw [← T.card_neighborFinset_eq_degree]
    have hsub : ({u, y} : Finset W) ⊆ T.neighborFinset x := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact (mem_neighborFinset T x z).mpr hux.symm
      · exact Finset.mem_singleton.mp hzy ▸ (mem_neighborFinset T x y).mpr hxy
    exact Finset.card_pair huy ▸ Finset.card_le_card hsub
  have hxl1 : x ≠ l₁ := fun h ↦ by subst h; omega
  have hxl2 : x ≠ l₂ := fun h ↦ by subst h; omega
  have hdu : T.degree u = 3 := by
    rw [← hnc_eq, hnu, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · exact Set.notMem_singleton_iff.mpr hl12
    · simp [hxl1, hxl2]
  refine ⟨hdx, hdu, hd1, hd2, hux, hul1, hul2, x, ⟨hux, by omega⟩, fun w ⟨huw, hdw⟩ ↦ ?_⟩
  rcases (hnu ▸ huw : w ∈ ({x, l₁, l₂} : Set W)) with rfl | rfl | rfl
  · rfl
  · exact (hdw hd1).elim
  · exact (hdw hd2).elim

/-- If `DoubleCherryEdge T i j` holds in a finite tree `T`, then `T` satisfies
`spex_tree_of_cherry_in_larger_part` for some `k ≥ 3` (`main2.tex`, line 559). -/
theorem spex_tree_of_double_cherry_edge {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {i j : W} (hA : DoubleCherryEdge T i j) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n {toFinGraphSigma T} ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (n - k))) := by
  classical
  obtain ⟨A, B, hdisj, hcov, hA_ind, hB_ind, hAB⟩ := exists_bipartition_of_isTree hT
  have hmain : ∀ {x y : W}, x ∈ A → DoubleCherryEdge T x y →
      ∃ k : ℕ, 3 ≤ k ∧ ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Fin n),
        G ∈ SPEXFamily n {toFinGraphSigma T} ↔
          Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (n - k))) := by
    intro x y hxA ⟨hxy, ⟨u, huy, l₁, l₂, hl12, hl1, hl2, hnu⟩,
      ⟨v, hvx, l₃, l₄, hl34, hl3, hl4, hnv⟩⟩
    obtain ⟨hdx, hdu, hd1, hd2, hux, hul1, hul2, huniq_u⟩ :=
      cherry_degree_props hxy huy hl12 hl1 hl2 hnu
    obtain ⟨_, hdv, hd3, hd4, hvy, _, _, _⟩ :=
      cherry_degree_props hxy.symm hvx hl34 hl3 hl4 hnv
    have hyB : y ∈ B := (mem_right_iff_not_mem_left hdisj hcov y).mpr
      ((adj_bipartition_iff hdisj hcov hA_ind hB_ind hxy).mp hxA)
    have hu_notA : u ∉ A := (adj_bipartition_iff hdisj hcov hA_ind hB_ind hux.symm).mp hxA
    have huB : u ∈ B := (mem_right_iff_not_mem_left hdisj hcov u).mpr hu_notA
    have hl1A : l₁ ∈ A := Classical.not_not.mp
      (mt (adj_bipartition_iff hdisj hcov hA_ind hB_ind hul1).mpr hu_notA)
    have hl2A : l₂ ∈ A := Classical.not_not.mp
      (mt (adj_bipartition_iff hdisj hcov hA_ind hB_ind hul2).mpr hu_notA)
    have hy_notA : y ∉ A := (mem_right_iff_not_mem_left hdisj hcov y).mp hyB
    have hvA : v ∈ A := Classical.not_not.mp
      (mt (adj_bipartition_iff hdisj hcov hA_ind hB_ind hvy.symm).mpr hy_notA)
    have hxv : x ≠ v := fun h ↦ by
      subst h
      rcases (hnv ▸ hux.symm : u ∈ ({y, l₃, l₄} : Set W)) with rfl | rfl | rfl
      · exact huy rfl
      · omega
      · omega
    have hcard4 : 4 ≤ A.card := by
      have hsub : ({x, v, l₁, l₂} : Finset W) ⊆ A := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hc : ({x, v, l₁, l₂} : Finset W).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hl12]
        · simp [show v ≠ l₁ by intro h; subst h; omega, show v ≠ l₂ by intro h; subst h; omega]
        · simp [hxv, show x ≠ l₁ by intro h; subst h; omega, show x ≠ l₂ by intro h; subst h; omega]
      exact hc ▸ Finset.card_le_card hsub
    have hk_eq : A.card = A.card - 1 + 1 := (Nat.sub_add_cancel (by linarith)).symm
    have hk_ge : 3 ≤ A.card - 1 := Nat.le_sub_one_of_lt hcard4
    exact ⟨A.card - 1, hk_ge,
      spex_tree_of_cherry_in_larger_part hT hdisj hcov hA_ind hB_ind hk_eq hAB huB
        (by omega) huniq_u⟩
  by_cases hiA : i ∈ A
  · exact hmain hiA hA
  · have hjA : j ∈ A := Classical.not_not.mp
      (mt (adj_bipartition_iff hdisj hcov hA_ind hB_ind hA.1).mpr hiA)
    exact hmain hjA hA.symm

/-! ### 4. Concrete `Fin 6` Witness (`D_{2,2}`) and Lemma 2.18 (`\label{tree completion}`) -/

private def d22AdjB (u v : Fin 6) : Bool :=
  (u == 3 && (v == 0 || v == 1 || v == 2)) ||
    (v == 3 && (u == 0 || u == 1 || u == 2)) ||
    (u == 2 && (v == 4 || v == 5)) ||
    (v == 2 && (u == 4 || u == 5))

private def d22Graph : SimpleGraph (Fin 6) where
  Adj u v := d22AdjB u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private instance instDecidableRelD22GraphAdj : DecidableRel d22Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (d22AdjB u v = true))

/-- Concrete `Fin 6` double-star (`D_{2,2}`) non-vacuity witness for
`spex_tree_of_cherry_in_larger_part`: there exists a tree `T : SimpleGraph (Fin 6)` satisfying all
hypotheses jointly with `k = 2` and `SPEX(n, T) = K_{2, n - 2}` eventually. -/
theorem exists_tree_fin6_spex_completeBipartite :
    ∃ T : SimpleGraph (Fin 6), T.IsTree ∧
      ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Fin n),
        G ∈ SPEXFamily n {toFinGraphSigma T} ↔
          Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin (n - 2))) := by
  have hreach2 : ∀ v : Fin 6, d22Graph.Reachable 2 v := fun v ↦ by
    fin_cases v
    · exact (Adj.reachable (by decide : d22Graph.Adj 2 3)).trans
        (Adj.reachable (by decide : d22Graph.Adj 3 0))
    · exact (Adj.reachable (by decide : d22Graph.Adj 2 3)).trans
        (Adj.reachable (by decide : d22Graph.Adj 3 1))
    · exact Reachable.refl 2
    · exact Adj.reachable (by decide : d22Graph.Adj 2 3)
    · exact Adj.reachable (by decide : d22Graph.Adj 2 4)
    · exact Adj.reachable (by decide : d22Graph.Adj 2 5)
  have hconn : d22Graph.Connected := Connected.mk fun u v ↦ (hreach2 u).symm.trans (hreach2 v)
  have hedg : d22Graph.edgeFinset.card = 5 := by decide
  have hnc : Nat.card d22Graph.edgeSet = 5 := by
    rw [Nat.card_coe_set_eq]
    have h := Set.ncard_coe_finset d22Graph.edgeFinset
    rwa [d22Graph.coe_edgeFinset, hedg] at h
  have hT : d22Graph.IsTree :=
    isTree_iff_connected_and_card.mpr ⟨hconn, by rw [hnc, Nat.card_fin]⟩
  let A : Finset (Fin 6) := {0, 1, 2}
  let B : Finset (Fin 6) := {3, 4, 5}
  have hA_ind : d22Graph.IsIndepSet (A : Set (Fin 6)) := by
    intro x hx y hy _ hadj
    change x ∈ A at hx; change y ∈ A at hy
    fin_cases x <;> fin_cases y <;> revert hx hy hadj <;> decide
  have hB_ind : d22Graph.IsIndepSet (B : Set (Fin 6)) := by
    intro x hx y hy _ hadj
    change x ∈ B at hx; change y ∈ B at hy
    fin_cases x <;> fin_cases y <;> revert hx hy hadj <;> decide
  have hdeg3 : 3 ≤ d22Graph.degree 3 := by decide
  have huniq : ∃! u : Fin 6, d22Graph.Adj 3 u ∧ d22Graph.degree u ≠ 1 := by
    refine ⟨2, ⟨by decide, by decide⟩, fun u ⟨hadj, hdeg⟩ ↦ ?_⟩
    fin_cases u <;> revert hadj hdeg <;> decide
  exact ⟨d22Graph, hT, spex_tree_of_cherry_in_larger_part hT (by decide : Disjoint A B)
    (by decide : A ∪ B = Finset.univ) hA_ind hB_ind (by decide : A.card = 2 + 1)
    (by decide : A.card ≤ B.card) (by decide : (3 : Fin 6) ∈ B) hdeg3 huniq⟩

/-- **Lemma 2.18(a) (`\label{tree completion}`, `main2.tex` line 565)**: for `3 ≤ m` and `i ≠ j` in
`Fin m`, `N_m(ij) = 2 * m ^ (m - 3)`. -/
theorem tree_completion_single {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    {T : SimpleGraph (Fin m) | T.IsTree ∧ T.Adj i j}.ncard = 2 * m ^ (m - 3) := by
  simpa [Nat.card_fin] using ncard_setOf_isTree_adj (by simpa [Nat.card_fin] using hm) hij

/-- **Lemma 2.18(b) (`\label{tree completion}`, `main2.tex` line 566)**: for `4 ≤ m` and pairwise
distinct `i, j, k : Fin m`, `N_m(ij, ik) = 3 * m ^ (m - 4)`. -/
theorem tree_completion_share {m : ℕ} (hm : 4 ≤ m) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {T : SimpleGraph (Fin m) | T.IsTree ∧ T.Adj i j ∧ T.Adj i k}.ncard = 3 * m ^ (m - 4) := by
  simpa [Nat.card_fin] using
    ncard_setOf_isTree_adj_adj_share (by simpa [Nat.card_fin] using hm) hij hik hjk

/-- **Lemma 2.18(c) (`\label{tree completion}`, `main2.tex` line 567)**: for pairwise distinct
`i, j, k, ℓ : Fin m`, `N_m(ij, kℓ) = 4 * m ^ (m - 4)`. -/
theorem tree_completion_disjoint {m : ℕ} {i j k ℓ : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hiℓ : i ≠ ℓ)
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ) :
    {T : SimpleGraph (Fin m) | T.IsTree ∧ T.Adj i j ∧ T.Adj k ℓ}.ncard = 4 * m ^ (m - 4) := by
  simpa [Nat.card_fin] using ncard_setOf_isTree_adj_adj_disjoint hij hik hiℓ hjk hjℓ hkℓ

/-- **Lemma 2.18 (`\label{tree completion}`, `main2.tex` lines 563–569)**: for any pairwise
distinct `i, j, k, ℓ : Fin m`, `(a) N_m(ij) = 2 * m ^ (m - 3)`,
`(b) N_m(ij, ik) = 3 * m ^ (m - 4)`, and `(c) N_m(ij, kℓ) = 4 * m ^ (m - 4)`. -/
theorem tree_completion_counts {m : ℕ} {i j k ℓ : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hiℓ : i ≠ ℓ)
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ) :
    {T : SimpleGraph (Fin m) | T.IsTree ∧ T.Adj i j}.ncard = 2 * m ^ (m - 3) ∧
      {T : SimpleGraph (Fin m) | T.IsTree ∧ T.Adj i j ∧ T.Adj i k}.ncard = 3 * m ^ (m - 4) ∧
      {T : SimpleGraph (Fin m) | T.IsTree ∧ T.Adj i j ∧ T.Adj k ℓ}.ncard = 4 * m ^ (m - 4) := by
  have hm4 : 4 ≤ m := by
    have hsub : ({i, j, k, ℓ} : Finset (Fin m)).card ≤ Fintype.card (Fin m) :=
      Finset.card_le_univ _
    have hc : ({i, j, k, ℓ} : Finset (Fin m)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hkℓ]
      · simp [hjk, hjℓ]
      · simp [hij, hik, hiℓ]
    rw [hc, Fintype.card_fin] at hsub
    exact hsub
  exact ⟨tree_completion_single (by omega) hij, tree_completion_share hm4 hij hik hjk,
    tree_completion_disjoint hij hik hiℓ hjk hjℓ hkℓ⟩

end Papers.arxiv_2401_07266
