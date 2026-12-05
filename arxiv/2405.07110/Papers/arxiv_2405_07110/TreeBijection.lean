module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Chauve, Caroline Colijn, Louxin
   Zhang, "A Vector Representation for Phylogenetic Trees", arXiv:2405.07110 (v1),
   https://arxiv.org/abs/2405.07110. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2405_07110.PhylogeneticTree
public import Papers.arxiv_2405_07110.TreeDecoding
public import Papers.arxiv_2405_07110.TreeRepresentation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Tree Encoding Validity and Bijection Theorem

This module formalizes Theorem 1 and Appendix Section 2
(`appendix.tex`) of Chauve, Colijn, and Zhang, *A Vector Representation for Phylogenetic Trees*
(`arXiv:2405.07110v1`), under standard Lean axioms:

1. **Tree Encoding validity**: `isTreeRepresentation_encodeVec` and
   `PhylogeneticTree.encode : PhylogeneticTree n → TreeRepresentation n`.
2. **Bijection (`Theorem 1`)**: `encode_decode`,
   `decode_encode_iso`, `encode_eq_iff_iso`, and
   `phylogeneticTreeQuotEquiv : Quotient (PhylogeneticTree.isoSetoid n) ≃ TreeRepresentation n`.

## Source correspondence

- `results.tex`:
  - `\label{thm:representation}`: `PhylogeneticTree.encode`, `encode_decode`,
    `decode_encode_iso`, `encode_eq_iff_iso`, `phylogeneticTreeQuotEquiv`.
- `appendix.tex` (Appendix Section 2):
  - Identity verification for phylogenetic trees: `encode_eq_iff_iso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

/-! ### 3. Tree Encoding Validity and Bijection Theorem (`Theorem 1`) -/

section EncodingAndBijection

private theorem minTaxon_leaf_of_lt {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : u.val < n) : T.minTaxon u = u.val + 1 :=
  (congrArg T.minTaxon (Fin.ext rfl : u = ⟨(⟨u.val, hu⟩ : Fin n).val, by omega⟩)).trans
    (T.minTaxon_leaf ⟨u.val, hu⟩)

private theorem nodeAtPos_secondIdx_eq {n : ℕ} (v : TreeRepresentation n) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) : nodeAtPos v (secondIdx v.1 x) = ⟨x - 1, by omega⟩ := by
  have hj := v.secondIdx_lt_length' hx1 hxn
  have hc : 2 ≤ v.1.count x := by rw [v.count_eq_two hx1 hxn]
  ext; rw [nodeAtPos_of_second v hj (by rw [v.length_eq]; exact hj)
    (by rw [occAt_secondIdx hc]; omega), getElem_secondIdx hc]

private theorem nodeAtPos_firstIdx_eq {n : ℕ} (v : TreeRepresentation n) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) : nodeAtPos v (firstIdx v.1 x) = ⟨n + x - 1, by omega⟩ := by
  have hj := v.firstIdx_lt_length' hx1 hxn; have hm := (v.mem_iff).mpr ⟨hx1, hxn⟩
  ext; rw [nodeAtPos_of_first v hj (by rw [v.length_eq]; exact hj) (occAt_firstIdx hm),
    getElem_firstIdx hm]

private theorem disjoint_clade_absurd {n : ℕ} (T : PhylogeneticTree n) {u w : Fin (2 * n)}
    (hdisj : Disjoint (T.clade u) (T.clade w)) {i : ℕ}
    (hu : i ∈ (T.clade u).image (fun x : Fin n ↦ x.val + 1))
    (hw : i ∈ (T.clade w).image (fun x : Fin n ↦ x.val + 1)) : False := by
  obtain ⟨l₁, hl₁, hv₁⟩ := Finset.mem_image.mp hu; obtain ⟨l₂, hl₂, hv₂⟩ := Finset.mem_image.mp hw
  have : l₁ = l₂ := Fin.ext (by omega); subst this; exact Finset.disjoint_left.mp hdisj hl₁ hl₂

private theorem nodup_dropLast_last_ne {α : Type*} {l : List α} (hnd : l.Nodup) (hne : l ≠ [])
    {w : α} (hw : w ∈ l.dropLast) : w ≠ l.getLast hne := by
  intro heq; rw [← List.dropLast_append_getLast hne, List.nodup_append] at hnd
  exact hnd.2.2 w hw _ (List.mem_singleton.mpr heq) rfl

private theorem ancestor_chain {n : ℕ} (T : PhylogeneticTree n) {u w v : Fin (2 * n)}
    (huv : T.IsAncestor u v) (hwv : T.IsAncestor w v) : T.IsAncestor u w ∨ T.IsAncestor w u := by
  induction huv with
  | refl => exact Or.inr hwv
  | @parent y hy huy ih => cases hwv with
    | refl => exact Or.inl (PhylogeneticTree.IsAncestor.parent hy huy)
    | @parent _ _ hwy => exact ih hwy

private theorem exists_child_isAncestor {n : ℕ} (T : PhylogeneticTree n) {u v : Fin (2 * n)}
    (hne : u ≠ v) (huv : T.IsAncestor u v) : ∃ c ∈ T.children u, T.IsAncestor c v := by
  induction huv with
  | refl => exact absurd rfl hne
  | @parent y hy huy ih =>
    by_cases huy_eq : u = T.parent y
    · subst huy_eq; exact ⟨y, (T.mem_children_iff).mpr ⟨hy, rfl⟩, PhylogeneticTree.IsAncestor.refl⟩
    · obtain ⟨c, hc, hcy⟩ := ih huy_eq; exact ⟨c, hc, PhylogeneticTree.IsAncestor.parent hy hcy⟩

private theorem clade_disjoint_of_ne_children {n : ℕ} (T : PhylogeneticTree n)
    {u c₁ c₂ : Fin (2 * n)} (hc₁ : c₁ ∈ T.children u) (hc₂ : c₂ ∈ T.children u)
    (hne : c₁ ≠ c₂) : Disjoint (T.clade c₁) (T.clade c₂) := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  rw [PhylogeneticTree.mem_clade_iff] at hi₁ hi₂; rw [PhylogeneticTree.mem_children_iff] at hc₁ hc₂
  have hlt₁ := T.depth_parent_lt c₁ hc₁.1; rw [hc₁.2] at hlt₁
  have hlt₂ := T.depth_parent_lt c₂ hc₂.1; rw [hc₂.2] at hlt₂
  rcases ancestor_chain T hi₁ hi₂ with h12 | h21
  · cases h12 with
    | refl => exact hne rfl
    | @parent _ _ hanc => have hd := T.isAncestor_depth_le hanc; rw [hc₂.2] at hd; omega
  · cases h21 with
    | refl => exact hne rfl
    | @parent _ _ hanc => have hd := T.isAncestor_depth_le hanc; rw [hc₁.2] at hd; omega

private theorem clade_eq_biUnion_children {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : n ≤ u.val) : T.clade u = (T.children u).biUnion T.clade := by
  ext i; simp only [PhylogeneticTree.mem_clade_iff, Finset.mem_biUnion]; refine ⟨?_, ?_⟩
  · intro hi; exact exists_child_isAncestor T
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hi
  · rintro ⟨c, hc, hic⟩; rw [PhylogeneticTree.mem_children_iff] at hc
    have hp := T.isAncestor_parent_of_ne_root hc.1; rw [hc.2] at hp; exact T.isAncestor_trans hp hic

private theorem minTaxon_mem_clade_image {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) :
    T.minTaxon u ∈ (T.clade u).image (fun i : Fin n ↦ i.val + 1) :=
  Finset.mem_image_of_mem _ (Finset.min'_mem _ (T.clade_nonempty u))

private theorem minTaxon_le_of_mem_clade {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    {i : Fin n} (hi : i ∈ T.clade u) : T.minTaxon u ≤ i.val + 1 :=
  Nat.succ_le_succ (Finset.min'_le _ _ hi)

private theorem minTaxon_le_of_isAncestor {n : ℕ} (T : PhylogeneticTree n) {u v : Fin (2 * n)}
    (huv : T.IsAncestor u v) : T.minTaxon u ≤ T.minTaxon v := minTaxon_le_of_mem_clade T
    (T.clade_subset_of_isAncestor huv (Finset.min'_mem _ (T.clade_nonempty v)))

private theorem minTaxon_inj_of_disjoint {n : ℕ} (T : PhylogeneticTree n) {u w : Fin (2 * n)}
    (hdisj : Disjoint (T.clade u) (T.clade w)) : T.minTaxon u ≠ T.minTaxon w := fun heq ↦
  disjoint_clade_absurd T hdisj (minTaxon_mem_clade_image T u) (heq ▸ minTaxon_mem_clade_image T w)

private theorem root_child_unique {n : ℕ} (T : PhylogeneticTree n) :
    ∃ c_r, T.children T.root = {c_r} ∧ T.minTaxon c_r = 1 ∧
      T.minTaxon T.root = 1 ∧ T.nodeLabel T.root = 1 := by
  obtain ⟨c_r, hc_r, huniq⟩ := T.root_outdeg_one; have hpos := T.pos_of_nonempty
  have hch : T.children T.root = {c_r} := by
    ext c; simp only [PhylogeneticTree.mem_children_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ huniq c h, fun h ↦ h ▸ hc_r⟩
  have hcl_r : T.clade T.root = Finset.univ := by
    ext i; simp [PhylogeneticTree.mem_clade_iff, T.root_isAncestor]
  have hcl_c : T.clade c_r = Finset.univ := by
    have h1 := clade_eq_biUnion_children T T.root_nonleaf
    rw [hcl_r, hch, Finset.singleton_biUnion] at h1; exact h1.symm
  have hmin_r : T.minTaxon T.root = 1 := by
    have hle := minTaxon_le_of_mem_clade T (hcl_r ▸ Finset.mem_univ (⟨0, hpos⟩ : Fin n))
    dsimp at hle; have := T.one_le_minTaxon T.root; omega
  have hmin_c : T.minTaxon c_r = 1 := by
    have hle := minTaxon_le_of_mem_clade T (hcl_c ▸ Finset.mem_univ (⟨0, hpos⟩ : Fin n))
    dsimp at hle; have := T.one_le_minTaxon c_r; omega
  have hlbl : T.nodeLabel T.root = 1 := by
    dsimp [PhylogeneticTree.nodeLabel_def]; split_ifs with h
    · simp [hch, hmin_c]
    · exact absurd ⟨c_r, by simp [hch]⟩ h
  exact ⟨c_r, hch, hmin_c, hmin_r, hlbl⟩

private theorem internal_children_spec {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : n ≤ u.val) (hroot : u ≠ T.root) :
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ T.children u = {c₁, c₂} ∧ T.minTaxon c₁ ≠ T.minTaxon c₂ ∧
      T.minTaxon u = min (T.minTaxon c₁) (T.minTaxon c₂) ∧
      T.nodeLabel u = max (T.minTaxon c₁) (T.minTaxon c₂) := by
  obtain ⟨c₁, c₂, hne12, hc₁r, hc₂r, hc⟩ := T.internal_outdeg_two u hu hroot
  have hch : T.children u = {c₁, c₂} := by
    ext c; simp only [PhylogeneticTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hcr, hpar⟩ ↦ (hc c hcr).mp hpar, by
      rintro (h | h)
      · exact ⟨h ▸ hc₁r, h ▸ (hc c₁ hc₁r).mpr (Or.inl rfl)⟩
      · exact ⟨h ▸ hc₂r, h ▸ (hc c₂ hc₂r).mpr (Or.inr rfl)⟩⟩
  have hmin_ne := minTaxon_inj_of_disjoint T (clade_disjoint_of_ne_children T
    (hch ▸ Finset.mem_insert_self _ _)
    (hch ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne12)
  have hcl : T.clade u = T.clade c₁ ∪ T.clade c₂ := by
    rw [clade_eq_biUnion_children T hu, hch]; ext x; simp
  have hmin_u : T.minTaxon u = min (T.minTaxon c₁) (T.minTaxon c₂) := by
    have hle1 := minTaxon_le_of_isAncestor T
      ((hc c₁ hc₁r).mpr (Or.inl rfl) ▸ T.isAncestor_parent_of_ne_root hc₁r)
    have hle2 := minTaxon_le_of_isAncestor T
      ((hc c₂ hc₂r).mpr (Or.inr rfl) ▸ T.isAncestor_parent_of_ne_root hc₂r)
    have hm_u' : (T.clade u).min' (T.clade_nonempty u) ∈ T.clade c₁ ∪ T.clade c₂ := by
      rw [← hcl]; exact Finset.min'_mem (T.clade u) (T.clade_nonempty u)
    rw [Finset.mem_union] at hm_u'; rcases hm_u' with hm1 | hm2
    · have := minTaxon_le_of_mem_clade T hm1
      dsimp [PhylogeneticTree.minTaxon_def] at this hle1 hle2 ⊢; omega
    · have := minTaxon_le_of_mem_clade T hm2
      dsimp [PhylogeneticTree.minTaxon_def] at this hle1 hle2 ⊢; omega
  have hlbl_u : T.nodeLabel u = max (T.minTaxon c₁) (T.minTaxon c₂) := by
    dsimp [PhylogeneticTree.nodeLabel_def]; split_ifs with hne
    · have himg : (T.children u).image T.minTaxon = {T.minTaxon c₁, T.minTaxon c₂} := by
        rw [hch]; ext x; simp
      apply le_antisymm
      · have hmax' : ((T.children u).image T.minTaxon).max' (hne.image T.minTaxon) ∈
            ({T.minTaxon c₁, T.minTaxon c₂} : Finset ℕ) := by
          rw [← himg]; exact Finset.max'_mem _ (hne.image T.minTaxon)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmax'
        rcases hmax' with h | h <;> omega
      · exact max_le (Finset.le_max' ((T.children u).image T.minTaxon) _ (by simp [himg]))
          (Finset.le_max' ((T.children u).image T.minTaxon) _ (by simp [himg]))
    · exact absurd ⟨c₁, by simp [hch]⟩ hne
  exact ⟨c₁, c₂, hne12, hch, hmin_ne, hmin_u, hlbl_u⟩

private theorem minTaxon_lt_nodeLabel_of_internal {n : ℕ} (T : PhylogeneticTree n)
    {u : Fin (2 * n)} (hu : n ≤ u.val) (hroot : u ≠ T.root) :
    T.minTaxon u < T.nodeLabel u := by
  obtain ⟨_, _, _, _, hne, hmin, hlbl⟩ := internal_children_spec T hu hroot; omega

private theorem minTaxon_minChild {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : n ≤ u.val) : T.minTaxon (T.minChild u) = T.minTaxon u := by
  have hne := T.children_nonempty_of_nonleaf hu; have hmem := T.minChild_mem_children hne
  have hmin_eq : T.minTaxon (T.minChild u) =
      ((T.children u).image T.minTaxon).min' (hne.image T.minTaxon) := by
    dsimp [PhylogeneticTree.minChild_def]; split_ifs
    exact (Classical.choose_spec ((Finset.mem_image).mp
      (Finset.min'_mem ((T.children u).image T.minTaxon) (hne.image T.minTaxon)))).2
  by_cases hroot : u = T.root
  · subst hroot; obtain ⟨_, hch, hmin_c, hmin_r, _⟩ := root_child_unique T
    rw [hch] at hmem; rw [Finset.mem_singleton.mp hmem, hmin_c, hmin_r]
  · obtain ⟨c₁, c₂, _, hch, _, hmin_u, _⟩ := internal_children_spec T hu hroot
    have himg : (T.children u).image T.minTaxon = {T.minTaxon c₁, T.minTaxon c₂} := by
      rw [hch]; ext x; simp
    rw [hmin_eq, hmin_u]; apply le_antisymm
    · exact le_min (Finset.min'_le _ _ (by simp [himg])) (Finset.min'_le _ _ (by simp [himg]))
    · exact Finset.le_min' _ _ _ fun x hx ↦ by
        rw [himg, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact Nat.min_le_left _ _; exact Nat.min_le_right _ _]

private theorem eq_minChild_of_minTaxon_eq {n : ℕ} (T : PhylogeneticTree n) {c c' : Fin (2 * n)}
    (hc : n ≤ c.val) (hc' : c' ∈ T.children c) (hmin : T.minTaxon c' = T.minTaxon c) :
    c' = T.minChild c := by
  have hmc := T.minChild_mem_children (T.children_nonempty_of_nonleaf hc)
  have hmin_mc : T.minTaxon c' = T.minTaxon (T.minChild c) :=
    hmin.trans (minTaxon_minChild T hc).symm
  by_cases hcr : c = T.root
  · subst hcr; obtain ⟨_, hch, _, _, _⟩ := root_child_unique T
    rw [hch] at hc' hmc; rw [Finset.mem_singleton.mp hc', Finset.mem_singleton.mp hmc]
  · obtain ⟨_, _, _, hch, hmin_ne, _, _⟩ := internal_children_spec T hc hcr
    rw [hch] at hc' hmc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc' hmc
    rcases hc' with rfl | rfl <;> rcases hmc with hmc | hmc
    · exact hmc.symm
    · rw [hmc] at hmin_mc; exact absurd hmin_mc hmin_ne
    · rw [hmc] at hmin_mc; exact absurd hmin_mc.symm hmin_ne
    · exact hmc.symm

/-- Non-leaf node labels lie in `{1, ..., n}`. -/
theorem nodeLabel_bounds {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : n ≤ u.val) : 1 ≤ T.nodeLabel u ∧ T.nodeLabel u ≤ n := by
  by_cases hroot : u = T.root
  · subst hroot; obtain ⟨_, _, _, _, hlbl⟩ := root_child_unique T; have := T.pos_of_nonempty; omega
  · obtain ⟨c₁, c₂, _, _, _, _, hlbl⟩ := internal_children_spec T hu hroot
    have := T.one_le_minTaxon c₁; have := T.minTaxon_le_n c₁
    have := T.one_le_minTaxon c₂; have := T.minTaxon_le_n c₂; omega

private theorem nodeLabel_inj {n : ℕ} (T : PhylogeneticTree n) {u₁ u₂ : Fin (2 * n)}
    (hu₁ : n ≤ u₁.val) (hu₂ : n ≤ u₂.val) (heq : T.nodeLabel u₁ = T.nodeLabel u₂) :
    u₁ = u₂ := by
  by_cases hr1 : u₁ = T.root
  · subst hr1; obtain ⟨_, _, _, _, hlbl1⟩ := root_child_unique T
    by_contra hr2; have hlt := minTaxon_lt_nodeLabel_of_internal T hu₂ (Ne.symm hr2)
    have := T.one_le_minTaxon u₂; omega
  · by_cases hr2 : u₂ = T.root
    · subst hr2; obtain ⟨_, _, _, _, hlbl2⟩ := root_child_unique T
      have hlt := minTaxon_lt_nodeLabel_of_internal T hu₁ hr1; have := T.one_le_minTaxon u₁; omega
    · have hex_child : ∀ w, n ≤ w.val → w ≠ T.root →
          ∃ c ∈ T.children w, T.minTaxon c = T.nodeLabel w := by
        intro w hw hwr; obtain ⟨c₁, c₂, _, hch, _, _, hlbl⟩ := internal_children_spec T hw hwr
        rcases le_total (T.minTaxon c₁) (T.minTaxon c₂) with hle | hle
        · exact ⟨c₂, by simp [hch], (hlbl.trans (max_eq_right hle)).symm⟩
        · exact ⟨c₁, by simp [hch], (hlbl.trans (max_eq_left hle)).symm⟩
      obtain ⟨c₁, hc₁, hm₁⟩ := hex_child u₁ hu₁ hr1; obtain ⟨c₂, hc₂, hm₂⟩ := hex_child u₂ hu₂ hr2
      obtain ⟨l₁, hl₁, hv₁⟩ := Finset.mem_image.mp (hm₁ ▸ minTaxon_mem_clade_image T c₁)
      obtain ⟨l₂, hl₂, hv₂⟩ :=
        Finset.mem_image.mp ((hm₂.trans heq.symm) ▸ minTaxon_mem_clade_image T c₂)
      have : l₁ = l₂ := Fin.ext (by omega); subst this
      rw [PhylogeneticTree.mem_clade_iff] at hl₁ hl₂
      rw [PhylogeneticTree.mem_children_iff] at hc₁ hc₂
      rcases ancestor_chain T hl₁ hl₂ with h12 | h21
      · cases h12 with
        | refl => rw [← hc₁.2, ← hc₂.2]
        | @parent _ _ hanc_p =>
          rw [hc₂.2] at hanc_p; have := minTaxon_le_of_isAncestor T hanc_p
          have := minTaxon_lt_nodeLabel_of_internal T hu₂ hr2; omega
      · cases h21 with
        | refl => rw [← hc₁.2, ← hc₂.2]
        | @parent _ _ hanc_p =>
          rw [hc₁.2] at hanc_p; have := minTaxon_le_of_isAncestor T hanc_p
          have := minTaxon_lt_nodeLabel_of_internal T hu₁ hr1; omega

private theorem nodeLabel_eq_one_iff {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : n ≤ u.val) : T.nodeLabel u = 1 ↔ u = T.root := by
  obtain ⟨_, _, _, _, hlbl_r⟩ := root_child_unique T
  exact ⟨fun h ↦ nodeLabel_inj T hu T.root_nonleaf (h.trans hlbl_r.symm), fun h ↦ h ▸ hlbl_r⟩

private theorem nodeOfLabel_spec {n : ℕ} (T : PhylogeneticTree n) {i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    n ≤ (T.nodeOfLabel i).val ∧ T.nodeLabel (T.nodeOfLabel i) = i := by
  let eNL : {u : Fin (2 * n) // n ≤ u.val} ≃ Fin n :=
    { toFun := fun u ↦ ⟨u.1.val - n, by omega⟩, invFun := fun k ↦ ⟨⟨n + k.val, by omega⟩, by simp⟩
      left_inv := fun u ↦ Subtype.ext (Fin.ext (by dsimp; omega)),
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  let eTx : {k : ℕ // 1 ≤ k ∧ k ≤ n} ≃ Fin n :=
    { toFun := fun k ↦ ⟨k.1 - 1, by omega⟩, invFun := fun k ↦ ⟨k.1 + 1, by omega, by omega⟩
      left_inv := fun k ↦ Subtype.ext (by dsimp; omega), right_inv := fun k ↦ Fin.ext rfl }
  let instTx : Fintype {k : ℕ // 1 ≤ k ∧ k ≤ n} := Fintype.ofEquiv (Fin n) eTx.symm
  have hf_bij : Function.Bijective (fun u : {u : Fin (2 * n) // n ≤ u.val} ↦
      (⟨T.nodeLabel u.1, nodeLabel_bounds T u.2⟩ : {k : ℕ // 1 ≤ k ∧ k ≤ n})) :=
    (@Fintype.bijective_iff_injective_and_card _ _ _ instTx _).mpr
      ⟨fun u₁ u₂ h ↦ Subtype.ext (nodeLabel_inj T u₁.2 u₂.2 (congrArg Subtype.val h)),
       by rw [Fintype.card_congr eNL, (Fintype.card_congr eTx).symm]⟩
  obtain ⟨u, hu_eq⟩ := hf_bij.2 ⟨i, hi1, hin⟩
  have hex : ∃ w : Fin (2 * n), n ≤ w.val ∧ T.nodeLabel w = i :=
    ⟨u.1, u.2, congrArg Subtype.val hu_eq⟩
  dsimp [PhylogeneticTree.nodeOfLabel_def]; split_ifs; exact Classical.choose_spec hex

private theorem nonroot_nodeOfLabel_spec {n : ℕ} (T : PhylogeneticTree n) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    n ≤ (T.nodeOfLabel k).val ∧ T.nodeOfLabel k ≠ T.root ∧
      T.nodeLabel (T.nodeOfLabel k) = k ∧ T.minTaxon (T.nodeOfLabel k) ≤ k - 1 := by
  obtain ⟨hnl, hlbl⟩ := nodeOfLabel_spec T (by omega) hkn
  have hnr : T.nodeOfLabel k ≠ T.root := fun hr ↦ by
    rw [hr, (nodeLabel_eq_one_iff T T.root_nonleaf).mpr rfl] at hlbl; omega
  have hlt := minTaxon_lt_nodeLabel_of_internal T hnl hnr; exact ⟨hnl, hnr, hlbl, by omega⟩

/-- Recovering a non-leaf vertex from its label via `nodeOfLabel`. -/
theorem nodeOfLabel_nodeLabel {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : n ≤ u.val) : T.nodeOfLabel (T.nodeLabel u) = u := by
  obtain ⟨hi1, hin⟩ := nodeLabel_bounds T hu; obtain ⟨hnl, hlbl⟩ := nodeOfLabel_spec T hi1 hin
  exact nodeLabel_inj T hnl hu hlbl

/-- Depth measure decreases along `minChild` for internal nodes. -/
theorem depth_minChild_lt {n : ℕ} (T : PhylogeneticTree n) {c : Fin (2 * n)}
    (hne : (T.children c).Nonempty) : 2 * n - T.depth (T.minChild c) < 2 * n - T.depth c := by
  have hmem := T.minChild_mem_children hne; rw [PhylogeneticTree.mem_children_iff] at hmem
  have hlt := T.depth_parent_lt (T.minChild c) hmem.1; rw [hmem.2] at hlt
  have hle := T.depth_le_two_mul (T.minChild c); omega

/-- `T.minDescPath c` is always non-empty. -/
theorem minDescPath_ne_nil {n : ℕ} (T : PhylogeneticTree n) (c : Fin (2 * n)) :
    T.minDescPath c ≠ [] := by rw [PhylogeneticTree.minDescPath_def]; split_ifs <;> simp

/-- Every vertex on `T.minDescPath c` is a descendant of `c` with the same `minTaxon`. -/
theorem mem_minDescPath_props {n : ℕ} (T : PhylogeneticTree n) (c : Fin (2 * n)) :
    ∀ w ∈ T.minDescPath c, T.IsAncestor c w ∧ T.minTaxon w = T.minTaxon c := by
  rw [PhylogeneticTree.minDescPath_def]; split_ifs with hne
  · intro w hw; simp only [List.mem_cons] at hw; rcases hw with rfl | hw'
    · exact ⟨PhylogeneticTree.IsAncestor.refl, rfl⟩
    · obtain ⟨hanc, hmin⟩ := mem_minDescPath_props T (T.minChild c) w hw'
      have hch := T.minChild_mem_children hne; rw [PhylogeneticTree.mem_children_iff] at hch
      have hnl := T.parent_nonleaf (T.minChild c) hch.1; rw [hch.2] at hnl
      have hc_anc : T.IsAncestor c (T.minChild c) := by
        have hp := T.isAncestor_parent_of_ne_root hch.1; rwa [hch.2] at hp
      exact ⟨T.isAncestor_trans hc_anc hanc, hmin.trans (minTaxon_minChild T hnl)⟩
  · intro w hw; simp only [List.mem_singleton] at hw; subst hw
    exact ⟨PhylogeneticTree.IsAncestor.refl, rfl⟩
termination_by 2 * n - T.depth c
decreasing_by exact depth_minChild_lt T hne

/-- The last element of `T.minDescPath c` is leaf `⟨T.minTaxon c - 1, _⟩`. -/
theorem getLast_minDescPath {n : ℕ} (T : PhylogeneticTree n) (c : Fin (2 * n)) :
    (T.minDescPath c).getLast (minDescPath_ne_nil T c) =
      ⟨T.minTaxon c - 1, by have := T.one_le_minTaxon c; have := T.minTaxon_le_n c; omega⟩ := by
  have heq : T.minDescPath c =
      if hne : (T.children c).Nonempty then c :: T.minDescPath (T.minChild c) else [c] := by
    rw [PhylogeneticTree.minDescPath_def]
  split_ifs at heq with hne
  · simp only [heq, List.getLast_cons (minDescPath_ne_nil T (T.minChild c))]
    rw [getLast_minDescPath T (T.minChild c)]
    have hch := T.minChild_mem_children hne; rw [PhylogeneticTree.mem_children_iff] at hch
    have hnl := T.parent_nonleaf (T.minChild c) hch.1; rw [hch.2] at hnl
    ext; simp [minTaxon_minChild T hnl]
  · simp only [heq, List.getLast_singleton]
    have hlt : c.val < n := by by_contra hnl; exact hne (T.children_nonempty_of_nonleaf (by omega))
    have hmt : T.minTaxon c = c.val + 1 := T.minTaxon_leaf ⟨c.val, hlt⟩; ext; dsimp; omega
termination_by 2 * n - T.depth c
decreasing_by exact depth_minChild_lt T hne

private theorem nodup_minDescPath {n : ℕ} (T : PhylogeneticTree n) (c : Fin (2 * n)) :
    (T.minDescPath c).Nodup := by
  rw [PhylogeneticTree.minDescPath_def]; split_ifs with hne
  · rw [List.nodup_cons]; refine ⟨fun hmem ↦ ?_, nodup_minDescPath T (T.minChild c)⟩
    obtain ⟨hanc, _⟩ := mem_minDescPath_props T (T.minChild c) c hmem
    have hch := T.minChild_mem_children hne; rw [PhylogeneticTree.mem_children_iff] at hch
    have hlt := T.depth_parent_lt (T.minChild c) hch.1; rw [hch.2] at hlt
    have hle := T.isAncestor_depth_le hanc; omega
  · exact List.nodup_singleton c
termination_by 2 * n - T.depth c
decreasing_by exact depth_minChild_lt T hne

private theorem mem_minDescPath_of_nonleaf {n : ℕ} (T : PhylogeneticTree n) {c w : Fin (2 * n)}
    (hw : n ≤ w.val) (hanc : T.IsAncestor c w) (hmin : T.minTaxon w = T.minTaxon c) :
    w ∈ T.minDescPath c := by
  have hc_nl : n ≤ c.val := by
    by_contra hlt; have := T.eq_of_isAncestor_of_leaf (by omega) hanc; omega
  have hne := T.children_nonempty_of_nonleaf hc_nl
  rw [PhylogeneticTree.minDescPath_def]; split_ifs; rw [List.mem_cons]
  by_cases hwc : w = c
  · exact Or.inl hwc
  · right; obtain ⟨c', hc', hc'w⟩ := exists_child_isAncestor T (Ne.symm hwc) hanc
    have hc'_eq : c' = T.minChild c := by
      have hm1 : T.minTaxon c ≤ T.minTaxon c' := by
        rw [PhylogeneticTree.mem_children_iff] at hc'
        have hp := T.isAncestor_parent_of_ne_root hc'.1; rw [hc'.2] at hp
        exact minTaxon_le_of_isAncestor T hp
      have hm2 := minTaxon_le_of_isAncestor T hc'w
      exact eq_minChild_of_minTaxon_eq T hc_nl hc' (by omega)
    have hmin' : T.minTaxon w = T.minTaxon c' :=
      hmin.trans ((congrArg T.minTaxon hc'_eq).trans (minTaxon_minChild T hc_nl)).symm
    rw [← hc'_eq]; exact mem_minDescPath_of_nonleaf T hw hc'w hmin'
termination_by 2 * n - T.depth c
decreasing_by rw [hc'_eq]; exact depth_minChild_lt T hne

/-- Decomposition of `T.ltsPath i` (`1 ≤ i ≤ n`) into `T.nodeOfLabel i :: T.minDescPath c_max`. -/
theorem ltsPath_spec {n : ℕ} (T : PhylogeneticTree n) {i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ∃ c_max ∈ T.children (T.nodeOfLabel i),
      T.minTaxon c_max = i ∧ T.ltsPath i = T.nodeOfLabel i :: T.minDescPath c_max := by
  obtain ⟨hnl, hlbl⟩ := nodeOfLabel_spec T hi1 hin
  set u := T.nodeOfLabel i; have hne := T.children_nonempty_of_nonleaf hnl
  have hex_c : ∃ c_max ∈ T.children u, T.minTaxon c_max = i := by
    by_cases hur : u = T.root
    · obtain ⟨c_r, hch, hmin_c, _, hlbl_r⟩ := root_child_unique T; rw [hur, hlbl_r] at hlbl
      exact ⟨c_r, by rw [hur, hch]; exact Finset.mem_singleton_self _, hmin_c.trans hlbl⟩
    · obtain ⟨c₁, c₂, _, hch, _, _, hlbl_u⟩ := internal_children_spec T hnl hur; rw [hlbl_u] at hlbl
      rcases le_total (T.minTaxon c₁) (T.minTaxon c₂) with hle | hle
      · exact ⟨c₂, by simp [hch], (max_eq_right hle).symm.trans hlbl⟩
      · exact ⟨c₁, by simp [hch], (max_eq_left hle).symm.trans hlbl⟩
  obtain ⟨c_max, hc_max, hmin_cmax⟩ := hex_c
  have hi_mem : ∃ w ∈ T.children u, i ∈ (T.clade w).image (fun x : Fin n ↦ x.val + 1) :=
    ⟨c_max, hc_max, hmin_cmax ▸ minTaxon_mem_clade_image T c_max⟩
  have hchoose_eq : Classical.choose hi_mem = c_max := by
    obtain ⟨hw_ch, hw_in⟩ := Classical.choose_spec hi_mem; by_contra hne_c
    exact disjoint_clade_absurd T (clade_disjoint_of_ne_children T hw_ch hc_max hne_c) hw_in
      (hmin_cmax ▸ minTaxon_mem_clade_image T c_max)
  refine ⟨c_max, hc_max, hmin_cmax, ?_⟩
  dsimp only [PhylogeneticTree.ltsPath_def]; split_ifs with h1
  · rw [hchoose_eq]
  · exact absurd hne h1

theorem mem_lts_iff {n : ℕ} (T : PhylogeneticTree n) {i k : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (k ∈ T.lts i ↔ ∃ w : Fin (2 * n),
      n ≤ w.val ∧ w ≠ T.root ∧ T.minTaxon w = i ∧ T.nodeLabel w = k) ∧ (T.lts i).Nodup := by
  obtain ⟨c_max, hc_max, hmin_cmax, hpath⟩ := ltsPath_spec T hi1 hin
  have htail : (T.ltsPath i).tail.dropLast = (T.minDescPath c_max).dropLast := by rw [hpath]; rfl
  have hnodup_drop : (T.minDescPath c_max).dropLast.Nodup :=
    List.Sublist.nodup (List.dropLast_sublist _) (nodup_minDescPath T c_max)
  have hmem_drop : ∀ w : Fin (2 * n),
      w ∈ (T.minDescPath c_max).dropLast ↔ n ≤ w.val ∧ w ≠ T.root ∧ T.minTaxon w = i := by
    intro w; have hsplit := List.dropLast_append_getLast (minDescPath_ne_nil T c_max)
    have hlast := getLast_minDescPath T c_max; refine ⟨fun hw ↦ ?_, ?_⟩
    · obtain ⟨hanc, hmin⟩ := mem_minDescPath_props T c_max w ((List.dropLast_sublist _).mem hw)
      have hne_last := nodup_dropLast_last_ne (nodup_minDescPath T c_max)
        (minDescPath_ne_nil T c_max) hw
      have hnl : n ≤ w.val := by
        by_contra hlt; have hmt_w := minTaxon_leaf_of_lt T (by omega : w.val < n)
        apply hne_last; rw [hlast]; ext; dsimp only; omega
      have hwr : w ≠ T.root := fun hwr_eq ↦ by
        rw [PhylogeneticTree.mem_children_iff] at hc_max
        have hd1 := T.depth_parent_lt c_max hc_max.1; have hd2 := T.isAncestor_depth_le hanc
        rw [hwr_eq, T.depth_root] at hd2; omega
      exact ⟨hnl, hwr, hmin.trans hmin_cmax⟩
    · rintro ⟨hnl, hwr, hmin⟩
      have hw_path : w ∈ T.minDescPath c_max := by
        obtain ⟨l₁, hl₁, hv₁⟩ := Finset.mem_image.mp (hmin ▸ minTaxon_mem_clade_image T w)
        obtain ⟨l₂, hl₂, hv₂⟩ := Finset.mem_image.mp (hmin_cmax ▸ minTaxon_mem_clade_image T c_max)
        have : l₁ = l₂ := Fin.ext (by omega); subst this
        rw [PhylogeneticTree.mem_clade_iff] at hl₁ hl₂
        rcases ancestor_chain T hl₂ hl₁ with hcw | hwc
        · exact mem_minDescPath_of_nonleaf T hnl hcw (hmin.trans hmin_cmax.symm)
        · cases hwc with
          | refl => rw [PhylogeneticTree.minDescPath_def]; split_ifs <;> exact List.mem_cons_self
          | @parent _ _ hanc_p =>
            exfalso; have hpar := ((PhylogeneticTree.mem_children_iff T).mp hc_max).2
            rw [hpar] at hanc_p; have := minTaxon_le_of_isAncestor T hanc_p
            obtain ⟨hu_nl, _⟩ := nodeOfLabel_spec T hi1 hin
            by_cases hur : T.nodeOfLabel i = T.root
            · obtain ⟨_, hch_r, _, _, _⟩ := root_child_unique T
              have hc_max' : c_max ∈ T.children T.root := hur ▸ hc_max; rw [hch_r] at hc_max'
              rcases exists_child_isAncestor T (Ne.symm hwr) (T.root_isAncestor w) with
                ⟨c', hc', hc'w⟩
              rw [hch_r] at hc'; have hd1 := T.isAncestor_depth_le
                (Finset.mem_singleton.mp hc_max' ▸ Finset.mem_singleton.mp hc' ▸ hc'w)
              have hd2 := T.isAncestor_depth_le hanc_p
              have hd3 :=
                T.depth_parent_lt c_max ((PhylogeneticTree.mem_children_iff T).mp hc_max).1
              rw [hpar] at hd3; omega
            · have := minTaxon_lt_nodeLabel_of_internal T hu_nl hur; omega
      rw [← hsplit, List.mem_append, List.mem_singleton] at hw_path
      rcases hw_path with hw_d | hw_l
      · exact hw_d
      · exfalso; rw [hw_l, hlast] at hnl; dsimp at hnl; omega
  refine ⟨?_, ?_⟩
  · dsimp [PhylogeneticTree.lts_def]; rw [htail, List.mem_map]
    exact ⟨by rintro ⟨w, hw, rfl⟩; obtain ⟨hnl, hwr, hmin⟩ := (hmem_drop w).mp hw
              exact ⟨w, hnl, hwr, hmin, rfl⟩,
      by rintro ⟨w, hnl, hwr, hmin, rfl⟩; exact ⟨w, (hmem_drop w).mpr ⟨hnl, hwr, hmin⟩, rfl⟩⟩
  · dsimp [PhylogeneticTree.lts_def]; rw [htail]
    exact hnodup_drop.map_on (fun w₁ hw₁ w₂ hw₂ heq ↦
      nodeLabel_inj T ((hmem_drop w₁).mp hw₁).1 ((hmem_drop w₂).mp hw₂).1 heq)

private theorem range'_split_mem {a m b : ℕ} (ham : a ≤ m) (hmb : m < b) : List.range' a (b - a) =
      List.range' a (m - a) ++ [m] ++ List.range' (m + 1) (b - (m + 1)) := by
  have h1 : b - a = (m - a + 1) + (b - (m + 1)) := by omega
  rw [h1, ← List.range'_append_1, List.range'_concat]
  simp only [Nat.one_mul, (by omega : a + (m - a) = m), (by omega : a + (m - a + 1) = m + 1)]

private theorem length_flatMap_range'_pred {f : ℕ → List ℕ} {k : ℕ} (hk2 : 2 ≤ k) :
    ((List.range' 1 (k - 1)).flatMap f).length =
      ((List.range' 1 (k - 1 - 1)).flatMap f).length + (f (k - 1)).length := by
  have hr : List.range' 1 (k - 1) = List.range' 1 (k - 1 - 1) ++ [k - 1] := by
    conv_lhs => rw [(by omega : k - 1 = (k - 1 - 1) + 1), List.range'_concat]
    simp only [Nat.one_mul, (by omega : 1 + (k - 1 - 1) = k - 1)]
  rw [hr, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]

private theorem sum_map_eq_zero {l : List ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [hf a List.mem_cons_self, ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))]

private theorem sum_map_delta {l : List ℕ} (hnd : l.Nodup) {m : ℕ} (hm : m ∈ l)
    {f : ℕ → ℕ} (hfm : f m = 1) (hf0 : ∀ x ∈ l, x ≠ m → f x = 0) : (l.map f).sum = 1 := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
  have hnot1 : m ∉ l₁ := fun h ↦ (List.nodup_append.mp hnd).2.2 m h m List.mem_cons_self rfl
  have hnot2 : m ∉ l₂ := fun h ↦ (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hfm]
  rw [sum_map_eq_zero (fun x hx ↦ hf0 x (by simp [hx]) (fun h ↦ hnot1 (h ▸ hx))),
    sum_map_eq_zero (fun x hx ↦ hf0 x (by simp [hx]) (fun h ↦ hnot2 (h ▸ hx)))]

private theorem encodeVec_split_blocks {n : ℕ} (T : PhylogeneticTree n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    T.encodeVec = (1 :: (List.range' 1 (k - 1)).flatMap (fun i ↦ T.lts i ++ [i])) ++
      (T.lts k ++ [k]) ++
      (List.range' (k + 1) (n + 1 - (k + 1))).flatMap (fun i ↦ T.lts i ++ [i]) := by
  have hr1 : List.range' 1 n =
      List.range' 1 (k - 1) ++ [k] ++ List.range' (k + 1) (n + 1 - (k + 1)) := by
    simpa using range'_split_mem (a := 1) (m := k) (b := n + 1) hk1 (by omega)
  dsimp [PhylogeneticTree.encodeVec_def]; rw [hr1, List.flatMap_append, List.flatMap_append]
  simp [List.append_assoc]

private theorem encodeVec_count {n : ℕ} (T : PhylogeneticTree n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : T.encodeVec.count k = 2 := by
  dsimp [PhylogeneticTree.encodeVec_def]; rw [List.count_cons, List.count_flatMap]
  simp only [Function.comp_def, List.count_append, List.sum_map_add, beq_iff_eq]
  have hsingle : ((List.range' 1 n).map (fun i ↦ ([i] : List ℕ).count k)).sum = 1 :=
    sum_map_delta List.nodup_range' (List.mem_range'_1.mpr ⟨hk1, by omega⟩)
      (by simp) (fun i _ hne ↦ by simp [hne])
  by_cases hk_eq1 : k = 1
  · subst k
    have hlts0 : ((List.range' 1 n).map (fun i ↦ (T.lts i).count 1)).sum = 0 :=
      sum_map_eq_zero (fun i hi ↦ List.count_eq_zero.mpr (fun hm ↦ by
        obtain ⟨hi1, _⟩ := List.mem_range'_1.mp hi
        obtain ⟨w, hnl, hwr, _, _⟩ := ((mem_lts_iff T hi1 (by omega)).1).mp hm
        have := minTaxon_lt_nodeLabel_of_internal T hnl hwr; have := T.one_le_minTaxon w; omega))
    rw [hlts0, hsingle]; simp
  · obtain ⟨hw_nl, hw_r, hw_lbl, _⟩ := nonroot_nodeOfLabel_spec T (by omega) hkn
    have hm1 : 1 ≤ T.minTaxon (T.nodeOfLabel k) := T.one_le_minTaxon _
    have hlts1 : ((List.range' 1 n).map (fun i ↦ (T.lts i).count k)).sum = 1 :=
      sum_map_delta List.nodup_range' (List.mem_range'_1.mpr ⟨hm1, by omega⟩)
        (by obtain ⟨hiff, hnd_m⟩ := mem_lts_iff T hm1 (by omega)
            exact List.count_eq_one_of_mem hnd_m (hiff.mpr ⟨_, hw_nl, hw_r, rfl, hw_lbl⟩))
        (fun i hi hne ↦ List.count_eq_zero.mpr (fun hm ↦ by
          obtain ⟨hi1, _⟩ := List.mem_range'_1.mp hi
          obtain ⟨w, hnl, _, hmin, hlbl⟩ := ((mem_lts_iff T hi1 (by omega)).1).mp hm
          exact hne (hmin.symm.trans (congrArg T.minTaxon
            (nodeLabel_inj T hnl hw_nl (hlbl.trans hw_lbl.symm))))))
    rw [hlts1, hsingle, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk_eq1)]

private theorem secondIdx_encodeVec_eq {n : ℕ} (T : PhylogeneticTree n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    secondIdx T.encodeVec k =
      1 + ((List.range' 1 (k - 1)).flatMap (fun i ↦ T.lts i ++ [i])).length +
      (T.lts k).length := by
  have heq := encodeVec_split_blocks T hk1 hkn
  set pre := 1 :: (List.range' 1 (k - 1)).flatMap (fun i ↦ T.lts i ++ [i])
  set post := (List.range' (k + 1) (n + 1 - (k + 1))).flatMap (fun i ↦ T.lts i ++ [i])
  have hnot_post : k ∉ post := by
    intro hm; obtain ⟨i, hi, hxb⟩ := List.mem_flatMap.mp hm
    obtain ⟨hi1, _⟩ := List.mem_range'_1.mp hi
    rcases List.mem_append.mp hxb with hxl | hxs
    · obtain ⟨w, hnl, _, _, hlbl⟩ := ((mem_lts_iff T (by omega) (by omega)).1).mp hxl
      have := minTaxon_lt_nodeLabel_of_internal T hnl (fun hr ↦ by
        rw [hr, (nodeLabel_eq_one_iff T T.root_nonleaf).mpr rfl] at hlbl; omega)
      omega
    · rw [List.mem_singleton.mp hxs] at hi1; omega
  have hcnt_pre : (pre ++ T.lts k).count k = 1 := by
    have htot := encodeVec_count T hk1 hkn
    have hsum : T.encodeVec.count k = (pre ++ T.lts k).count k + [k].count k + post.count k := by
      conv_lhs => rw [heq, ← List.append_assoc pre, List.count_append, List.count_append]
    rw [List.count_eq_zero.mpr hnot_post] at hsum; simp at hsum; rw [List.count_append]; omega
  have heq2 : T.encodeVec = (pre ++ T.lts k) ++ ([k] ++ post) := by
    rw [heq]; simp [List.append_assoc]
  rw [heq2, secondIdx_append_of_count_eq_one hcnt_pre]; simp [firstIdx_def, pre]; omega

/-- Every tree encoding vector `T.encodeVec` satisfies `IsTreeRepresentation n` (`Definition 1`). -/
theorem isTreeRepresentation_encodeVec {n : ℕ} (T : PhylogeneticTree n) :
    IsTreeRepresentation n T.encodeVec := by
  have hn := T.pos_of_nonempty
  have hcnt : ∀ k, 1 ≤ k → k ≤ n → T.encodeVec.count k = 2 := fun _ hk1 hkn ↦
    encodeVec_count T hk1 hkn
  have hmem_range : ∀ x ∈ T.encodeVec, 1 ≤ x ∧ x ≤ n := by
    intro x hx; dsimp [PhylogeneticTree.encodeVec_def] at hx; rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨le_rfl, hn⟩
    · obtain ⟨i, hi, hxb⟩ := List.mem_flatMap.mp hx; obtain ⟨hi1, _⟩ := List.mem_range'_1.mp hi
      rcases List.mem_append.mp hxb with hxl | hxs
      · obtain ⟨w, hnl, _, _, rfl⟩ := ((mem_lts_iff T hi1 (by omega)).1).mp hxl
        exact nodeLabel_bounds T hnl
      · rw [List.mem_singleton.mp hxs]; exact ⟨hi1, by omega⟩
  have hlen : T.encodeVec.length = 2 * n := by
    have hfl : ∀ r, r ≤ n →
        (T.encodeVec.filter (fun x ↦ decide (1 ≤ x ∧ x ≤ r))).length = 2 * r := by
      intro r hr; induction r with
      | zero => rw [List.filter_eq_nil_iff.mpr (fun x _ h ↦ by simp at h; omega)]; rfl
      | succ s ih =>
        have hsp : (T.encodeVec.filter (fun x ↦ decide (1 ≤ x ∧ x ≤ s + 1))).length =
            (T.encodeVec.filter (fun x ↦ decide (1 ≤ x ∧ x ≤ s))).length +
            (T.encodeVec.filter (fun x ↦ decide (x = s + 1))).length := by
          induction T.encodeVec with
          | nil => rfl
          | cons a t iht =>
            simp only [List.filter_cons, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq]
              at iht ⊢
            split_ifs <;> simp only [List.length_cons, iht] <;> omega
        have hceq : (T.encodeVec.filter (fun x ↦ decide (x = s + 1))).length =
            T.encodeVec.count (s + 1) := by rw [List.count_eq_length_filter]; congr 1
        rw [hsp, ih (by omega), hceq, hcnt (s + 1) (by omega) hr]; omega
    have h2n := hfl n le_rfl
    rwa [List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (hmem_range x hx))] at h2n
  refine ⟨hlen, hcnt, rfl, ?_, ?_⟩
  · intro k hk2 hkn
    obtain ⟨hw_nl, hw_r, hw_lbl, hmk⟩ := nonroot_nodeOfLabel_spec T hk2 hkn
    set m := T.minTaxon (T.nodeOfLabel k); have hm1 : 1 ≤ m := T.one_le_minTaxon _
    have heq_m := encodeVec_split_blocks T hm1 (by omega)
    set pre_m := 1 :: (List.range' 1 (m - 1)).flatMap (fun i ↦ T.lts i ++ [i])
    have hk_in_pre : k ∈ pre_m ++ T.lts m := List.mem_append_right _
      (((mem_lts_iff T hm1 (by omega)).1).mpr ⟨_, hw_nl, hw_r, rfl, hw_lbl⟩)
    have hfi_le : firstIdx T.encodeVec k < pre_m.length + (T.lts m).length := by
      have heq_m2 : T.encodeVec = (pre_m ++ T.lts m) ++
          ([m] ++ (List.range' (m + 1) (n + 1 - (m + 1))).flatMap (fun i ↦ T.lts i ++ [i])) := by
        rw [heq_m]; simp [List.append_assoc]
      rw [heq_m2, firstIdx_append_of_mem hk_in_pre]
      simpa [List.length_append] using firstIdx_lt_length hk_in_pre
    rw [secondIdx_encodeVec_eq T (by omega) (by omega)]
    by_cases hm_eq : m = k - 1
    · rw [hm_eq] at hfi_le; simp only [pre_m, hm_eq, List.length_cons] at hfi_le; omega
    · have hr_split : List.range' 1 (k - 1 - 1) =
          List.range' 1 (m - 1) ++ [m] ++ List.range' (m + 1) (k - 1 - (m + 1)) := by
        simpa using range'_split_mem (a := 1) (m := m) (b := k - 1) hm1 (by omega)
      rw [hr_split, List.flatMap_append, List.flatMap_append]
      simp only [pre_m, List.length_cons, List.length_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hfi_le ⊢; omega
  · intro k hk2 hkn
    rw [secondIdx_encodeVec_eq T (by omega) (by omega), secondIdx_encodeVec_eq T (by omega) hkn,
      length_flatMap_range'_pred hk2]
    simp only [List.length_append, List.length_singleton]; omega

/-- Tree Encoding Algorithm (`results.tex` lines 48–60): map a rooted binary phylogenetic tree
`T` to its canonical `TreeRepresentation n` vector. -/
noncomputable def PhylogeneticTree.encode {n : ℕ} (T : PhylogeneticTree n) : TreeRepresentation n :=
  ⟨T.encodeVec, isTreeRepresentation_encodeVec T⟩

private theorem list_eq_of_nodup_mem_pairwise {l₁ l₂ : List ℕ}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (f : ℕ → ℕ)
    (hp₁ : l₁.Pairwise (fun a b ↦ f a < f b)) (hp₂ : l₂.Pairwise (fun a b ↦ f a < f b)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => rfl
    | cons b _ => have := (hmem b).mpr List.mem_cons_self; simp at this
  | cons a t₁ ih => cases l₂ with
    | nil => have := (hmem a).mp List.mem_cons_self; simp at this
    | cons b t₂ =>
      rw [List.nodup_cons] at hnd₁ hnd₂; rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha2
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb1
          · rfl
          · have := hp₂.1 a ha2; have := hp₁.1 b hb1; omega
      subst hab; congr 1; refine ih hnd₁.2 hnd₂.2 (fun x ↦ ?_) hp₁.2 hp₂.2
      have hx := hmem x; simp only [List.mem_cons] at hx
      exact ⟨fun hxt ↦ (hx.mp (Or.inr hxt)).resolve_left (fun h ↦ hnd₁.1 (h ▸ hxt)),
        fun hxt ↦ (hx.mpr (Or.inr hxt)).resolve_left (fun h ↦ hnd₂.1 (h ▸ hxt))⟩

private theorem decode_parent_nodeAtPos {n : ℕ} (v : TreeRepresentation n) {j : ℕ}
    (hj1 : j + 1 < 2 * n) : (decode v).parent (nodeAtPos v (j + 1)) = decodeParentAt v j := by
  have hp := posOfNode_nodeAtPos v hj1
  rw [decode_parent_def, ite_eq_right_iff.mpr (by omega)]; simp only [hp, Nat.add_sub_cancel]

private theorem pairwise_depth_minDescPath {n : ℕ} (T : PhylogeneticTree n) (c : Fin (2 * n)) :
    (T.minDescPath c).Pairwise (fun a b ↦ T.depth a < T.depth b) := by
  rw [PhylogeneticTree.minDescPath_def]; split_ifs with hne
  · rw [List.pairwise_cons]; refine ⟨fun w hw ↦ ?_, pairwise_depth_minDescPath T (T.minChild c)⟩
    obtain ⟨hanc, _⟩ := mem_minDescPath_props T (T.minChild c) w hw
    have hch := T.minChild_mem_children hne; rw [PhylogeneticTree.mem_children_iff] at hch
    have hlt := T.depth_parent_lt (T.minChild c) hch.1; rw [hch.2] at hlt
    have hle := T.isAncestor_depth_le hanc; omega
  · exact List.pairwise_singleton _ _
termination_by 2 * n - T.depth c
decreasing_by exact depth_minChild_lt T hne

private theorem occAt_eq_one_of_between_secondIdx {n : ℕ} (v : TreeRepresentation n) {r j : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n) (hlo : (if r = 1 then 1 else secondIdx v.1 (r - 1) + 1) ≤ j)
    (hhi : j < secondIdx v.1 r) : occAt v.1 j = 1 := by
  have hj' : j < v.1.length := by rw [v.length_eq]; have := v.secondIdx_lt_length' hr1 hrn; omega
  rcases occAt_eq_one_or_two (fun x hx ↦ v.count_eq_two_of_mem hx) hj' with ho | ho
  · exact ho
  · exfalso; set z := v.1[j]'hj'
    obtain ⟨hz1_le, hzn_le⟩ := (v.mem_iff).mp (List.getElem_mem hj')
    change 1 ≤ z at hz1_le; change z ≤ n at hzn_le
    have hj_sec : j = secondIdx v.1 z := (secondIdx_getElem_of_occ_ne_one v hj' (by omega)).symm
    by_cases hr_eq1 : r = 1
    · subst r; simp only [↓reduceIte] at hlo
      by_cases hz1 : z = 1
      · rw [hz1] at hj_sec; omega
      · have := v.secondIdx_mono le_rfl (by omega : 1 < z) hzn_le; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_eq1)] at hlo
      by_cases hzr : z ≤ r - 1
      · by_cases hzeq : z = r - 1
        · rw [hzeq] at hj_sec; omega
        · have := v.secondIdx_mono hz1_le (by omega : z < r - 1) (by omega); omega
      · by_cases hzeq : z = r
        · rw [hzeq] at hj_sec; omega
        · have := v.secondIdx_mono hr1 (by omega : r < z) hzn_le; omega

private theorem decode_isAncestor_of_occ_one_seg {n : ℕ} (v : TreeRepresentation n) {a b : ℕ}
    (hab : a ≤ b) (hb : b < 2 * n) (hocc : ∀ m, a ≤ m → m < b → occAt v.1 m = 1) :
    (decode v).IsAncestor (nodeAtPos v a) (nodeAtPos v b) := by
  obtain ⟨d, hd⟩ : ∃ d, b - a = d := ⟨b - a, rfl⟩
  induction d using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    by_cases heq : a = b
    · subst heq; exact PhylogeneticTree.IsAncestor.refl
    · have ha_lt : a < v.1.length := by rw [v.length_eq]; omega
      have ho1 := hocc a le_rfl (by omega)
      have hpar_a : (decode v).parent (nodeAtPos v (a + 1)) = nodeAtPos v a := by
        rw [decode_parent_nodeAtPos v (by omega)]; apply Fin.ext
        rw [decodeParentAt_case212 v (by omega) ha_lt ho1,
          nodeAtPos_of_first v (by omega) ha_lt ho1]
      have hp := (decode v).isAncestor_parent_of_ne_root (nodeAtPos_ne_root v (j := a) (by omega))
      rw [hpar_a] at hp; exact (decode v).isAncestor_trans hp
        (ih (b - (a + 1)) (by omega) (by omega) (fun m hm1 hm2 ↦ hocc m (by omega) hm2) rfl)

private theorem decode_minTaxon_after_secondIdx {n : ℕ} (v : TreeRepresentation n) {r j : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n) (hlo : (if r = 1 then 1 else secondIdx v.1 (r - 1) + 1) ≤ j)
    (hhi : j ≤ secondIdx v.1 r) : (decode v).minTaxon (nodeAtPos v j) = r := by
  set T := decode v; have hhr_lt := v.secondIdx_lt_length' hr1 hrn
  have hanc_seg := decode_isAncestor_of_occ_one_seg v hhi hhr_lt
    (fun m hm1 hm2 ↦ occAt_eq_one_of_between_secondIdx v hr1 hrn (by omega) hm2)
  have hle1 : T.minTaxon (nodeAtPos v j) ≤ r := by
    have h1 := minTaxon_le_of_isAncestor T ((nodeAtPos_secondIdx_eq v hr1 hrn) ▸ hanc_seg)
    have h2 := minTaxon_leaf_of_lt T (u := ⟨r - 1, by omega⟩) (by dsimp; omega); dsimp at h2; omega
  have hle2 : r ≤ T.minTaxon (nodeAtPos v j) := by
    obtain ⟨l, hl, _⟩ := Finset.mem_image.mp (minTaxon_mem_clade_image T (nodeAtPos v j))
    rw [PhylogeneticTree.mem_clade_iff] at hl; have hd := T.isAncestor_depth_le hl
    dsimp only [T] at hd
    rw [decode_depth_def, decode_depth_def, posOfNode_nodeAtPos v (by omega)] at hd
    have hpl := posOfNode_of_lt v (u := ⟨l.val, by omega⟩) l.isLt
    rw [hpl] at hd; dsimp at hd
    by_contra hlt; have hl_le : l.val + 1 ≤ r - 1 := by omega
    have hsec_le : secondIdx v.1 (l.val + 1) ≤ secondIdx v.1 (r - 1) := by
      rcases eq_or_lt_of_le hl_le with hleq | hlt'
      · rw [hleq]
      · exact Nat.le_of_lt (v.secondIdx_mono (by omega) hlt' (by omega))
    by_cases hr1' : r = 1
    · omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr1')] at hlo; omega
  omega

private theorem decode_nodeLabel {n : ℕ} (v : TreeRepresentation n) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) : (decode v).nodeLabel ⟨n + x - 1, by omega⟩ = x := by
  by_cases hx_eq1 : x = 1
  · subst x; have hreq : (⟨n + 1 - 1, by omega⟩ : Fin (2 * n)) = (decode v).root :=
      Fin.ext (by simp only [decode_root_def]; omega)
    rw [hreq]; exact (nodeLabel_eq_one_iff (decode v) (decode v).root_nonleaf).mpr rfl
  · set T := decode v; set u : Fin (2 * n) := ⟨n + x - 1, by omega⟩
    have hu_nl : n ≤ u.val := by dsimp [u]; omega
    have hu_r : u ≠ T.root := fun h ↦ by
      have := congrArg Fin.val h; simp only [u, T, decode_root_def] at this; omega
    obtain ⟨c₁, c₂, hne12, hch, _, _, hlbl⟩ := internal_children_spec T hu_nl hu_r
    have h1 := v.firstIdx_lt_secondIdx_pred (by omega : 2 ≤ x) hxn
    have h2 := v.secondIdx_pred_lt_secondIdx (by omega : 2 ≤ x) hxn
    have h3 := v.secondIdx_lt_length' (by omega : 1 ≤ x) hxn
    have hch_of : ∀ {k : ℕ} (hk : k + 1 < 2 * n),
        (k = firstIdx v.1 x ∨ k = secondIdx v.1 (x - 1)) → nodeAtPos v (k + 1) ∈ T.children u :=
      fun {k} hk hcase ↦ by
      rw [T.mem_children_iff]; refine ⟨nodeAtPos_ne_root v hk, ?_⟩
      rw [decode_parent_nodeAtPos v hk]
      exact ((decodeParentAt_spec v hk).2.2 u).mpr (Or.inr ⟨x, by omega, hxn, rfl, hcase⟩)
    have hc1_mem := hch_of (by omega) (Or.inl rfl); have hc2_mem := hch_of (by omega) (Or.inr rfl)
    have hmin_le : T.minTaxon (nodeAtPos v (firstIdx v.1 x + 1)) ≤ x - 1 := by
      classical
      let S := (Finset.range (secondIdx v.1 (x - 1) + 1)).filter
        (fun m ↦ firstIdx v.1 x + 1 ≤ m ∧ occAt v.1 m ≠ 1)
      have hS_ne : S.Nonempty := ⟨secondIdx v.1 (x - 1), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, by
          rw [occAt_secondIdx (by rw [v.count_eq_two (by omega) (by omega)])]; omega⟩⟩
      set b := S.min' hS_ne; have hb_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
      have hb_hi : b ≤ secondIdx v.1 (x - 1) := by have := Finset.mem_range.mp hb_mem.1; omega
      obtain ⟨hb_lo, hb_occ⟩ := hb_mem.2
      have hocc_ab : ∀ m, firstIdx v.1 x + 1 ≤ m → m < b → occAt v.1 m = 1 := by
        intro m hm1 hmb; by_contra hne1
        exact absurd (Finset.min'_le S m (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hm1, hne1⟩)) (by omega)
      have hanc := decode_isAncestor_of_occ_one_seg v hb_lo (by omega) hocc_ab
      have hb_lt' : b < v.1.length := by rw [v.length_eq]; omega
      set t := v.1[b]'hb_lt'; have ht_mem := (v.mem_iff).mp (List.getElem_mem hb_lt')
      have hb_sec := (secondIdx_getElem_of_occ_ne_one v hb_lt' hb_occ).symm
      have htx : t ≤ x - 1 := by
        by_contra hgt
        have hmon := v.secondIdx_mono (by omega : 1 ≤ x - 1) (by omega : x - 1 < t) ht_mem.2
        dsimp only [t] at hmon ⊢; omega
      have hnd_eq : nodeAtPos v b = ⟨t - 1, by omega⟩ :=
        Fin.ext (nodeAtPos_of_second v (by omega) hb_lt' hb_occ)
      have hle := minTaxon_le_of_isAncestor T (hnd_eq ▸ hanc)
      have h2 := minTaxon_leaf_of_lt T (u := ⟨t - 1, by omega⟩) (by dsimp; omega)
      dsimp at h2; omega
    have hmin_eq : T.minTaxon (nodeAtPos v (secondIdx v.1 (x - 1) + 1)) = x :=
      decode_minTaxon_after_secondIdx v (by omega) hxn (by simp [hx_eq1]) (by omega)
    have hne_nodes := nodeAtPos_ne_of_ne v (by omega : firstIdx v.1 x + 1 < 2 * n)
      (by omega : secondIdx v.1 (x - 1) + 1 < 2 * n) (by omega)
    rw [hch, Finset.mem_insert, Finset.mem_singleton] at hc1_mem hc2_mem
    rcases hc1_mem with h1 | h1 <;> rcases hc2_mem with h2 | h2
    · exact absurd (h1.trans h2.symm) hne_nodes
    · exact hlbl.trans (by rw [← h1, ← h2]; omega)
    · exact hlbl.trans (by rw [← h1, ← h2]; omega)
    · exact absurd (h1.trans h2.symm) hne_nodes

private theorem decode_minTaxon_eq_iff {n : ℕ} (v : TreeRepresentation n) {i y : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hy2 : 2 ≤ y) (hyn : y ≤ n) :
    (decode v).minTaxon ⟨n + y - 1, by omega⟩ = i ↔
      (if i = 1 then 1 else secondIdx v.1 (i - 1) + 1) ≤ firstIdx v.1 y ∧
      firstIdx v.1 y < secondIdx v.1 i := by
  have h_imp : ∀ r, 1 ≤ r → r ≤ n →
      (if r = 1 then 1 else secondIdx v.1 (r - 1) + 1) ≤ firstIdx v.1 y →
      firstIdx v.1 y < secondIdx v.1 r → (decode v).minTaxon ⟨n + y - 1, by omega⟩ = r := by
    intro r hr1 hrn hlo hhi; rw [← nodeAtPos_firstIdx_eq v (by omega) hyn]
    exact decode_minTaxon_after_secondIdx v hr1 hrn hlo (le_of_lt hhi)
  refine ⟨fun hmt ↦ ?_, fun ⟨hlo, hhi⟩ ↦ h_imp i hi1 hin hlo hhi⟩
  have hfi_pos : 1 ≤ firstIdx v.1 y := by
    by_contra h0; have hf0 : firstIdx v.1 y = 0 := by omega
    have hget := getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, hyn⟩)
    simp only [hf0, v.getElem_zero] at hget; omega
  have h1y : 1 ≤ y := by omega
  have hfi_lt : firstIdx v.1 y < 2 * n := v.firstIdx_lt_length' h1y hyn
  have hex_ub : ∃ r, 1 ≤ r ∧ r ≤ n ∧ firstIdx v.1 y < secondIdx v.1 r :=
    ⟨n, by omega, le_rfl, by
      have := firstIdx_lt_secondIdx v.1 y; have := v.secondIdx_lt_length' h1y hyn
      rw [v.secondIdx_last]; omega⟩
  classical
  let P : ℕ → Prop := fun r ↦ 1 ≤ r ∧ r ≤ n ∧ firstIdx v.1 y < secondIdx v.1 r
  let r₀ := Nat.find hex_ub; obtain ⟨hr1, hrn, hhi⟩ := Nat.find_spec hex_ub
  have hlo : (if r₀ = 1 then 1 else secondIdx v.1 (r₀ - 1) + 1) ≤ firstIdx v.1 y := by
    split_ifs with hr_eq1
    · exact hfi_pos
    · have hnot_lt : ¬ P (r₀ - 1) := Nat.find_min hex_ub (by omega); dsimp [P] at hnot_lt
      have hne_sec : firstIdx v.1 y ≠ secondIdx v.1 (r₀ - 1) := fun heq ↦ by
        have h1 := occAt_firstIdx ((v.mem_iff).mpr ⟨h1y, hyn⟩)
        have h2 := occAt_secondIdx (v := v.1) (x := r₀ - 1)
          (by rw [v.count_eq_two (by omega) (by omega)])
        rw [heq] at h1; omega
      omega
  have hr_eq : r₀ = i := (h_imp r₀ hr1 hrn hlo hhi).symm.trans hmt; subst hr_eq; exact ⟨hlo, hhi⟩

/-- Every proper prefix vertex of `T.minDescPath c` is non-leaf (`n ≤ w.val`). -/
theorem mem_dropLast_minDescPath_nonleaf {n : ℕ} (T : PhylogeneticTree n)
    (c w : Fin (2 * n)) (hw : w ∈ (T.minDescPath c).dropLast) : n ≤ w.val := by
  have hlast := getLast_minDescPath T c
  have hne_last := nodup_dropLast_last_ne (nodup_minDescPath T c) (minDescPath_ne_nil T c) hw
  by_contra hlt; have hmt_w := minTaxon_leaf_of_lt T (by omega : w.val < n)
  obtain ⟨_, hminw⟩ := mem_minDescPath_props T c w ((List.dropLast_sublist _).mem hw)
  apply hne_last; rw [hlast]; ext; dsimp only; omega

/-- In `decode v`, `(decode v).lts i` (`1 ≤ i ≤ n`) is the slice of `v.1` between
`secondIdx v.1 (i - 1)` (or index `1` when `i = 1`) and `secondIdx v.1 i`. -/
theorem decode_lts_eq_drop_take {n : ℕ} (v : TreeRepresentation n) {i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (decode v).lts i = (v.1.take (secondIdx v.1 i)).drop
      (if i = 1 then 1 else secondIdx v.1 (i - 1) + 1) := by
  set T := decode v; set lo := if i = 1 then 1 else secondIdx v.1 (i - 1) + 1
  set hi := secondIdx v.1 i; set seg := (v.1.take hi).drop lo
  have hhi_lt : hi < 2 * n := v.secondIdx_lt_length' hi1 hin
  have hhi_le : hi ≤ v.1.length := by rw [v.length_eq]; omega
  have hlo_le : lo ≤ hi := by
    dsimp [lo, hi]; split_ifs with h1
    · subst h1; have := firstIdx_lt_secondIdx v.1 1; omega
    · exact Nat.succ_le_of_lt (v.secondIdx_pred_lt_secondIdx (by omega) hin)
  have hmem_seg : ∀ k, k ∈ seg ↔ ∃ (j : ℕ) (hj : j < v.1.length),
      lo ≤ j ∧ j < hi ∧ v.1[j]'hj = k := by
    intro k; simp only [seg, List.mem_iff_getElem, List.length_drop, List.length_take,
      Nat.min_eq_left hhi_le, List.getElem_drop, List.getElem_take]
    exact ⟨fun ⟨m, hm, hmk⟩ ↦ ⟨lo + m, by omega, by omega, by omega, hmk⟩,
      fun ⟨j, hj, hlo, hhi, hjk⟩ ↦ ⟨j - lo, by omega, by
        have : lo + (j - lo) = j := by omega
        simpa [this] using hjk⟩⟩
  have hocc_seg : ∀ j, lo ≤ j → j < hi → occAt v.1 j = 1 :=
    fun j hlo hhi ↦ occAt_eq_one_of_between_secondIdx v hi1 hin hlo hhi
  have hpw_seg : seg.Pairwise (fun a b ↦ firstIdx v.1 a < firstIdx v.1 b) := by
    rw [List.pairwise_iff_getElem]; intro m₁ m₂ hm₁ hm₂ hlt
    simp only [seg, List.length_drop, List.length_take, Nat.min_eq_left hhi_le] at hm₁ hm₂
    simp only [seg, List.getElem_drop, List.getElem_take]
    rw [firstIdx_getElem_of_occ_one v (by omega) (hocc_seg _ (by omega) (by omega)),
      firstIdx_getElem_of_occ_one v (by omega) (hocc_seg _ (by omega) (by omega))]; omega
  have hnd_seg : seg.Nodup :=
    List.Pairwise.imp (fun h hne ↦ by rw [hne] at h; exact Nat.lt_irrefl _ h) hpw_seg
  have hpw_lts : (T.lts i).Pairwise (fun a b ↦ firstIdx v.1 a < firstIdx v.1 b) := by
    obtain ⟨c_max, _, _, hpath⟩ := ltsPath_spec T hi1 hin
    dsimp [PhylogeneticTree.lts_def]; rw [hpath]; simp only [List.tail_cons]
    have hsub :=
      List.Pairwise.sublist (List.dropLast_sublist _) (pairwise_depth_minDescPath T c_max)
    rw [List.pairwise_iff_getElem] at hsub ⊢; intro idx₁ idx₂ hidx₁ hidx₂ hlt_idx
    simp only [List.length_map] at hidx₁ hidx₂; simp only [List.getElem_map]
    have hlt := hsub idx₁ idx₂ hidx₁ hidx₂ hlt_idx
    have hnl1 := mem_dropLast_minDescPath_nonleaf T c_max _ (List.getElem_mem hidx₁)
    have hnl2 := mem_dropLast_minDescPath_nonleaf T c_max _ (List.getElem_mem hidx₂)
    generalize hw₁ : (T.minDescPath c_max).dropLast[idx₁] = w₁ at hlt hnl1 ⊢
    generalize hw₂ : (T.minDescPath c_max).dropLast[idx₂] = w₂ at hlt hnl2 ⊢
    dsimp only [T] at hlt
    rw [decode_depth_def, decode_depth_def, posOfNode_of_ge v hnl1, posOfNode_of_ge v hnl2] at hlt
    have := w₁.isLt; have := w₂.isLt
    have hw₁_eq : w₁ = ⟨n + (w₁.val - n + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hw₂_eq : w₂ = ⟨n + (w₂.val - n + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hnl_eq1 : (decode v).nodeLabel w₁ = w₁.val - n + 1 := by
      conv_lhs => rw [hw₁_eq]
      exact decode_nodeLabel v (x := w₁.val - n + 1) (by omega) (by omega)
    have hnl_eq2 : (decode v).nodeLabel w₂ = w₂.val - n + 1 := by
      conv_lhs => rw [hw₂_eq]
      exact decode_nodeLabel v (x := w₂.val - n + 1) (by omega) (by omega)
    rw [hnl_eq1, hnl_eq2]; exact hlt
  refine list_eq_of_nodup_mem_pairwise (mem_lts_iff T (k := 0) hi1 hin).2 hnd_seg
    (fun k ↦ ?_) (firstIdx v.1) hpw_lts hpw_seg
  rw [(mem_lts_iff T (k := k) hi1 hin).1, hmem_seg]; refine ⟨?_, ?_⟩
  · rintro ⟨w, hnl, hwr, hmin, rfl⟩; set y := w.val - n + 1
    have hw_eq : w = ⟨n + y - 1, by omega⟩ := by ext; dsimp [y]; omega
    have hroot_eq : T.root = ⟨n, by omega⟩ := rfl; rw [hroot_eq] at hwr
    have hy2 : 2 ≤ y := by have : w.val ≠ n := fun h ↦ hwr (Fin.ext h); omega
    rw [hw_eq, decode_nodeLabel v (by omega) (by omega)]
    rw [hw_eq, decode_minTaxon_eq_iff v hi1 hin hy2 (by omega)] at hmin
    have hj' : firstIdx v.1 y < v.1.length := by
      rw [v.length_eq]; exact v.firstIdx_lt_length' (by omega) (by omega)
    exact ⟨firstIdx v.1 y, hj', hmin.1, hmin.2,
      getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, by omega⟩)⟩
  · rintro ⟨j, hj', hlo, hhi, rfl⟩
    have ho1 := hocc_seg j hlo hhi; have hfj := firstIdx_getElem_of_occ_one v hj' ho1
    have hk_mem := (v.mem_iff).mp (List.getElem_mem hj'); have hk2 : 2 ≤ v.1[j]'hj' := by
      by_contra hlt; have hk1 : v.1[j]'hj' = 1 := by omega
      rw [hk1, v.firstIdx_one] at hfj
      by_cases hi_eq1 : i = 1
      · subst hi_eq1; dsimp [lo] at hlo; omega
      · dsimp [lo] at hlo; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_eq1)] at hlo; omega
    refine ⟨⟨n + v.1[j]'hj' - 1, by omega⟩, by dsimp; omega,
      fun h ↦ by
        have := congrArg Fin.val h; simp only [T, decode_root_def] at this; omega,
      (decode_minTaxon_eq_iff v hi1 hin hk2 hk_mem.2).mpr ⟨by rwa [hfj], by rwa [hfj]⟩,
      decode_nodeLabel v (by omega) hk_mem.2⟩

/-- Encoding a decoded `TreeRepresentation n` vector recovers `v` identically
(`Theorem 1`). -/
theorem encode_decode {n : ℕ} (v : TreeRepresentation n) : (decode v).encode = v := by
  apply TreeRepresentation.ext; set T := decode v; have hn := v.pos_of_nonempty
  have hlts_eq : ∀ i, 1 ≤ i → i ≤ n → T.lts i = (v.1.take (secondIdx v.1 i)).drop
        (if i = 1 then 1 else secondIdx v.1 (i - 1) + 1) :=
    fun i hi1 hin ↦ decode_lts_eq_drop_take v hi1 hin
  dsimp [PhylogeneticTree.encode, PhylogeneticTree.encodeVec_def]
  have htake_step : ∀ {idx val : ℕ} (hidx : idx < v.1.length), v.1[idx]'hidx = val →
      v.1.take (idx + 1) = v.1.take idx ++ [val] := fun hidx hval ↦ by
    rw [List.take_add_one, List.getElem?_eq_getElem hidx, Option.toList_some, hval]
  have hpref : ∀ r, 1 ≤ r → r ≤ n → 1 :: (List.range' 1 r).flatMap (fun i ↦ T.lts i ++ [i]) =
        v.1.take (secondIdx v.1 r + 1) := by
    intro r hr1 hrn; induction r, hr1 using Nat.le_induction with
    | base =>
      have hs1_lt := v.secondIdx_lt_length' le_rfl hn
      have hs1_pos : 1 ≤ secondIdx v.1 1 := by have := firstIdx_lt_secondIdx v.1 1; omega
      have hsec_get : v.1[secondIdx v.1 1]'(by rw [v.length_eq]; exact hs1_lt) = 1 :=
        getElem_secondIdx (by rw [v.count_eq_two le_rfl hn])
      have htake1 : v.1.take 1 = [1] := by
        cases hv : v.1 with
        | nil => have := v.length_eq; rw [hv] at this; simp at this; omega
        | cons a t => have h0 := v.head?_eq_some_one; rw [hv] at h0
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0; rfl
      simp only [List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hlts_eq 1 le_rfl hn, ↓reduceIte, ← List.cons_append]
      have ht1 : v.1.take 1 = (v.1.take (secondIdx v.1 1)).take 1 := by
        rw [List.take_take, Nat.min_eq_left hs1_pos]
      have hhd : 1 :: (v.1.take (secondIdx v.1 1)).drop 1 = v.1.take (secondIdx v.1 1) := by
        have h1 := List.take_append_drop 1 (v.1.take (secondIdx v.1 1))
        rwa [← ht1, htake1, List.singleton_append] at h1
      rw [hhd, htake_step (by rw [v.length_eq]; exact hs1_lt) hsec_get]
    | succ s hs1 ih =>
      have hr1 : List.range' 1 (s + 1) = List.range' 1 s ++ [s + 1] := by
        rw [List.range'_concat]; simp [Nat.add_comm]
      have hhs_lt := v.secondIdx_lt_length' (by omega) hrn
      have hsec_get : v.1[secondIdx v.1 (s + 1)]'(by rw [v.length_eq]; exact hhs_lt) = s + 1 :=
        getElem_secondIdx (by rw [v.count_eq_two (by omega) hrn])
      have hlt_s := v.secondIdx_pred_lt_secondIdx (by omega : 2 ≤ s + 1) hrn
      simp only [Nat.add_sub_cancel] at hlt_s
      rw [hr1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ← List.cons_append, ← List.append_assoc, ih (by omega),
        hlts_eq (s + 1) (by omega) hrn, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel]
      have hts : v.1.take (secondIdx v.1 s + 1) =
          (v.1.take (secondIdx v.1 (s + 1))).take (secondIdx v.1 s + 1) := by
        rw [List.take_take,
          Nat.min_eq_left (by omega : secondIdx v.1 s + 1 ≤ secondIdx v.1 (s + 1))]
      have hcat : v.1.take (secondIdx v.1 s + 1) ++
          (v.1.take (secondIdx v.1 (s + 1))).drop (secondIdx v.1 s + 1) =
          v.1.take (secondIdx v.1 (s + 1)) := by rw [hts, List.take_append_drop]
      rw [hcat, htake_step (by rw [v.length_eq]; exact hhs_lt) hsec_get]
  have hfull := hpref n hn le_rfl
  rwa [v.secondIdx_last, (by omega : 2 * n - 1 + 1 = 2 * n),
    List.take_of_length_le (by rw [v.length_eq])] at hfull

private theorem minDescPath_succ_of_mem_dropLast {n : ℕ} (T : PhylogeneticTree n)
    {c p : Fin (2 * n)} (hp : p ∈ (T.minDescPath c).dropLast) :
    ∃ pre post, T.minDescPath c = pre ++ p :: T.minChild p :: post := by
  have heq : T.minDescPath c =
      if hne : (T.children c).Nonempty then c :: T.minDescPath (T.minChild c) else [c] := by
    rw [PhylogeneticTree.minDescPath_def]
  split_ifs at heq with hne
  · rw [heq] at hp ⊢; have hne_mc := minDescPath_ne_nil T (T.minChild c)
    cases hmc : T.minDescPath (T.minChild c) with
    | nil => exact absurd hmc hne_mc
    | cons a t =>
      rw [hmc, List.dropLast_cons_of_ne_nil (by simp), List.mem_cons] at hp
      have ha_eq : a = T.minChild c := by
        rw [PhylogeneticTree.minDescPath_def] at hmc; split_ifs at hmc <;> cases hmc <;> rfl
      rcases hp with rfl | hp'
      · exact ⟨[], t, by simp [ha_eq]⟩
      · obtain ⟨pre, post, hrec⟩ := minDescPath_succ_of_mem_dropLast T (hmc ▸ hp')
        rw [hmc] at hrec; exact ⟨c :: pre, post, by simp [hrec]⟩
  · rw [heq] at hp; simp at hp
termination_by 2 * n - T.depth c
decreasing_by exact depth_minChild_lt T hne

private theorem firstIdx_of_lts_prefix {n : ℕ} (T : PhylogeneticTree n) {i k : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) (hik : i ≤ k - 1)
    {pre post : List ℕ} (hlts : T.lts i = pre ++ k :: post) (hnot : k ∉ pre) :
    firstIdx T.encodeVec k =
      (1 :: (List.range' 1 (i - 1)).flatMap (fun m ↦ T.lts m ++ [m])).length + pre.length := by
  have hsplit := encodeVec_split_blocks T hi1 hin
  set pre_i := 1 :: (List.range' 1 (i - 1)).flatMap (fun m ↦ T.lts m ++ [m])
  set tail_i := (List.range' (i + 1) (n + 1 - (i + 1))).flatMap (fun m ↦ T.lts m ++ [m])
  have hnot_pre_i : k ∉ pre_i := by
    intro hm
    obtain ⟨w, hnl, _, hmin_w, hlbl_w⟩ :=
      ((mem_lts_iff T hi1 hin).1).mp (hlts ▸ List.mem_append_right _ List.mem_cons_self)
    simp only [pre_i, List.mem_cons, List.mem_flatMap, List.mem_append, List.mem_nil_iff,
      or_false] at hm
    rcases hm with rfl | ⟨m, hm_rng, hm_blk⟩
    · omega
    · obtain ⟨hm1, hmi⟩ := List.mem_range'_1.mp hm_rng
      rcases hm_blk with hm_lts | rfl
      · obtain ⟨w', hnl', _, hmin_w', hlbl_w'⟩ := ((mem_lts_iff T hm1 (by omega)).1).mp hm_lts
        have hw_eq := nodeLabel_inj T hnl hnl' (hlbl_w.trans hlbl_w'.symm)
        rw [hw_eq] at hmin_w; omega
      · omega
  have : T.encodeVec = (pre_i ++ pre) ++ (k :: (post ++ [i]) ++ tail_i) := by
    rw [hsplit, hlts]; simp [List.append_assoc]
  rw [this, firstIdx_append_of_not_mem (by simp [hnot_pre_i, hnot])]; simp [firstIdx_def]

private theorem minDescPath_nonleaf_map_cons {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : n ≤ u.val) : ∃ t, (T.minDescPath u).dropLast.map T.nodeLabel = T.nodeLabel u :: t := by
  have hmd : T.minDescPath u = u :: T.minDescPath (T.minChild u) := by
    rw [PhylogeneticTree.minDescPath_def, dite_eq_left (T.children_nonempty_of_nonleaf hu)]
  rw [hmd]; cases hmc : T.minDescPath (T.minChild u) with
  | nil => exact absurd hmc (minDescPath_ne_nil T (T.minChild u))
  | cons a t' => cases t' with
    | nil => exact ⟨[], by simp⟩
    | cons b t'' => exact ⟨(a :: b :: t'').dropLast.map T.nodeLabel,
        by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t'')]⟩

/-- Decoding the encoding vector of `T` yields a tree leaf-isomorphic to `T`
(`Theorem 1`). -/
theorem decode_encode_iso {n : ℕ} (T : PhylogeneticTree n) :
    PhylogeneticTree.Iso (decode T.encode) T := by
  apply PhylogeneticTree.Iso.symm; set v := T.encode; have hv1 : v.1 = T.encodeVec := rfl
  let φ : Fin (2 * n) ≃ Fin (2 * n) :=
    { toFun := fun u ↦ if hu : u.val < n then ⟨u.val, by omega⟩
        else ⟨n + T.nodeLabel u - 1, by
          obtain ⟨h1, h2⟩ := nodeLabel_bounds T (u := u) (by omega); omega⟩
      invFun := fun w ↦ if hw : w.val < n then ⟨w.val, by omega⟩ else T.nodeOfLabel (w.val - n + 1)
      left_inv := fun u ↦ by
        dsimp only; by_cases hu : u.val < n
        · rw [dite_eq_left hu, dite_eq_left hu]
        · have hge : n ≤ u.val := by omega
          obtain ⟨h1, _⟩ := nodeLabel_bounds T hge
          rw [dite_eq_right hu, dite_eq_right (by dsimp; omega),
            (by omega : n + T.nodeLabel u - 1 - n + 1 = T.nodeLabel u)]
          exact nodeOfLabel_nodeLabel T hge
      right_inv := fun w ↦ by
        dsimp only; by_cases hw : w.val < n
        · rw [dite_eq_left hw, dite_eq_left hw]
        · obtain ⟨hnl, hlbl⟩ := nodeOfLabel_spec T (by omega : 1 ≤ w.val - n + 1) (by omega)
          rw [dite_eq_right hw, dite_eq_right (by omega)]; ext; dsimp; rw [hlbl]; omega }
  have hφ_lt : ∀ {u : Fin (2 * n)} (hu : u.val < n), φ u = ⟨u.val, by omega⟩ := fun hu ↦ by
    dsimp only [φ, Equiv.coe_fn_mk]; exact dite_eq_left hu
  have hφ_nl : ∀ {u : Fin (2 * n)} (hu : n ≤ u.val),
      φ u = ⟨n + T.nodeLabel u - 1, by
        obtain ⟨h1, h2⟩ := nodeLabel_bounds T (u := u) (by omega); omega⟩ := fun hu ↦ by
    dsimp only [φ, Equiv.coe_fn_mk]; exact dite_eq_right (by omega)
  have hpos_φ : ∀ w : Fin (2 * n), (posOfNode v (φ w)).val =
      if w.val < n then secondIdx T.encodeVec (w.val + 1)
      else firstIdx T.encodeVec (T.nodeLabel w) := fun w ↦ by
    split_ifs with hw
    · rw [hφ_lt hw, posOfNode_of_lt v hw, hv1]
    · have hw_ge : n ≤ w.val := by omega
      obtain ⟨h1w, _⟩ := nodeLabel_bounds T hw_ge
      rw [hφ_nl hw_ge, posOfNode_of_ge v (by dsimp; omega),
        (by omega : n + T.nodeLabel w - 1 - n + 1 = T.nodeLabel w), hv1]
  refine ⟨φ, fun i ↦ hφ_lt i.isLt, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hlbl_r⟩ := root_child_unique T
    rw [hφ_nl T.root_nonleaf]; ext; rw [decode_root_def]; simp [hlbl_r]
  · intro u hu; set p := T.parent u; have hp_nl : n ≤ p.val := T.parent_nonleaf u hu
    have hφu_ne_r : φ u ≠ (decode v).root := fun heq ↦ by
      by_cases hu_lt : u.val < n
      · rw [hφ_lt hu_lt] at heq; have := congrArg Fin.val heq
        simp only [decode_root_def] at this; omega
      · have hu_ge : n ≤ u.val := by omega
        obtain ⟨h1u, _⟩ := nodeLabel_bounds T hu_ge; rw [hφ_nl hu_ge] at heq
        have hlbl_u : T.nodeLabel u = 1 := by
          have := congrArg Fin.val heq; simp only [decode_root_def] at this; omega
        exact hu ((nodeLabel_eq_one_iff T hu_ge).mp hlbl_u)
    rw [decode_parent_of_ne_root v hφu_ne_r, hφ_nl hp_nl]; have hpos_lt := (posOfNode v (φ u)).isLt
    by_cases hp_root : p = T.root
    · obtain ⟨c_r, hch_r, _, _, hlbl_r⟩ := root_child_unique T
      have hu_cr : u = c_r :=
        Finset.mem_singleton.mp (hch_r ▸ (T.mem_children_iff).mpr ⟨hu, hp_root⟩)
      have hpos1 : (posOfNode v (φ u)).val = 1 := by
        subst hu_cr; rw [hpos_φ]
        have hnol1 : T.nodeOfLabel 1 = T.root :=
          (nodeLabel_eq_one_iff T T.root_nonleaf).mpr rfl ▸ nodeOfLabel_nodeLabel T T.root_nonleaf
        obtain ⟨c_m, hcm, hmin_cm, hp1⟩ := ltsPath_spec T le_rfl T.pos_of_nonempty
        rw [hnol1, hch_r] at hcm; rw [Finset.mem_singleton.mp hcm] at hp1 hmin_cm
        by_cases hu_lt : u.val < n
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu_lt h)]
          have hu1 := minTaxon_leaf_of_lt T hu_lt; have hleaf_u := T.children_leaf_eq_empty hu_lt
          have hlts1 : T.lts 1 = [] := by
            dsimp [PhylogeneticTree.lts_def]; rw [hp1, hnol1, PhylogeneticTree.minDescPath_def,
              dite_eq_right (fun h ↦ by rw [hleaf_u] at h; simp at h)]; rfl
          rw [← hu1, hmin_cm, secondIdx_encodeVec_eq T le_rfl T.pos_of_nonempty, hlts1]; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu_lt)]
          obtain ⟨t, ht⟩ := minDescPath_nonleaf_map_cons T (by omega : n ≤ u.val)
          have hlts1 : T.lts 1 = T.nodeLabel u :: t := by
            dsimp [PhylogeneticTree.lts_def]; rw [hp1]; exact ht
          have heq_v1 := encodeVec_split_blocks T le_rfl T.pos_of_nonempty
          rw [hlts1] at heq_v1; simp only [List.cons_append] at heq_v1
          have hne1 : T.nodeLabel u ≠ 1 := fun h ↦ hu ((nodeLabel_eq_one_iff T (by omega)).mp h)
          rw [heq_v1]; simp [firstIdx_def, Ne.symm hne1]
      rw [hpos1, Nat.sub_self]
      exact (((decodeParentAt_spec v (by omega)).2.2 _).mpr
        (Or.inl ⟨by dsimp; rw [hp_root, hlbl_r]; omega, rfl⟩)).symm
    · set y := T.nodeLabel p
      obtain ⟨hy2, hyn⟩ : 2 ≤ y ∧ y ≤ n := by
        obtain ⟨h1, h2⟩ := nodeLabel_bounds T hp_nl
        have hne1 : y ≠ 1 := fun h ↦ hp_root ((nodeLabel_eq_one_iff T hp_nl).mp h); omega
      obtain ⟨c₁, c₂, _, hch, hmin_ne, hmin_p, _⟩ := internal_children_spec T hp_nl hp_root
      have hu_ch : u = c₁ ∨ u = c₂ := by
        have hm : u ∈ T.children p := (T.mem_children_iff).mpr ⟨hu, rfl⟩
        rwa [hch, Finset.mem_insert, Finset.mem_singleton] at hm
      by_cases hcase : T.minTaxon u = y
      · have hpos_eq : (posOfNode v (φ u)).val - 1 = secondIdx v.1 (y - 1) := by
          rw [hv1, hpos_φ]; have hp_nol : T.nodeOfLabel y = p := nodeOfLabel_nodeLabel T hp_nl
          obtain ⟨c_m, hcm, hmin_cm, hpy⟩ := ltsPath_spec T (by omega : 1 ≤ y) hyn
          rw [hp_nol, hch] at hcm; simp only [Finset.mem_insert, Finset.mem_singleton] at hcm
          have hcm_eq : c_m = u := by
            rcases hu_ch with rfl | rfl <;> rcases hcm with rfl | rfl
            · rfl
            · exact absurd (hmin_cm.trans hcase.symm) hmin_ne.symm
            · exact absurd (hmin_cm.trans hcase.symm) hmin_ne
            · rfl
          rw [hcm_eq] at hpy; by_cases hu_lt : u.val < n
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu_lt h)]
            have huy := minTaxon_leaf_of_lt T hu_lt; have hleaf_u := T.children_leaf_eq_empty hu_lt
            have hlts_y : T.lts y = [] := by
              dsimp [PhylogeneticTree.lts_def]; rw [hpy, PhylogeneticTree.minDescPath_def]
              rw [dite_eq_right_iff.mpr (fun h ↦ by rw [hleaf_u] at h; simp at h)]; rfl
            rw [← huy, hcase, secondIdx_encodeVec_eq T (by omega) hyn,
              secondIdx_encodeVec_eq T (by omega) (by omega), hlts_y,
              length_flatMap_range'_pred hy2]
            simp only [List.length_append, List.length_singleton, List.length_nil]; omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu_lt)]
            obtain ⟨t, ht⟩ := minDescPath_nonleaf_map_cons T (by omega : n ≤ u.val)
            have hlts_y : T.lts y = [] ++ T.nodeLabel u :: t := by
              dsimp [PhylogeneticTree.lts_def]; rw [hpy]; exact ht
            obtain ⟨h1u, h2u⟩ := nodeLabel_bounds T (by omega : n ≤ u.val)
            have hy_lt_u : y < T.nodeLabel u := by
              have := minTaxon_lt_nodeLabel_of_internal T (by omega : n ≤ u.val) hu; omega
            rw [firstIdx_of_lts_prefix T (by omega) hyn (by omega) h2u (by omega) hlts_y (by simp),
              secondIdx_encodeVec_eq T (by omega) (by omega)]
            simp only [List.length_cons, List.length_nil]; rw [length_flatMap_range'_pred hy2]
            simp only [List.length_append, List.length_singleton]; omega
        exact (((decodeParentAt_spec v (by omega)).2.2 _).mpr
          (Or.inr ⟨y, hy2, hyn, rfl, Or.inr hpos_eq⟩)).symm
      · have hmin_u_p : T.minTaxon u = T.minTaxon p := by rcases hu_ch with rfl | rfl <;> omega
        have hu_mc : u = T.minChild p :=
          eq_minChild_of_minTaxon_eq T hp_nl ((T.mem_children_iff).mpr ⟨hu, rfl⟩) hmin_u_p
        set i := T.minTaxon p; have hi1 : 1 ≤ i := T.one_le_minTaxon p
        have hiy : i < y := by have := minTaxon_lt_nodeLabel_of_internal T hp_nl hp_root; omega
        obtain ⟨c_max, _, _, hpi⟩ := ltsPath_spec T hi1 (by omega : i ≤ n)
        have hp_in_drop : p ∈ (T.minDescPath c_max).dropLast := by
          obtain ⟨hiff, _⟩ := mem_lts_iff T hi1 (by omega)
          have hmem_lts : y ∈ T.lts i := hiff.mpr ⟨p, hp_nl, hp_root, rfl, rfl⟩
          dsimp [PhylogeneticTree.lts_def] at hmem_lts; rw [hpi] at hmem_lts
          obtain ⟨w, hw, hw_lbl⟩ := List.mem_map.mp hmem_lts
          rwa [← nodeLabel_inj T (mem_dropLast_minDescPath_nonleaf T c_max w hw) hp_nl hw_lbl]
        obtain ⟨pre_p, post_p, hdecomp_p⟩ := minDescPath_succ_of_mem_dropLast T hp_in_drop
        rw [← hu_mc] at hdecomp_p
        have hpos_eq : (posOfNode v (φ u)).val - 1 = firstIdx v.1 y := by
          rw [hv1, hpos_φ]; by_cases hu_lt : u.val < n
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu_lt h)]
            have hui := minTaxon_leaf_of_lt T hu_lt; have hpost_nil : post_p = [] := by
              cases hpost : post_p with
              | nil => rfl
              | cons z zs =>
                exfalso; have hlast := getLast_minDescPath T c_max
                have hu_in_drop : u ∈ (T.minDescPath c_max).dropLast := by
                  rw [hdecomp_p, hpost]
                  have : pre_p ++ p :: u :: z :: zs = (pre_p ++ [p, u]) ++ z :: zs := by
                    simp [List.append_assoc]
                  rw [this, List.dropLast_append_of_ne_nil (by simp)]; simp
                have hne_last := nodup_dropLast_last_ne (nodup_minDescPath T c_max)
                  (minDescPath_ne_nil T c_max) hu_in_drop
                apply hne_last; rw [hlast]; ext; dsimp; omega
            have hlts_i : T.lts i = pre_p.map T.nodeLabel ++ y :: [] := by
              dsimp [PhylogeneticTree.lts_def]; rw [hpi, hdecomp_p, hpost_nil]
              simp [List.dropLast_append_of_ne_nil, y]
            have hnot_prep : y ∉ pre_p.map T.nodeLabel := by
              intro hm; have hnd_lts := (mem_lts_iff T (k := 0) hi1 (by omega)).2
              rw [hlts_i, List.nodup_append] at hnd_lts
              exact hnd_lts.2.2 y hm y List.mem_cons_self rfl
            rw [← hui, hmin_u_p,
              firstIdx_of_lts_prefix T hi1 (by omega) hy2 hyn (by omega) hlts_i hnot_prep]
            have hsec_i := secondIdx_encodeVec_eq T hi1 (by omega); rw [hlts_i] at hsec_i
            simp only [List.length_cons, List.length_append, List.length_nil] at hsec_i ⊢; omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu_lt)]
            have hpost_ne : post_p ≠ [] := fun hnil ↦ by
              rw [hnil] at hdecomp_p; have hnd := nodup_minDescPath T c_max; rw [hdecomp_p] at hnd
              have hu_mem : u ∈ (T.minDescPath c_max).dropLast ++
                  [(T.minDescPath c_max).getLast (minDescPath_ne_nil T c_max)] := by
                rw [List.dropLast_append_getLast, hdecomp_p]; simp
              rw [List.mem_append, List.mem_singleton] at hu_mem
              rcases hu_mem with h1 | h2
              · rw [hdecomp_p] at h1
                simp only [List.dropLast_append_of_ne_nil (by simp : [p, u] ≠ []),
                  List.dropLast_cons_of_ne_nil (by simp : [u] ≠ []), List.dropLast_singleton,
                  List.mem_append, List.mem_singleton] at h1
                rcases h1 with hpre | hpu
                · rw [List.nodup_append] at hnd; exact hnd.2.2 u hpre u (by simp) rfl
                · have hlt_p := T.depth_parent_lt u hu; change T.depth p < T.depth u at hlt_p
                  rw [hpu] at hlt_p; exact Nat.lt_irrefl _ hlt_p
              · have hgl := getLast_minDescPath T c_max
                have heq_gl : (T.minDescPath c_max).getLast (by rw [hdecomp_p]; simp) =
                    ⟨T.minTaxon c_max - 1, by
                      have := T.one_le_minTaxon c_max; have := T.minTaxon_le_n c_max; omega⟩ := hgl
                rw [heq_gl] at h2; have := congrArg Fin.val h2; dsimp at this; omega
            have hlts_i : ∃ t, T.lts i = pre_p.map T.nodeLabel ++ y :: T.nodeLabel u :: t := by
              dsimp [PhylogeneticTree.lts_def]; rw [hpi, hdecomp_p]
              cases hpost : post_p with
              | nil => exact absurd hpost hpost_ne
              | cons z zs => refine ⟨(z :: zs).dropLast.map T.nodeLabel, ?_⟩
                             simp [List.dropLast_append_of_ne_nil, y]
            obtain ⟨t, ht⟩ := hlts_i; have hnot_prep : y ∉ pre_p.map T.nodeLabel := by
              intro hm; have hnd_lts := (mem_lts_iff T (k := 0) hi1 (by omega)).2
              rw [ht, List.nodup_append] at hnd_lts; exact hnd_lts.2.2 y hm y List.mem_cons_self rfl
            have ht' : T.lts i = (pre_p.map T.nodeLabel ++ [y]) ++ T.nodeLabel u :: t := by
              rw [ht]; simp [List.append_assoc]
            have hnot_u : T.nodeLabel u ∉ pre_p.map T.nodeLabel ++ [y] := by
              intro hm; have hnd_lts := (mem_lts_iff T (k := 0) hi1 (by omega)).2
              rw [ht, List.nodup_append, List.nodup_cons] at hnd_lts
              simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with h1 | h2
              · exact hnd_lts.2.2 _ h1 _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
              · exact hnd_lts.2.1.1 (h2 ▸ List.mem_cons_self)
            obtain ⟨h1u, h2u⟩ := nodeLabel_bounds T (by omega : n ≤ u.val)
            have hiu : i ≤ T.nodeLabel u - 1 := by
              have := minTaxon_lt_nodeLabel_of_internal T (by omega : n ≤ u.val) hu; omega
            rw [firstIdx_of_lts_prefix T hi1 (by omega) hy2 hyn (by omega) ht hnot_prep,
              firstIdx_of_lts_prefix T hi1 (by omega) (by omega) h2u hiu ht' hnot_u]
            simp only [List.length_append, List.length_singleton]; omega
        exact (((decodeParentAt_spec v (by omega)).2.2 _).mpr
          (Or.inr ⟨y, hy2, hyn, rfl, Or.inl hpos_eq⟩)).symm

private theorem minDescPath_equivariant {n : ℕ} (T₁ T₂ : PhylogeneticTree n)
    (φ : Fin (2 * n) ≃ Fin (2 * n))
    (hch : ∀ u, T₂.children (φ u) = (T₁.children u).map ⟨φ, φ.injective⟩)
    (hmin : ∀ u, T₂.minTaxon (φ u) = T₁.minTaxon u)
    (hnl : ∀ u, n ≤ u.val ↔ n ≤ (φ u).val) (c : Fin (2 * n)) :
    T₂.minDescPath (φ c) = (T₁.minDescPath c).map φ := by
  rw [PhylogeneticTree.minDescPath_def]; conv_rhs => rw [PhylogeneticTree.minDescPath_def]
  by_cases hne : (T₁.children c).Nonempty
  · have hne2 : (T₂.children (φ c)).Nonempty := by rw [hch c]; exact Finset.map_nonempty.mpr hne
    rw [dite_eq_left hne2]; conv_rhs => rw [dite_eq_left hne, List.map_cons]
    have hc_nl : n ≤ c.val := by
      by_contra hlt; have := T₁.children_leaf_eq_empty (by omega : c.val < n); simp [this] at hne
    have hmc_eq : T₂.minChild (φ c) = φ (T₁.minChild c) := by
      have hm2 := T₂.minChild_mem_children hne2
      rw [hch c] at hm2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hm2
      obtain ⟨w, hw, hw_eq⟩ := hm2; have hmin_eq : T₁.minTaxon w = T₁.minTaxon c := by
        rw [← hmin w, hw_eq, minTaxon_minChild T₂ ((hnl c).mp hc_nl), hmin c]
      rw [← hw_eq, eq_minChild_of_minTaxon_eq T₁ hc_nl hw hmin_eq]
    rw [hmc_eq, minDescPath_equivariant T₁ T₂ φ hch hmin hnl (T₁.minChild c)]
  · have hne2 : ¬ (T₂.children (φ c)).Nonempty := by rw [hch c]; simp [hne]
    rw [dite_eq_right hne2]; conv_rhs => rw [dite_eq_right hne]; simp
termination_by 2 * n - T₁.depth c
decreasing_by exact depth_minChild_lt T₁ hne

/-- Two rooted binary phylogenetic trees have equal encoding vectors if and only if they are
leaf-isomorphic (`Theorem 1`, `appendix.tex` lines 15–18). -/
theorem encode_eq_iff_iso {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    T₁.encode = T₂.encode ↔ PhylogeneticTree.Iso T₁ T₂ := by
  refine ⟨fun h ↦ PhylogeneticTree.Iso.trans (PhylogeneticTree.Iso.symm (decode_encode_iso T₁))
      (h ▸ decode_encode_iso T₂), ?_⟩
  rintro ⟨φ, hleaf, hroot, hpar⟩; apply TreeRepresentation.ext
  have hanc : ∀ u w, T₁.IsAncestor u w ↔ T₂.IsAncestor (φ u) (φ w) := fun u w ↦ ⟨fun h ↦ by
    induction h with
    | refl => exact PhylogeneticTree.IsAncestor.refl
    | @parent y hy _ ih =>
      have hne : φ y ≠ T₂.root := fun heq ↦ hy (φ.injective (heq.trans hroot.symm))
      rw [hpar y hy] at ih; exact PhylogeneticTree.IsAncestor.parent hne ih,
    fun h ↦ by
    generalize h1 : φ u = u', h2 : φ w = w' at h
    induction h generalizing u w with
    | refl => exact (φ.injective (h1.trans h2.symm)) ▸ PhylogeneticTree.IsAncestor.refl
    | @parent y' hy' _ ih =>
      have hy_ne : φ.symm y' ≠ T₁.root :=
        fun heq ↦ hy' (by rw [← hroot, ← heq, Equiv.apply_symm_apply])
      have hp_eq : φ (T₁.parent (φ.symm y')) = T₂.parent y' := by
        rw [hpar _ hy_ne, Equiv.apply_symm_apply]
      have hw_eq : w = φ.symm y' := φ.injective (h2.trans (Equiv.apply_symm_apply φ y').symm)
      rw [hw_eq]; exact PhylogeneticTree.IsAncestor.parent hy_ne
        (ih u (T₁.parent (φ.symm y')) h1 hp_eq)⟩
  have hclade : ∀ u, T₂.clade (φ u) = T₁.clade u := fun u ↦ by
    ext i; simp only [PhylogeneticTree.mem_clade_iff, hanc, hleaf]
  have hmin : ∀ u, T₂.minTaxon (φ u) = T₁.minTaxon u := fun u ↦ by
    simp [PhylogeneticTree.minTaxon_def, hclade]
  have hch : ∀ u, T₂.children (φ u) = (T₁.children u).map ⟨φ, φ.injective⟩ := fun u ↦ by
    ext c'
    simp only [PhylogeneticTree.mem_children_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hcr, hpar'⟩ ↦ ⟨φ.symm c', ⟨fun h ↦ hcr (by rw [← hroot, ← h,
      Equiv.apply_symm_apply]), φ.injective (by rw [hpar _ (fun h ↦ hcr (by rw [← hroot, ← h,
      Equiv.apply_symm_apply])), Equiv.apply_symm_apply, hpar'])⟩, Equiv.apply_symm_apply φ c'⟩,
      fun ⟨c, ⟨hcr, hpe⟩, hce⟩ ↦ ⟨fun h ↦ hcr (φ.injective (hce.trans (h.trans hroot.symm))),
        hce ▸ hpe ▸ (hpar c hcr).symm⟩⟩
  have hlbl : ∀ u, T₂.nodeLabel (φ u) = T₁.nodeLabel u := fun u ↦ by
    dsimp [PhylogeneticTree.nodeLabel_def]; split_ifs with h2 h1 h1'
    · congr 1; rw [hch u]; ext x
      simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hx⟩ ↦ ⟨w, hw, (hmin w).symm.trans hx⟩,
        fun ⟨w, hw, hx⟩ ↦ ⟨φ w, ⟨w, hw, rfl⟩, (hmin w).trans hx⟩⟩
    · exfalso; rw [hch u] at h2; exact h1 (Finset.map_nonempty.mp h2)
    · exfalso; apply h2; rw [hch u]; exact Finset.map_nonempty.mpr h1'
    · rfl
  have hφ_nl : ∀ u, n ≤ u.val ↔ n ≤ (φ u).val := fun u ↦ ⟨fun hu ↦ by
    by_contra hlt; have := hleaf ⟨(φ u).val, by omega⟩
    have hu_eq : u = ⟨(φ u).val, by omega⟩ := φ.injective (this.symm.trans (Fin.ext rfl))
    rw [hu_eq] at hu; dsimp at hu; omega,
    fun hφu ↦ by
    by_contra hlt; have := hleaf ⟨u.val, by omega⟩
    have heq : φ u = ⟨u.val, by omega⟩ := this; rw [heq] at hφu; dsimp at hφu; omega⟩
  dsimp [PhylogeneticTree.encode, PhylogeneticTree.encodeVec_def]
  congr 1; apply List.flatMap_congr; intro i hi; obtain ⟨hi1, hin⟩ := List.mem_range'_1.mp hi
  congr 1; obtain ⟨c₁, hc₁, hmin₁, hp₁⟩ := ltsPath_spec T₁ hi1 (by omega)
  obtain ⟨c₂, hc₂, hmin₂, hp₂⟩ := ltsPath_spec T₂ hi1 (by omega)
  have hnol : T₂.nodeOfLabel i = φ (T₁.nodeOfLabel i) := by
    obtain ⟨hnl1, hlbl1⟩ := nodeOfLabel_spec T₁ hi1 (by omega)
    obtain ⟨hnl2, hlbl2⟩ := nodeOfLabel_spec T₂ hi1 (by omega)
    exact nodeLabel_inj T₂ hnl2 ((hφ_nl _).mp hnl1) (hlbl2.trans ((hlbl _).trans hlbl1).symm)
  have hc2_eq : c₂ = φ c₁ := by
    have hc1' : φ c₁ ∈ T₂.children (T₂.nodeOfLabel i) := by
      rw [hnol, hch]; exact Finset.mem_map.mpr ⟨c₁, hc₁, rfl⟩
    by_contra hne; exact disjoint_clade_absurd T₂ (clade_disjoint_of_ne_children T₂ hc₂ hc1' hne)
      (hmin₂ ▸ minTaxon_mem_clade_image T₂ c₂)
      (((hmin c₁).trans hmin₁) ▸ minTaxon_mem_clade_image T₂ (φ c₁))
  dsimp [PhylogeneticTree.lts_def]
  rw [hp₁, hp₂, hc2_eq, minDescPath_equivariant T₁ T₂ φ hch hmin hφ_nl]
  simp only [List.tail_cons, ← List.map_dropLast, List.map_map]
  exact List.map_congr_left (fun w _ ↦ (hlbl w).symm)

/-- Canonical bijection between leaf-isomorphism classes of rooted binary phylogenetic trees on
`n ≥ 1` taxa and `TreeRepresentation n` (`Theorem 1`). -/
noncomputable def phylogeneticTreeQuotEquiv (n : ℕ) (hn : 1 ≤ n) :
    Quotient (PhylogeneticTree.isoSetoid n) ≃ TreeRepresentation n where
  toFun := Quotient.lift PhylogeneticTree.encode (fun _ _ h ↦ (encode_eq_iff_iso _ _).mpr h)
  invFun v := Quotient.mk (PhylogeneticTree.isoSetoid n) (decode v)
  left_inv q :=
    Quotient.inductionOn q (fun T ↦ Quotient.sound (by have := hn; exact decode_encode_iso T))
  right_inv v := encode_decode v

/-- In `decode v`, the non-leaf vertex `⟨n + x - 1, _⟩` carries label `x` (`1 ≤ x ≤ n`). -/
theorem decode_nodeLabel_internal {n : ℕ} (v : TreeRepresentation n) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    (decode v).nodeLabel ⟨n + x - 1, by omega⟩ = x :=
  decode_nodeLabel v hx1 hxn

/-- In `decode v`, the unique non-leaf vertex of label `x` (`1 ≤ x ≤ n`) is `⟨n + x - 1, _⟩`. -/
theorem decode_nodeOfLabel_eq {n : ℕ} (v : TreeRepresentation n) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    (decode v).nodeOfLabel x = ⟨n + x - 1, by omega⟩ := by
  have h := nodeOfLabel_nodeLabel (decode v) (u := ⟨n + x - 1, by omega⟩) (by dsimp; omega)
  rwa [decode_nodeLabel v hx1 hxn] at h

end EncodingAndBijection

end Papers.arxiv_2405_07110
