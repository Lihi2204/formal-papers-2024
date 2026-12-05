module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hagelstein, Blanca Radillo-Murguia,
   Alex Stokolos, "Remarks on the construction of $K_\sigma$ sets associated to trees not
   satisfying a separation condition", arXiv:2409.12280, https://arxiv.org/abs/2409.12280.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12280.TreesBasic

/-!
# Splitting Numbers, Lacunarity, Pruned Trees, and Sticky Maps

This module formalizes under standard Lean axioms splitting vertices, splitting numbers,
lacunary orders, pruned trees, and sticky maps from Section 2 and Section 3 of Hagelstein,
Radillo-Murguia, and Stokolos (`arXiv:2409.12280`).

## Main declarations

* `Papers.arxiv_2409_12280.IsSplittingVertex`, `Papers.arxiv_2409_12280.splitRay`,
  `Papers.arxiv_2409_12280.splitSubtree`, `Papers.arxiv_2409_12280.splitVertex`,
  `Papers.arxiv_2409_12280.splitTree`:
  splitting vertices and `ℕ∞`-valued splitting numbers with exact recursive evaluation formulas.
* `Papers.arxiv_2409_12280.IsLacunaryAtMost`, `Papers.arxiv_2409_12280.IsLacunaryOrder`,
  `Papers.arxiv_2409_12280.IsPruned`, `Papers.arxiv_2409_12280.IsPrunedUnqualified`:
  lacunary order of subtrees, the bound $\mathrm{split}(\mathscr{T}) \le N$, and pruned trees.
* `Papers.arxiv_2409_12280.IsStickyMap`, `Papers.arxiv_2409_12280.IsStickyMapInto`,
  `Papers.arxiv_2409_12280.IsStickySubtypeMap`, `Papers.arxiv_2409_12280.extendTruncMap`:
  sticky maps on truncated binary trees and prefix-preservation properties.

## Source correspondence

* Section 2 (`p51f.tex`, lines 210–225) and the tree-map setup of the main theorem (`p51f.tex`,
  line 240) in `arXiv:2409.12280`.

## Formalization Notes

* In Section 2 (`p51f.tex`, line 218), the definition of a pruned tree omits the splitting-vertex
  qualifier present in Bateman (2009) (`IsSplittingVertex`). Both `IsPruned` (with the
  splitting-vertex qualifier) and `IsPrunedUnqualified` (the literal wording without that
  qualifier) are defined here for downstream analysis.
-/

@[expose] public section

namespace Papers.arxiv_2409_12280

/-! ### 4. Splitting Vertices and Splitting Numbers -/

/-- A vertex `v` splits in `T` (is a splitting vertex of `T`) if `v` and both of its children
`child 0 v` and `child 1 v` lie in `T`. -/
def IsSplittingVertex (T : Set BinaryVertex) (v : BinaryVertex) : Prop :=
  v ∈ T ∧ child 0 v ∈ T ∧ child 1 v ∈ T

theorem isSplittingVertex_def (T : Set BinaryVertex) (v : BinaryVertex) :
    IsSplittingVertex T v ↔ v ∈ T ∧ child 0 v ∈ T ∧ child 1 v ∈ T := Iff.rfl
@[simp] theorem isSplittingVertex_iff {T : Set BinaryVertex} {v : BinaryVertex} :
    IsSplittingVertex T v ↔ v ∈ T ∧ child 0 v ∈ T ∧ child 1 v ∈ T := Iff.rfl

theorem IsSplittingVertex.mono {S T : Set BinaryVertex} {v : BinaryVertex} (hST : S ⊆ T)
    (h : IsSplittingVertex S v) : IsSplittingVertex T v := ⟨hST h.1, hST h.2.1, hST h.2.2⟩

/-- The splitting number $\mathrm{split}(R) \in \mathbb{N}_\infty$ of a ray `R` in `T`. -/
noncomputable def splitRay (T : Set BinaryVertex) (R : Set BinaryVertex) : ℕ∞ :=
  {u ∈ R | IsSplittingVertex T u}.encard

theorem splitRay_def (T : Set BinaryVertex) (R : Set BinaryVertex) :
    splitRay T R = {u ∈ R | IsSplittingVertex T u}.encard := rfl

/-- The splitting number $\mathrm{split}_{\mathscr{S}}(v)$ of `v` with respect to `S`. -/
noncomputable def splitSubtree (S : Set BinaryVertex) (v : BinaryVertex) : ℕ∞ :=
  ⨅ R ∈ raysIn S v, splitRay S R

theorem splitSubtree_def (S : Set BinaryVertex) (v : BinaryVertex) :
    splitSubtree S v = ⨅ R ∈ raysIn S v, splitRay S R := rfl

/-- The splitting number $\mathrm{split}(v)$ of `v` in `T`. -/
noncomputable def splitVertex (T : Set BinaryVertex) (v : BinaryVertex) : ℕ∞ :=
  ⨆ S ∈ {S : Set BinaryVertex | S ⊆ T ∧ IsRootedSubtree S v}, splitSubtree S v

theorem splitVertex_def (T : Set BinaryVertex) (v : BinaryVertex) :
    splitVertex T v =
      ⨆ S ∈ {S : Set BinaryVertex | S ⊆ T ∧ IsRootedSubtree S v}, splitSubtree S v := rfl

/-- The splitting number $\mathrm{split}(\mathscr{T}) = \sup_{v \in \mathscr{T}} \mathrm{split}(v)$
of a tree `T`. -/
noncomputable def splitTree (T : Set BinaryVertex) : ℕ∞ := ⨆ v ∈ T, splitVertex T v

theorem splitTree_def (T : Set BinaryVertex) :
    splitTree T = ⨆ v ∈ T, splitVertex T v := rfl

theorem splitVertex_of_notMem {T : Set BinaryVertex} {v : BinaryVertex} (hv : v ∉ T) :
    splitVertex T v = 0 := by
  rw [splitVertex_def]
  have hemp : {S : Set BinaryVertex | S ⊆ T ∧ IsRootedSubtree S v} = ∅ := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hST hS ↦ hv (hST hS.1)
  simp [hemp]

theorem splitVertex_mono_set {S T : Set BinaryVertex} (hST : S ⊆ T) (v : BinaryVertex) :
    splitVertex S v ≤ splitVertex T v := biSup_mono fun _ ⟨hUS, hU⟩ ↦ ⟨hUS.trans hST, hU⟩

theorem splitTree_mono {S T : Set BinaryVertex} (hST : S ⊆ T) :
    splitTree S ≤ splitTree T := by
  rw [splitTree_def]
  exact iSup₂_le fun v hv ↦ (splitVertex_mono_set hST v).trans (le_iSup₂_of_le v (hST hv) le_rfl)

private def branchSubtree (S : Set BinaryVertex) (v : BinaryVertex) (b : Fin 2) :
    Set BinaryVertex := {u ∈ S | (child b v).bits <+: u.bits}

private lemma isRootedSubtree_branchSubtree {S : Set BinaryVertex} {v : BinaryVertex} {b : Fin 2}
    (hS : IsRootedSubtree S v) (hb : child b v ∈ S) :
    IsRootedSubtree (branchSubtree S v b) (child b v) := by
  rw [isRootedSubtree_iff_prefix] at hS ⊢
  refine ⟨⟨hb, List.prefix_refl _⟩, fun u ⟨huS, hbu⟩ ↦ ⟨hbu, fun w hbw hwu ↦ ?_⟩⟩
  exact ⟨(hS.2 u huS).2 w ((isChild_child b v).isPrefix.trans hbw) hwu, hbw⟩

private lemma isRootedSubtree_insert_child {S₀ : Set BinaryVertex} {v : BinaryVertex} {b : Fin 2}
    (hS₀ : IsRootedSubtree S₀ (child b v)) : IsRootedSubtree (insert v S₀) v := by
  rw [isRootedSubtree_iff_prefix] at hS₀ ⊢
  refine ⟨Set.mem_insert v S₀, ?_⟩
  rintro u (rfl | hu)
  · refine ⟨List.prefix_refl _, fun w hvw hwv ↦ ?_⟩
    rw [eq_of_isPrefix_antisymm hvw hwv]
    exact Set.mem_insert _ S₀
  · refine ⟨(isChild_child b v).isPrefix.trans (hS₀.2 u hu).1, fun w hvw hwu ↦ ?_⟩
    by_cases hlen : w.bits.length ≤ v.bits.length
    · have hw : w = v := eq_of_isPrefix_of_height_eq hwu
        ((isChild_child b v).isPrefix.trans (hS₀.2 u hu).1)
        (le_antisymm (by simpa [height_def] using hlen) (by simpa [height_def] using hvw.length_le))
      simp [hw]
    · have hbw_len : (child b v).bits.length ≤ w.bits.length := by simp; omega
      exact Set.mem_insert_of_mem v
        ((hS₀.2 u hu).2 w (isPrefix_of_isPrefix_of_length_le (hS₀.2 u hu).1 hwu hbw_len) hwu)

private lemma isRootedSubtree_insert_union {S₀ S₁ : Set BinaryVertex} {v : BinaryVertex}
    (hS₀ : IsRootedSubtree S₀ (child 0 v)) (hS₁ : IsRootedSubtree S₁ (child 1 v)) :
    IsRootedSubtree (insert v (S₀ ∪ S₁)) v := by
  rw [isRootedSubtree_iff_prefix] at hS₀ hS₁ ⊢
  refine ⟨Set.mem_insert v _, ?_⟩
  rintro u (rfl | hu | hu)
  · refine ⟨List.prefix_refl _, fun w hvw hwv ↦ ?_⟩
    rw [eq_of_isPrefix_antisymm hvw hwv]
    exact Set.mem_insert _ _
  · refine ⟨(isChild_child 0 v).isPrefix.trans (hS₀.2 u hu).1, fun w hvw hwu ↦ ?_⟩
    by_cases hlen : w.bits.length ≤ v.bits.length
    · have hw : w = v := eq_of_isPrefix_of_height_eq hwu
        ((isChild_child 0 v).isPrefix.trans (hS₀.2 u hu).1)
        (le_antisymm (by simpa [height_def] using hlen) (by simpa [height_def] using hvw.length_le))
      simp [hw]
    · have hbw_len : (child 0 v).bits.length ≤ w.bits.length := by simp; omega
      exact Set.mem_insert_of_mem v (Or.inl
        ((hS₀.2 u hu).2 w (isPrefix_of_isPrefix_of_length_le (hS₀.2 u hu).1 hwu hbw_len) hwu))
  · refine ⟨(isChild_child 1 v).isPrefix.trans (hS₁.2 u hu).1, fun w hvw hwu ↦ ?_⟩
    by_cases hlen : w.bits.length ≤ v.bits.length
    · have hw : w = v := eq_of_isPrefix_of_height_eq hwu
        ((isChild_child 1 v).isPrefix.trans (hS₁.2 u hu).1)
        (le_antisymm (by simpa [height_def] using hlen) (by simpa [height_def] using hvw.length_le))
      simp [hw]
    · have hbw_len : (child 1 v).bits.length ≤ w.bits.length := by simp; omega
      exact Set.mem_insert_of_mem v (Or.inr
        ((hS₁.2 u hu).2 w (isPrefix_of_isPrefix_of_length_le (hS₁.2 u hu).1 hwu hbw_len) hwu))

private lemma not_child_prefix_other {v u : BinaryVertex} {b₁ b₂ : Fin 2} (hne : b₁ ≠ b₂)
    (h1 : (child b₁ v).bits <+: u.bits) (h2 : (child b₂ v).bits <+: u.bits) : False :=
  hne (child_inj.mp (eq_of_isPrefix_of_height_eq h1 h2 (by simp))).1

private lemma rootedSubtree_eq_branches {S : Set BinaryVertex} {v : BinaryVertex}
    (hS : IsRootedSubtree S v) :
    S = insert v (branchSubtree S v 0 ∪ branchSubtree S v 1) := by
  rw [isRootedSubtree_iff_prefix] at hS; ext u
  simp only [branchSubtree, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro huS; obtain ⟨t, ht⟩ := (hS.2 u huS).1
    cases t with
    | nil => exact Or.inl (BinaryVertex.ext (by simpa using ht.symm))
    | cons b rest =>
      right; fin_cases b <;> [exact Or.inl ⟨huS, rest, by simpa using ht⟩;
        exact Or.inr ⟨huS, rest, by simpa using ht⟩]
  · rintro (rfl | ⟨huS, _⟩ | ⟨huS, _⟩) <;> [exact hS.1; exact huS; exact huS]

private lemma isRayIn_singleton_iff {v : BinaryVertex} {R : Set BinaryVertex} :
    IsRayIn {v} v R ↔ R = {v} := by
  rw [isRayIn_iff_exists_leaf (isRootedSubtree_singleton v) ⟨height v, by simp⟩]
  constructor
  · rintro ⟨w, hw, _, _, rfl⟩; rw [Set.mem_singleton_iff] at hw; subst hw; ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ eq_of_isPrefix_antisymm h2 h1,
      fun h ↦ by subst h; exact ⟨List.prefix_refl _, List.prefix_refl _⟩⟩
  · rintro rfl; refine ⟨v, rfl, List.prefix_refl _, fun b hb ↦ ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at hb; have := congrArg height hb; simp at this
    · ext u; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by subst h; exact ⟨List.prefix_refl _, List.prefix_refl _⟩,
        fun ⟨h1, h2⟩ ↦ eq_of_isPrefix_antisymm h2 h1⟩

private lemma splitSubtree_singleton (v : BinaryVertex) : splitSubtree {v} v = 0 := by
  have hrays : raysIn {v} v = {{v}} := by ext R; simp [isRayIn_singleton_iff]
  have hemp : {u ∈ ({v} : Set BinaryVertex) | IsSplittingVertex {v} u} = ∅ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isSplittingVertex_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl _ h0 _; have := congrArg height h0; simp at this
  rw [splitSubtree_def, hrays, iInf_singleton, splitRay_def, hemp, Set.encard_empty]

private lemma isRayIn_insert_branch_iff {S : Set BinaryVertex} {v : BinaryVertex}
    {R : Set BinaryVertex} (hS : IsRootedSubtree S v) (hchild : ∃ b : Fin 2, child b v ∈ S) :
    IsRayIn S v R ↔
      (child 0 v ∈ S ∧ ∃ R₀ ∈ raysIn (branchSubtree S v 0) (child 0 v), R = insert v R₀) ∨
      (child 1 v ∈ S ∧ ∃ R₁ ∈ raysIn (branchSubtree S v 1) (child 1 v), R = insert v R₁) := by
  constructor
  · intro hR
    rcases hR.2 with ⟨f, hf0, hf, rfl⟩ | ⟨m, f, hf0, hf, hleaf, rfl⟩
    · obtain ⟨b, hb⟩ := isChild_iff_exists.mp (hf0 ▸ hf 0)
      have hbS : child b v ∈ S := hb ▸ hR.1 ⟨1, rfl⟩
      let g : ℕ → BinaryVertex := fun j ↦ f (j + 1)
      have hgR : IsRayIn (branchSubtree S v b) (child b v) (Set.range g) :=
        ⟨fun _ ⟨j, hj⟩ ↦ ⟨hj ▸ hR.1 ⟨j + 1, rfl⟩,
          hj ▸ hb ▸ nat_chain_isPrefix (fun k ↦ hf (k + 1)) (Nat.zero_le j)⟩,
          Or.inl ⟨g, hb, fun k ↦ hf (k + 1), rfl⟩⟩
      have hrange : Set.range f = insert v (Set.range g) := by
        ext w; simp only [Set.mem_range, Set.mem_insert_iff]
        exact ⟨fun ⟨j, hj⟩ ↦ match j with
          | 0 => Or.inl (hj.symm.trans hf0)
          | k + 1 => Or.inr ⟨k, hj⟩,
          fun hw ↦ hw.elim (fun h ↦ ⟨0, hf0.trans h.symm⟩) fun ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩⟩
      fin_cases b <;> [exact Or.inl ⟨hbS, Set.range g, hgR, hrange⟩;
        exact Or.inr ⟨hbS, Set.range g, hgR, hrange⟩]
    · obtain ⟨b₀, hb₀⟩ := hchild
      cases m with
      | zero => exact False.elim (hleaf (child b₀ v) hb₀ (hf0 ▸ isChild_child b₀ v))
      | succ m' =>
        obtain ⟨b, hb⟩ := isChild_iff_exists.mp (hf0 ▸ hf 0)
        have hbS : child b v ∈ S := hb ▸ hR.1 ⟨(0 : Fin (m' + 1)).succ, rfl⟩
        let g : Fin (m' + 1) → BinaryVertex := fun j ↦ f j.succ
        have hgstep : ∀ j : Fin m', IsChild (g j.castSucc) (g j.succ) := fun j ↦ hf j.succ
        have hgR : IsRayIn (branchSubtree S v b) (child b v) (Set.range g) :=
          ⟨fun _ ⟨j, hj⟩ ↦ ⟨hj ▸ hR.1 ⟨j.succ, rfl⟩,
            hj ▸ hb ▸ fin_chain_isPrefix hgstep (Fin.zero_le j)⟩,
            Or.inr ⟨m', g, hb, hgstep, fun w hw ↦ hleaf w hw.1, rfl⟩⟩
        have hrange : Set.range f = insert v (Set.range g) := by
          ext w; simp only [Set.mem_range, Set.mem_insert_iff]
          exact ⟨fun ⟨j, hj⟩ ↦ Fin.cases (fun h ↦ Or.inl (h.symm.trans hf0))
            (fun i h ↦ Or.inr ⟨i, h⟩) j hj,
            fun hw ↦ hw.elim (fun h ↦ ⟨0, hf0.trans h.symm⟩) fun ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩⟩
        fin_cases b <;> [exact Or.inl ⟨hbS, Set.range g, hgR, hrange⟩;
          exact Or.inr ⟨hbS, Set.range g, hgR, hrange⟩]
  · have lift_branch : ∀ (b : Fin 2) (_ : child b v ∈ S) (R' : Set BinaryVertex),
        IsRayIn (branchSubtree S v b) (child b v) R' → IsRayIn S v (insert v R') := by
      intro b _ R' hR'
      have hR'_S : IsRayIn S (child b v) R' := by
        refine ⟨fun u hu ↦ (hR'.1 hu).1, ?_⟩
        rcases hR'.2 with hinf | ⟨m, g, hg0, hgstep, hgleaf, rfl⟩
        · exact Or.inl hinf
        · refine Or.inr ⟨m, g, hg0, hgstep, fun w hwS hc ↦ ?_, rfl⟩
          exact hgleaf w ⟨hwS,
            (hg0 ▸ fin_chain_isPrefix hgstep (Fin.zero_le (Fin.last m))).trans hc.isPrefix⟩ hc
      exact isRayIn_of_isRayIn_child (isChild_child b v) hS.1 hR'_S
    rintro (⟨hb0, R₀, hR₀, rfl⟩ | ⟨hb1, R₁, hR₁, rfl⟩)
    · exact lift_branch 0 hb0 R₀ hR₀
    · exact lift_branch 1 hb1 R₁ hR₁

private lemma isSplittingVertex_branchSubtree_iff {S : Set BinaryVertex} {v u : BinaryVertex}
    {b : Fin 2} (hu : u ∈ branchSubtree S v b) :
    IsSplittingVertex (branchSubtree S v b) u ↔ IsSplittingVertex S u := by
  simp only [branchSubtree, isSplittingVertex_iff, Set.mem_ofPred_eq] at hu ⊢
  exact ⟨fun ⟨⟨huS, _⟩, ⟨h0, _⟩, ⟨h1, _⟩⟩ ↦ ⟨huS, h0, h1⟩,
    fun ⟨huS, h0, h1⟩ ↦ ⟨⟨huS, hu.2⟩, ⟨h0, hu.2.trans (isChild_child 0 u).isPrefix⟩,
      ⟨h1, hu.2.trans (isChild_child 1 u).isPrefix⟩⟩⟩

private lemma splitRay_insert_of_not_split {S : Set BinaryVertex} {v : BinaryVertex} {b : Fin 2}
    {R' : Set BinaryVertex} (hnot : ¬ IsSplittingVertex S v) (hR' : R' ⊆ branchSubtree S v b) :
    splitRay S (insert v R') = splitRay (branchSubtree S v b) R' := by
  rw [splitRay_def, splitRay_def]; congr 1; ext u
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  exact ⟨fun ⟨hu, hsp⟩ ↦ hu.elim (fun h ↦ False.elim (hnot (h ▸ hsp)))
      fun h ↦ ⟨h, (isSplittingVertex_branchSubtree_iff (hR' h)).mpr hsp⟩,
    fun ⟨hu, hsp⟩ ↦ ⟨Or.inr hu, (isSplittingVertex_branchSubtree_iff (hR' hu)).mp hsp⟩⟩

private lemma splitRay_insert_of_split {S : Set BinaryVertex} {v : BinaryVertex} {b : Fin 2}
    {R' : Set BinaryVertex} (hsp_v : IsSplittingVertex S v) (hR' : R' ⊆ branchSubtree S v b) :
    splitRay S (insert v R') = splitRay (branchSubtree S v b) R' + 1 := by
  have hv_not : v ∉ {u ∈ R' | IsSplittingVertex (branchSubtree S v b) u} := fun ⟨hvR', _⟩ ↦ by
    have hlen := (hR' hvR').2.length_le; simp at hlen
  have hset : {u ∈ insert v R' | IsSplittingVertex S u} =
      insert v {u ∈ R' | IsSplittingVertex (branchSubtree S v b) u} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨fun ⟨hu, hsp⟩ ↦ hu.elim Or.inl
        fun h ↦ Or.inr ⟨h, (isSplittingVertex_branchSubtree_iff (hR' h)).mpr hsp⟩,
      fun hu ↦ hu.elim (fun h ↦ ⟨Or.inl h, h ▸ hsp_v⟩)
        fun ⟨h, hsp⟩ ↦ ⟨Or.inr h, (isSplittingVertex_branchSubtree_iff (hR' h)).mp hsp⟩⟩
  rw [splitRay_def, splitRay_def, hset, Set.encard_insert_of_notMem hv_not]

private lemma enat_biInf_add_one {α : Type*} (A : Set α) (f : α → ℕ∞) :
    (⨅ x ∈ A, (f x + 1)) = (⨅ x ∈ A, f x) + 1 := by
  apply le_antisymm
  · rcases A.eq_empty_or_nonempty with rfl | ⟨_, _⟩
    · simp
    · by_cases htop : ∀ x ∈ A, f x = ⊤
      · have h1 : (⨅ x ∈ A, f x) = ⊤ :=
          le_antisymm le_top (le_iInf₂ fun x hx ↦ by simp [htop x hx])
        simp [h1]
      · push Not at htop
        obtain ⟨x₁, hx₁, hne_top⟩ := htop
        have hlt : (⨅ x ∈ A, f x) < ⊤ :=
          (iInf₂_le x₁ hx₁).trans_lt (lt_top_iff_ne_top.mpr hne_top)
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
        have hex : ∃ x ∈ A, f x ≤ (k : ℕ∞) := by
          by_contra hall; push Not at hall
          have hge : ((k + 1 : ℕ) : ℕ∞) ≤ ⨅ x ∈ A, f x :=
            le_iInf₂ fun x hx ↦ Order.add_one_le_of_lt (hall x hx)
          rw [← hk] at hge; exact absurd hge (by norm_cast; omega)
        obtain ⟨x₂, hx₂, hfx₂⟩ := hex
        exact (iInf₂_le x₂ hx₂).trans (add_le_add_left (hk ▸ hfx₂) 1)
  · exact le_iInf₂ fun x hx ↦ add_le_add_left (iInf₂_le x hx) 1

private lemma splitSubtree_branch_add_one {S : Set BinaryVertex} {v : BinaryVertex} (b : Fin 2)
    (hsp_v : IsSplittingVertex S v) :
    (⨅ R ∈ raysIn (branchSubtree S v b) (child b v), splitRay S (insert v R)) =
      splitSubtree (branchSubtree S v b) (child b v) + 1 := by
  classical
  rw [splitSubtree_def, ← enat_biInf_add_one]
  refine congrArg sInf ?_
  ext y; simp only [Set.mem_range]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rw [iInf_eq_if] at hR ⊢
    split_ifs at hR ⊢ with hmem
    · rw [← hR, splitRay_insert_of_split hsp_v hmem.subset]
    · exact hR
  · rintro ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rw [iInf_eq_if] at hR ⊢
    split_ifs at hR ⊢ with hmem
    · rw [← hR, splitRay_insert_of_split hsp_v hmem.subset]
    · exact hR

private lemma splitSubtree_single_branch {S : Set BinaryVertex} {v : BinaryVertex} (b : Fin 2)
    (hS : IsRootedSubtree S v) (hnot : ¬ IsSplittingVertex S v) (hb : child b v ∈ S) :
    splitSubtree S v = splitSubtree (branchSubtree S v b) (child b v) := by
  rw [splitSubtree_def, splitSubtree_def]
  apply le_antisymm
  · refine le_iInf₂ fun R' hR' ↦ ?_
    rw [← splitRay_insert_of_not_split hnot hR'.subset]
    refine iInf₂_le (insert v R') ?_
    rw [mem_raysIn_iff, isRayIn_insert_branch_iff hS ⟨b, hb⟩]
    fin_cases b <;> [exact Or.inl ⟨hb, R', hR', rfl⟩; exact Or.inr ⟨hb, R', hR', rfl⟩]
  · refine le_iInf₂ fun R hR ↦ ?_
    rw [mem_raysIn_iff, isRayIn_insert_branch_iff hS ⟨b, hb⟩] at hR
    fin_cases b <;> rcases hR with ⟨hc0, R', hR', rfl⟩ | ⟨hc1, R', hR', rfl⟩
    · rw [splitRay_insert_of_not_split hnot hR'.subset]; exact iInf₂_le R' hR'
    · exact False.elim (hnot ⟨hS.1, hb, hc1⟩)
    · exact False.elim (hnot ⟨hS.1, hc0, hb⟩)
    · rw [splitRay_insert_of_not_split hnot hR'.subset]; exact iInf₂_le R' hR'

private lemma splitSubtree_cases {S : Set BinaryVertex} {v : BinaryVertex}
    (hS : IsRootedSubtree S v) :
    (child 0 v ∉ S ∧ child 1 v ∉ S ∧ splitSubtree S v = 0) ∨
    (child 0 v ∈ S ∧ child 1 v ∉ S ∧
      splitSubtree S v = splitSubtree (branchSubtree S v 0) (child 0 v)) ∨
    (child 0 v ∉ S ∧ child 1 v ∈ S ∧
      splitSubtree S v = splitSubtree (branchSubtree S v 1) (child 1 v)) ∨
    (child 0 v ∈ S ∧ child 1 v ∈ S ∧
      splitSubtree S v =
        min (splitSubtree (branchSubtree S v 0) (child 0 v))
          (splitSubtree (branchSubtree S v 1) (child 1 v)) + 1) := by
  by_cases h0 : child 0 v ∈ S <;> by_cases h1 : child 1 v ∈ S
  · right; right; right; refine ⟨h0, h1, ?_⟩
    have hsp_v : IsSplittingVertex S v := ⟨hS.1, h0, h1⟩
    rw [splitSubtree_def]
    have hset : (⨅ R ∈ raysIn S v, splitRay S R) =
        min (⨅ R₀ ∈ raysIn (branchSubtree S v 0) (child 0 v), splitRay S (insert v R₀))
          (⨅ R₁ ∈ raysIn (branchSubtree S v 1) (child 1 v), splitRay S (insert v R₁)) := by
      apply le_antisymm
      · refine le_min (le_iInf₂ fun R₀ hR₀ ↦ ?_) (le_iInf₂ fun R₁ hR₁ ↦ ?_)
        · refine iInf₂_le (insert v R₀) ?_
          rw [mem_raysIn_iff, isRayIn_insert_branch_iff hS ⟨0, h0⟩]
          exact Or.inl ⟨h0, R₀, hR₀, rfl⟩
        · refine iInf₂_le (insert v R₁) ?_
          rw [mem_raysIn_iff, isRayIn_insert_branch_iff hS ⟨0, h0⟩]
          exact Or.inr ⟨h1, R₁, hR₁, rfl⟩
      · refine le_iInf₂ fun R hR ↦ ?_
        rw [mem_raysIn_iff, isRayIn_insert_branch_iff hS ⟨0, h0⟩] at hR
        rcases hR with ⟨_, R₀, hR₀, rfl⟩ | ⟨_, R₁, hR₁, rfl⟩
        · exact (min_le_left _ _).trans (iInf₂_le R₀ hR₀)
        · exact (min_le_right _ _).trans (iInf₂_le R₁ hR₁)
    rw [hset, splitSubtree_branch_add_one 0 hsp_v, splitSubtree_branch_add_one 1 hsp_v]
    rcases le_total (splitSubtree (branchSubtree S v 0) (child 0 v))
        (splitSubtree (branchSubtree S v 1) (child 1 v)) with hle | hle
    · rw [min_eq_left hle, min_eq_left (add_le_add_left hle 1)]
    · rw [min_eq_right hle, min_eq_right (add_le_add_left hle 1)]
  · exact Or.inr (Or.inl ⟨h0, h1, splitSubtree_single_branch 0 hS (fun h ↦ h1 h.2.2) h0⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, splitSubtree_single_branch 1 hS (fun h ↦ h0 h.2.1) h1⟩))
  · left; refine ⟨h0, h1, ?_⟩
    have hSeq : S = {v} := by
      rw [rootedSubtree_eq_branches hS]
      have hemp : ∀ b : Fin 2, child b v ∉ S → branchSubtree S v b = ∅ := fun b hb ↦ by
        ext u; simp only [branchSubtree, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun huS hbu ↦ hb ((isRootedSubtree_iff_prefix.mp hS).2 u huS |>.2 (child b v)
          (isChild_child b v).isPrefix hbu)
      simp [hemp 0 h0, hemp 1 h1]
    rw [hSeq, splitSubtree_singleton]

private lemma branchSubtree_insert_self {S₀ : Set BinaryVertex} {v : BinaryVertex} {b : Fin 2}
    (hS₀ : IsRootedSubtree S₀ (child b v)) : branchSubtree (insert v S₀) v b = S₀ := by
  rw [isRootedSubtree_iff_prefix] at hS₀
  ext u; simp only [branchSubtree, Set.mem_ofPred_eq, Set.mem_insert_iff]
  exact ⟨fun ⟨hins, hbu⟩ ↦ hins.elim (fun h ↦ by have := h ▸ hbu.length_le; simp at this) id,
    fun hu ↦ ⟨Or.inr hu, (hS₀.2 u hu).1⟩⟩

private lemma branchSubtree_insert_other {S₀ : Set BinaryVertex} {v : BinaryVertex}
    {b₁ b₂ : Fin 2} (hne : b₁ ≠ b₂) (hS₀ : IsRootedSubtree S₀ (child b₁ v)) :
    child b₂ v ∉ insert v S₀ := by
  rw [isRootedSubtree_iff_prefix] at hS₀
  rintro (heq | hmem)
  · have := congrArg height heq; simp at this
  · exact not_child_prefix_other hne (hS₀.2 _ hmem).1 (List.prefix_refl _)

private lemma splitSubtree_insert_child {S₀ : Set BinaryVertex} {v : BinaryVertex} {b : Fin 2}
    (hS₀ : IsRootedSubtree S₀ (child b v)) :
    splitSubtree (insert v S₀) v = splitSubtree S₀ (child b v) := by
  have hins := isRootedSubtree_insert_child hS₀
  fin_cases b
  · have hnot : ¬ IsSplittingVertex (insert v S₀) v :=
      fun h ↦ branchSubtree_insert_other (by decide) hS₀ h.2.2
    exact (splitSubtree_single_branch 0 hins hnot (Set.mem_insert_of_mem v hS₀.1)).trans
      (congrArg (splitSubtree · (child 0 v)) (branchSubtree_insert_self hS₀))
  · have hnot : ¬ IsSplittingVertex (insert v S₀) v :=
      fun h ↦ branchSubtree_insert_other (by decide) hS₀ h.2.1
    exact (splitSubtree_single_branch 1 hins hnot (Set.mem_insert_of_mem v hS₀.1)).trans
      (congrArg (splitSubtree · (child 1 v)) (branchSubtree_insert_self hS₀))

private lemma branchSubtree_insert_union {S₀ S₁ : Set BinaryVertex} {v : BinaryVertex}
    (hS₀ : IsRootedSubtree S₀ (child 0 v)) (hS₁ : IsRootedSubtree S₁ (child 1 v)) :
    branchSubtree (insert v (S₀ ∪ S₁)) v 0 = S₀ ∧
      branchSubtree (insert v (S₀ ∪ S₁)) v 1 = S₁ := by
  rw [isRootedSubtree_iff_prefix] at hS₀ hS₁
  refine ⟨?_, ?_⟩ <;> ext u <;> simp only [branchSubtree, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_union]
  · exact ⟨fun ⟨hins, h0u⟩ ↦ by
      rcases hins with rfl | hu0 | hu1
      · have := h0u.length_le; simp at this
      · exact hu0
      · exact False.elim (not_child_prefix_other (by decide) h0u (hS₁.2 u hu1).1),
      fun hu0 ↦ ⟨Or.inr (Or.inl hu0), (hS₀.2 u hu0).1⟩⟩
  · exact ⟨fun ⟨hins, h1u⟩ ↦ by
      rcases hins with rfl | hu0 | hu1
      · have := h1u.length_le; simp at this
      · exact False.elim (not_child_prefix_other (by decide) (hS₀.2 u hu0).1 h1u)
      · exact hu1,
      fun hu1 ↦ ⟨Or.inr (Or.inr hu1), (hS₁.2 u hu1).1⟩⟩

private lemma enat_le_iff_forall_nat {a b : ℕ∞} :
    a ≤ b ↔ ∀ k : ℕ, (k : ℕ∞) ≤ a → (k : ℕ∞) ≤ b := by
  refine ⟨fun hab _ hka ↦ hka.trans hab, fun h ↦ ?_⟩
  cases a with
  | top =>
    have hb_top : b = ⊤ := by
      by_contra hb; obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hb
      have hbad := h (m + 1) le_top; norm_cast at hbad; omega
    simp [hb_top]
  | coe n => exact h n le_rfl

private lemma enat_exists_ge_of_le_biSup {α : Type*} {A : Set α} {f : α → ℕ∞} {m : ℕ}
    (hne : A.Nonempty) (hm : (m : ℕ∞) ≤ ⨆ x ∈ A, f x) :
    ∃ x ∈ A, (m : ℕ∞) ≤ f x := by
  cases m with
  | zero => obtain ⟨x₀, hx₀⟩ := hne; exact ⟨x₀, hx₀, zero_le⟩
  | succ m' =>
    by_contra hall; push Not at hall
    have hle : (⨆ x ∈ A, f x) ≤ (m' : ℕ∞) :=
      iSup₂_le fun x hx ↦ Order.le_of_lt_add_one (hall x hx)
    have hbad := hm.trans hle; norm_cast at hbad; omega

/-- At a leaf `v ∈ T` (having neither child in `T`), `splitVertex T v = 0`. -/
theorem splitVertex_of_leaf {T : Set BinaryVertex} {v : BinaryVertex}
    (_ : v ∈ T) (hleaf : ∀ b : Fin 2, child b v ∉ T) : splitVertex T v = 0 := by
  rw [splitVertex_def]
  refine le_antisymm (iSup₂_le fun S ⟨hST, hS⟩ ↦ ?_) zero_le
  rcases splitSubtree_cases hS with ⟨_, _, h0⟩ | ⟨hc0, _⟩ | ⟨_, hc1, _⟩ | ⟨hc0, _⟩
  · simp [h0]
  · exact False.elim (hleaf 0 (hST hc0))
  · exact False.elim (hleaf 1 (hST hc1))
  · exact False.elim (hleaf 0 (hST hc0))

/-- If `v ∈ T` is not a splitting vertex of `T` and `child b v ∈ T`, then
`splitVertex T v = splitVertex T (child b v)`. -/
theorem splitVertex_of_single_child {T : Set BinaryVertex} {v : BinaryVertex} {b : Fin 2}
    (hv : v ∈ T) (hnot : ¬ IsSplittingVertex T v) (hb : child b v ∈ T) :
    splitVertex T v = splitVertex T (child b v) := by
  apply le_antisymm
  · rw [splitVertex_def]
    refine iSup₂_le fun S ⟨hST, hS⟩ ↦ ?_
    rcases splitSubtree_cases hS with ⟨_, _, h0⟩ | ⟨hc0, _, heq⟩ | ⟨_, hc1, heq⟩ | ⟨hc0, hc1, _⟩
    · simp [h0]
    · fin_cases b
      · exact heq ▸ le_iSup₂_of_le (branchSubtree S v 0)
          ⟨fun _ hu ↦ hST hu.1, isRootedSubtree_branchSubtree hS hc0⟩ le_rfl
      · exact False.elim (hnot ⟨hv, hST hc0, hb⟩)
    · fin_cases b
      · exact False.elim (hnot ⟨hv, hb, hST hc1⟩)
      · exact heq ▸ le_iSup₂_of_le (branchSubtree S v 1)
          ⟨fun _ hu ↦ hST hu.1, isRootedSubtree_branchSubtree hS hc1⟩ le_rfl
    · exact False.elim (hnot ⟨hv, hST hc0, hST hc1⟩)
  · rw [splitVertex_def]
    refine iSup₂_le fun S' ⟨hS'T, hS'⟩ ↦ ?_
    rw [← splitSubtree_insert_child hS']
    exact le_iSup₂_of_le (insert v S') ⟨Set.insert_subset hv hS'T, isRootedSubtree_insert_child hS'⟩
      le_rfl

/-- Exact recursive evaluation formula for `splitVertex T v` at any splitting vertex `v` of `T`. -/
theorem splitVertex_of_isSplittingVertex {T : Set BinaryVertex} {v : BinaryVertex}
    (hv : IsSplittingVertex T v) :
    splitVertex T v =
      max (max (splitVertex T (child 0 v)) (splitVertex T (child 1 v)))
        (min (splitVertex T (child 0 v)) (splitVertex T (child 1 v)) + 1) := by
  obtain ⟨hvT, hv0, hv1⟩ := hv
  apply le_antisymm
  · rw [splitVertex_def]
    refine iSup₂_le fun S ⟨hST, hS⟩ ↦ ?_
    rcases splitSubtree_cases hS with ⟨_, _, h0⟩ | ⟨hc0, _, heq⟩ | ⟨_, hc1, heq⟩ | ⟨hc0, hc1, heq⟩
    · simp [h0]
    · rw [heq]
      have hle0 : splitSubtree (branchSubtree S v 0) (child 0 v) ≤ splitVertex T (child 0 v) :=
        le_iSup₂_of_le (branchSubtree S v 0)
          ⟨fun _ hu ↦ hST hu.1, isRootedSubtree_branchSubtree hS hc0⟩ le_rfl
      exact hle0.trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [heq]
      have hle1 : splitSubtree (branchSubtree S v 1) (child 1 v) ≤ splitVertex T (child 1 v) :=
        le_iSup₂_of_le (branchSubtree S v 1)
          ⟨fun _ hu ↦ hST hu.1, isRootedSubtree_branchSubtree hS hc1⟩ le_rfl
      exact hle1.trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [heq]
      have hle0 : splitSubtree (branchSubtree S v 0) (child 0 v) ≤ splitVertex T (child 0 v) :=
        le_iSup₂_of_le (branchSubtree S v 0)
          ⟨fun _ hu ↦ hST hu.1, isRootedSubtree_branchSubtree hS hc0⟩ le_rfl
      have hle1 : splitSubtree (branchSubtree S v 1) (child 1 v) ≤ splitVertex T (child 1 v) :=
        le_iSup₂_of_le (branchSubtree S v 1)
          ⟨fun _ hu ↦ hST hu.1, isRootedSubtree_branchSubtree hS hc1⟩ le_rfl
      exact (add_le_add_left (min_le_min hle0 hle1) 1).trans (le_max_right _ _)
  · refine max_le (max_le ?_ ?_) ?_
    · rw [splitVertex_def]
      refine iSup₂_le fun S₀ ⟨hS₀T, hS₀⟩ ↦ ?_
      rw [← splitSubtree_insert_child hS₀]
      exact le_iSup₂_of_le (insert v S₀)
        ⟨Set.insert_subset hvT hS₀T, isRootedSubtree_insert_child hS₀⟩ le_rfl
    · rw [splitVertex_def]
      refine iSup₂_le fun S₁ ⟨hS₁T, hS₁⟩ ↦ ?_
      rw [← splitSubtree_insert_child hS₁]
      exact le_iSup₂_of_le (insert v S₁)
        ⟨Set.insert_subset hvT hS₁T, isRootedSubtree_insert_child hS₁⟩ le_rfl
    · rw [enat_le_iff_forall_nat]; intro k hk
      cases k with
      | zero => exact zero_le
      | succ m =>
        have hm : (m : ℕ∞) ≤ min (splitVertex T (child 0 v)) (splitVertex T (child 1 v)) :=
          WithTop.le_of_add_le_add_right WithTop.one_ne_top (by exact_mod_cast hk)
        have hsub0 : ({child 0 v} : Set BinaryVertex) ⊆ T := Set.singleton_subset_iff.mpr hv0
        have hsub1 : ({child 1 v} : Set BinaryVertex) ⊆ T := Set.singleton_subset_iff.mpr hv1
        have hne0 : {S : Set BinaryVertex | S ⊆ T ∧ IsRootedSubtree S (child 0 v)}.Nonempty :=
          ⟨{child 0 v}, And.intro hsub0 (isRootedSubtree_singleton (child 0 v))⟩
        have hne1 : {S : Set BinaryVertex | S ⊆ T ∧ IsRootedSubtree S (child 1 v)}.Nonempty :=
          ⟨{child 1 v}, And.intro hsub1 (isRootedSubtree_singleton (child 1 v))⟩
        obtain ⟨S₀, ⟨hS₀T, hS₀⟩, hm0⟩ :=
          enat_exists_ge_of_le_biSup hne0 (hm.trans (min_le_left _ _))
        obtain ⟨S₁, ⟨hS₁T, hS₁⟩, hm1⟩ :=
          enat_exists_ge_of_le_biSup hne1 (hm.trans (min_le_right _ _))
        let S := insert v (S₀ ∪ S₁)
        have hStree : IsRootedSubtree S v := isRootedSubtree_insert_union hS₀ hS₁
        have hval : splitSubtree S v =
            min (splitSubtree S₀ (child 0 v)) (splitSubtree S₁ (child 1 v)) + 1 := by
          obtain ⟨hb0, hb1⟩ := branchSubtree_insert_union hS₀ hS₁
          rcases splitSubtree_cases hStree with
            ⟨hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, heq⟩
          · exact False.elim (hbad (Set.mem_insert_of_mem v (Or.inl hS₀.1)))
          · exact False.elim (hbad (Set.mem_insert_of_mem v (Or.inr hS₁.1)))
          · exact False.elim (hbad (Set.mem_insert_of_mem v (Or.inl hS₀.1)))
          · rwa [hb0, hb1] at heq
        have hle_S : ((m + 1 : ℕ) : ℕ∞) ≤ splitSubtree S v := by
          rw [hval]; exact_mod_cast add_le_add_left (le_min hm0 hm1) 1
        exact hle_S.trans (le_iSup₂_of_le S
          ⟨Set.insert_subset hvT (Set.union_subset hS₀T hS₁T), hStree⟩ le_rfl)

/-- Conditional form of `splitVertex_of_isSplittingVertex`. -/
theorem splitVertex_of_isSplittingVertex_ite {T : Set BinaryVertex} {v : BinaryVertex}
    (hv : IsSplittingVertex T v) :
    splitVertex T v =
      if splitVertex T (child 0 v) = splitVertex T (child 1 v) then
        splitVertex T (child 0 v) + 1
      else
        max (splitVertex T (child 0 v)) (splitVertex T (child 1 v)) := by
  rw [splitVertex_of_isSplittingVertex hv]
  split_ifs with hab
  · rw [hab, max_self, min_self, max_eq_right le_self_add]
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le, max_eq_left (Order.add_one_le_of_lt hlt)]
    · rw [max_eq_left hgt.le, min_eq_right hgt.le, max_eq_left (Order.add_one_le_of_lt hgt)]

/-- Symmetric splitting-vertex lemma: if `v` splits in `T` and both children have splitting number
`k`, then `splitVertex T v = k + 1`. -/
theorem splitVertex_of_isSplittingVertex_eq {T : Set BinaryVertex} {v : BinaryVertex} {k : ℕ∞}
    (hv : IsSplittingVertex T v) (h0 : splitVertex T (child 0 v) = k)
    (h1 : splitVertex T (child 1 v) = k) : splitVertex T v = k + 1 := by
  rw [splitVertex_of_isSplittingVertex_ite hv, h0, h1]; simp

theorem splitVertex_child_le {T : Set BinaryVertex} {v : BinaryVertex} (hv : v ∈ T) (b : Fin 2) :
    splitVertex T (child b v) ≤ splitVertex T v := by
  by_cases hcb : child b v ∈ T
  · by_cases hsp : IsSplittingVertex T v
    · rw [splitVertex_of_isSplittingVertex hsp]
      fin_cases b <;> [exact (le_max_left _ _).trans (le_max_left _ _);
        exact (le_max_right _ _).trans (le_max_left _ _)]
    · rw [splitVertex_of_single_child hv hsp hcb]
  · rw [splitVertex_of_notMem hcb]; exact zero_le

theorem splitVertex_anti_of_isRootedSubtree {T : Set BinaryVertex} {r v u : BinaryVertex}
    (hT : IsRootedSubtree T r) (hv : v ∈ T) (hu : u ∈ T) (hvu : v.bits <+: u.bits) :
    splitVertex T u ≤ splitVertex T v := by
  rw [isRootedSubtree_iff_prefix] at hT
  obtain ⟨s, hs⟩ := hvu
  have hu_eq : u = appendBits v s := BinaryVertex.ext hs.symm
  rw [hu_eq] at hu ⊢
  clear hs hu_eq u
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton xs b ih =>
    have hxs_mem : appendBits v xs ∈ T :=
      (hT.2 _ hu).2 (appendBits v xs)
        ((hT.2 v hv).1.trans (isPrefix_appendBits v xs)) ⟨[b], by simp⟩
    have hstep : splitVertex T (appendBits v (xs ++ [b])) ≤ splitVertex T (appendBits v xs) := by
      rw [← appendBits_append, appendBits_singleton]; exact splitVertex_child_le hxs_mem b
    exact hstep.trans (ih hxs_mem)

theorem IsRootedSubtree.splitTree_eq {T : Set BinaryVertex} {r : BinaryVertex}
    (hT : IsRootedSubtree T r) : splitTree T = splitVertex T r := by
  rw [splitTree_def]
  refine le_antisymm (iSup₂_le fun u hu ↦ splitVertex_anti_of_isRootedSubtree hT hT.1 hu
    ((isRootedSubtree_iff_prefix.mp hT).2 u hu).1) (le_iSup₂_of_le r hT.1 le_rfl)

theorem IsSubtree.splitTree_eq {T : Set BinaryVertex} (hT : IsSubtree T) :
    splitTree T = splitVertex T origin := IsRootedSubtree.splitTree_eq hT

/-! ### 5. Lacunary Order and Pruned Trees -/

/-- Recursive predicate stating that a subtree `T` is lacunary of order at most `N`. -/
def IsLacunaryAtMost (T : Set BinaryVertex) : ℕ → Prop
  | 0 => IsSubtree T ∧ ∀ v ∈ T, ¬ IsSplittingVertex T v
  | N + 1 => IsSubtree T ∧
      ∃ L : Set BinaryVertex, IsLacunaryAtMost L N ∧ ∀ v ∈ T, IsSplittingVertex T v → v ∈ L

@[simp] theorem isLacunaryAtMost_zero {T : Set BinaryVertex} :
    IsLacunaryAtMost T 0 ↔ IsSubtree T ∧ ∀ v ∈ T, ¬ IsSplittingVertex T v := Iff.rfl

@[simp] theorem isLacunaryAtMost_succ {T : Set BinaryVertex} {N : ℕ} :
    IsLacunaryAtMost T (N + 1) ↔
      IsSubtree T ∧
      ∃ L : Set BinaryVertex, IsLacunaryAtMost L N ∧ ∀ v ∈ T, IsSplittingVertex T v → v ∈ L :=
  Iff.rfl

theorem IsLacunaryAtMost.isSubtree {T : Set BinaryVertex} {N : ℕ} (h : IsLacunaryAtMost T N) :
    IsSubtree T := by cases N <;> exact h.1

theorem IsLacunaryAtMost.mono {T : Set BinaryVertex} {m n : ℕ} (h : IsLacunaryAtMost T m)
    (hmn : m ≤ n) : IsLacunaryAtMost T n := by
  induction hmn with
  | refl => exact h
  | @step k _ ih => exact ⟨ih.isSubtree, T, ih, fun _ hv _ ↦ hv⟩

/-- `T` is lacunary of exact order `N` if it is lacunary of order at most `N` and not of any
strictly smaller order. -/
def IsLacunaryOrder (T : Set BinaryVertex) (N : ℕ) : Prop :=
  IsLacunaryAtMost T N ∧ ∀ m < N, ¬ IsLacunaryAtMost T m

theorem isLacunaryOrder_def (T : Set BinaryVertex) (N : ℕ) :
    IsLacunaryOrder T N ↔ IsLacunaryAtMost T N ∧ ∀ m < N, ¬ IsLacunaryAtMost T m := Iff.rfl

theorem IsLacunaryOrder.isSubtree {T : Set BinaryVertex} {N : ℕ} (h : IsLacunaryOrder T N) :
    IsSubtree T := h.1.isSubtree

theorem IsLacunaryOrder.unique {T : Set BinaryVertex} {N₁ N₂ : ℕ}
    (h₁ : IsLacunaryOrder T N₁) (h₂ : IsLacunaryOrder T N₂) : N₁ = N₂ := by
  rcases lt_trichotomy N₁ N₂ with hlt | rfl | hgt
  · exact False.elim (h₂.2 N₁ hlt h₁.1)
  · rfl
  · exact False.elim (h₁.2 N₂ hgt h₂.1)

theorem exists_isLacunaryOrder_le_of_isLacunaryAtMost {T : Set BinaryVertex} {N : ℕ}
    (h : IsLacunaryAtMost T N) : ∃ m ≤ N, IsLacunaryOrder T m := by
  classical
  have hex : ∃ m, IsLacunaryAtMost T m := ⟨N, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩

private lemma child_eq_of_no_split {T : Set BinaryVertex}
    (hnosplit : ∀ v ∈ T, ¬ IsSplittingVertex T v) {u : BinaryVertex} {b₁ b₂ : Fin 2}
    (hu : u ∈ T) (h1 : child b₁ u ∈ T) (h2 : child b₂ u ∈ T) : b₁ = b₂ := by
  by_contra hne
  have h01 : child 0 u ∈ T ∧ child 1 u ∈ T := by
    fin_cases b₁ <;> fin_cases b₂ <;> [exact False.elim (hne rfl); exact ⟨h1, h2⟩;
      exact ⟨h2, h1⟩; exact False.elim (hne rfl)]
  exact hnosplit u hu ⟨hu, h01.1, h01.2⟩

/-- A subtree `T` is lacunary of order `0` if and only if `T` is a subtree consisting of a single
ray rooted at `origin`. -/
theorem isLacunaryOrder_zero_iff {T : Set BinaryVertex} :
    IsLacunaryOrder T 0 ↔ IsSubtree T ∧ IsRayIn T origin T := by
  rw [isLacunaryOrder_def, isLacunaryAtMost_zero]
  simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
  refine and_congr_right fun hsub ↦ ?_
  constructor
  · intro hnosplit
    obtain ⟨R, hR⟩ := raysIn_nonempty (isSubtree_iff_prefix.mp hsub).1
    suffices hTR : T = R by rw [hTR]; exact ⟨Set.Subset.rfl, by simpa [hTR] using hR.2⟩
    apply Set.Subset.antisymm _ hR.subset
    have hmem_of_height : ∀ n : ℕ, ∀ u ∈ T, height u = n → u ∈ R := fun n ↦ by
      induction n with
      | zero => intro u _ hu0; rw [height_eq_zero_iff.mp hu0]; exact hR.mem_self
      | succ n ih =>
        intro u huT hun
        have hu_ne : u ≠ origin := fun h ↦ by simp [h] at hun
        obtain ⟨b, hb⟩ := exists_eq_child_parent hu_ne
        have hp_len : height (parent u) = n := by rw [hb, height_child] at hun; omega
        have hp_pref : (parent u).bits <+: u.bits := by
          have := (isChild_child b (parent u)).isPrefix
          rwa [← hb] at this
        have hpT : parent u ∈ T := (isSubtree_iff_prefix.mp hsub).2 u huT (parent u) hp_pref
        have hpR : parent u ∈ R := ih (parent u) hpT hp_len
        rcases hR.2 with ⟨f, hf0, hf, rfl⟩ | ⟨m, f, hf0, hf, hleaf, rfl⟩
        · obtain ⟨j, hj⟩ := hpR
          have hjn : j = n := by
            have := congrArg height hj
            rw [nat_chain_height hf, hf0, height_origin, zero_add, hp_len] at this; exact this
          subst hjn
          obtain ⟨b', hb'⟩ := isChild_iff_exists.mp (hj ▸ hf j)
          have hcbT : child b (parent u) ∈ T := hb ▸ huT
          have hcb'T : child b' (parent u) ∈ T := hb' ▸ hR.1 ⟨j + 1, rfl⟩
          have hbb' := child_eq_of_no_split hnosplit hpT hcbT hcb'T
          rw [hb, hbb', ← hb']; exact ⟨j + 1, rfl⟩
        · obtain ⟨j, hj⟩ := hpR
          have hj_lt : j.val < m := by
            by_contra hge
            have hj_last : j = Fin.last m := Fin.ext (by simp; omega)
            have hcu : IsChild (parent u) u := by
              have hc := isChild_child b (parent u)
              rwa [← hb] at hc
            rw [← hj, hj_last] at hcu
            exact hleaf u huT hcu
          let i : Fin m := ⟨j.val, hj_lt⟩
          obtain ⟨b', hb'⟩ := isChild_iff_exists.mp (hj ▸ (Fin.ext rfl : i.castSucc = j) ▸ hf i)
          have hcbT : child b (parent u) ∈ T := hb ▸ huT
          have hcb'T : child b' (parent u) ∈ T := hb' ▸ hR.1 ⟨i.succ, rfl⟩
          have hbb' := child_eq_of_no_split hnosplit hpT hcbT hcb'T
          rw [hb, hbb', ← hb']; exact ⟨i.succ, rfl⟩
    exact fun u huT ↦ hmem_of_height (height u) u huT rfl
  · rintro hRay v _ ⟨_, h0, h1⟩
    exact absurd (child_inj.mp (hRay.eq_of_height_eq h0 h1 (by simp))).1 (by decide)

/-- Recursive characterization of exact lacunary order `N + 1`. -/
theorem isLacunaryOrder_succ_iff {T : Set BinaryVertex} {N : ℕ} :
    IsLacunaryOrder T (N + 1) ↔
      IsSubtree T ∧
      (∃ L : Set BinaryVertex, IsLacunaryOrder L N ∧ ∀ v ∈ T, IsSplittingVertex T v → v ∈ L) ∧
      ∀ m ≤ N, ¬ IsLacunaryOrder T m := by
  constructor
  · rintro ⟨⟨hsub, L, hLN, hsplit⟩, hmin⟩
    refine ⟨hsub, ⟨L, ⟨hLN, fun m hm hLm ↦ ?_⟩, hsplit⟩,
      fun m hm hTm ↦ hmin m (Nat.lt_succ_of_le hm) hTm.1⟩
    exact hmin (m + 1) (Nat.add_lt_add_right hm 1) ⟨hsub, L, hLm, hsplit⟩
  · rintro ⟨hsub, ⟨L, hLN, hsplit⟩, hno⟩
    refine ⟨⟨hsub, L, hLN.1, hsplit⟩, fun m hm hTm ↦ ?_⟩
    obtain ⟨m₀, hm₀, hord⟩ := exists_isLacunaryOrder_le_of_isLacunaryAtMost hTm
    exact hno m₀ (hm₀.trans (Nat.lt_succ_iff.mp hm)) hord

private lemma exists_lacunary_chain {T : Set BinaryVertex} {N : ℕ} (h : IsLacunaryAtMost T N) :
    ∃ L : Fin N → Set BinaryVertex,
      (∀ k : Fin N, IsSubtree (L k)) ∧
      (∀ u ∈ T, IsSplittingVertex T u → ∃ k : Fin N, u ∈ L k) ∧
      (∀ (k : Fin N) (u : BinaryVertex), IsSplittingVertex (L k) u →
        ∃ j : Fin N, j < k ∧ u ∈ L j) := by
  induction N generalizing T with
  | zero =>
    exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun u hu hsp ↦ False.elim (h.2 u hu hsp),
      fun k ↦ Fin.elim0 k⟩
  | succ N ih =>
    obtain ⟨_, L_top, hL_top, hsplit_T⟩ := h
    obtain ⟨L', hsub', hsplit', hstep'⟩ := ih hL_top
    refine ⟨Fin.snoc L' L_top, ?_, ?_, ?_⟩
    · intro k
      exact Fin.lastCases (by simpa using hL_top.isSubtree) (fun i ↦ by simpa using hsub' i) k
    · intro u hu hsp; exact ⟨Fin.last N, by simpa using hsplit_T u hu hsp⟩
    · intro k u hsp
      refine Fin.lastCases ?_ ?_ k hsp
      · intro hsp_top; rw [Fin.snoc_last] at hsp_top
        obtain ⟨i, hi⟩ := hsplit' u hsp_top.1 hsp_top
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simpa using hi⟩
      · intro i hsp_i; rw [Fin.snoc_castSucc] at hsp_i
        obtain ⟨j, hji, hj⟩ := hstep' i u hsp_i
        exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hji, by simpa using hj⟩

private lemma exists_ray_splitRay_le_of_chain {N : ℕ} {T : Set BinaryVertex}
    {L : Fin N → Set BinaryVertex}
    (hsub : ∀ k : Fin N, IsSubtree (L k))
    (hT : ∀ u ∈ T, IsSplittingVertex T u → ∃ k : Fin N, u ∈ L k)
    (hstep : ∀ (k : Fin N) (u : BinaryVertex), IsSplittingVertex (L k) u →
      ∃ j : Fin N, j < k ∧ u ∈ L j) :
    ∀ (m : ℕ) {S : Set BinaryVertex} {v : BinaryVertex},
      S ⊆ T → IsRootedSubtree S v → {k : Fin N | v ∈ L k}.ncard ≤ m →
      ∃ R ∈ raysIn S v, splitRay S R ≤ (m : ℕ∞) := by
  classical
  intro m
  induction m with
  | zero =>
    intro S v hST hS hcard
    have hemp : {k : Fin N | v ∈ L k} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hcard)
    obtain ⟨R, hR⟩ := raysIn_nonempty hS.1
    refine ⟨R, hR, ?_⟩
    have hno_sp : {u ∈ R | IsSplittingVertex S u} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro huR hspS
      obtain ⟨k, hk⟩ := hT u (hST hspS.1) (hspS.mono hST)
      have hvL : v ∈ L k := (isSubtree_iff_prefix.mp (hsub k)).2 u hk v (hR.isPrefix_of_mem huR)
      have hmem : k ∈ {i : Fin N | v ∈ L i} := hvL
      rw [hemp] at hmem; exact Set.notMem_empty k hmem
    rw [splitRay_def, hno_sp, Set.encard_empty]; exact zero_le
  | succ m ih =>
    intro S v hST hS hcard
    by_cases hex_sp : ∃ h : ℕ, ∃ w ∈ S, IsSplittingVertex S w ∧ height w = h
    · obtain ⟨w, hwS, hsp_w, hhw⟩ := Nat.find_spec hex_sp
      have hmin_sp : ∀ z ∈ S, height z < height w → ¬ IsSplittingVertex S z := fun z hzS hlt hsp_z ↦
        Nat.find_min hex_sp (hhw ▸ hlt) ⟨z, hzS, hsp_z, rfl⟩
      let act : BinaryVertex → Finset (Fin N) :=
        fun x ↦ Finset.univ.filter (fun k : Fin N ↦ x ∈ L k)
      have hact_anti : ∀ {x y : BinaryVertex}, x.bits <+: y.bits → act y ⊆ act x := by
        intro x y hxy k hk
        simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact (isSubtree_iff_prefix.mp (hsub k)).2 y hk x hxy
      have hvw : v.bits <+: w.bits := (isRootedSubtree_iff_prefix.mp hS).2 w hwS |>.1
      obtain ⟨k_wit, hk_wit⟩ := hT w (hST hwS) (hsp_w.mono hST)
      have hact_ne : (act w).Nonempty := ⟨k_wit, by simp [act, hk_wit]⟩
      let k₀ := (act w).min' hact_ne
      have hk₀_mem : k₀ ∈ act w := Finset.min'_mem (act w) hact_ne
      have hw_Lk₀ : w ∈ L k₀ := by simpa [act] using hk₀_mem
      have hex_b : ∃ b : Fin 2, child b w ∉ L k₀ := by
        by_contra hall_b; push Not at hall_b
        obtain ⟨j, hjk₀, hjL⟩ := hstep k₀ w ⟨hw_Lk₀, hall_b 0, hall_b 1⟩
        exact absurd (Finset.min'_le (act w) j (by simp [act, hjL])) (not_le_of_gt hjk₀)
      obtain ⟨b, hb_not⟩ := hex_b
      have hcb_S : child b w ∈ S := by fin_cases b <;> [exact hsp_w.2.1; exact hsp_w.2.2]
      have hact_cb : {k : Fin N | child b w ∈ L k}.ncard ≤ m := by
        have hsub_er : act (child b w) ⊆ (act w).erase k₀ := fun k hk ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hb_not (by simpa [act, heq] using hk),
            hact_anti (isChild_child b w).isPrefix hk⟩
        have h1 := Finset.card_le_card hsub_er
        have h2 : ((act w).erase k₀).card = (act w).card - 1 := Finset.card_erase_of_mem hk₀_mem
        have h3 : (act w).card ≤ (act v).card := Finset.card_le_card (hact_anti hvw)
        have hpos : 1 ≤ (act w).card := Finset.one_le_card.mpr hact_ne
        have hv_card : (act v).card ≤ m + 1 := by
          simpa [act, Set.ncard_eq_toFinset_card'] using hcard
        have hcb_card : {k : Fin N | child b w ∈ L k}.ncard = (act (child b w)).card := by
          simp [act, Set.ncard_eq_toFinset_card']
        omega
      let S' := branchSubtree S w b
      have hS'_tree : IsRootedSubtree S' (child b w) := by
        rw [isRootedSubtree_iff_prefix] at hS ⊢
        refine ⟨⟨hcb_S, List.prefix_refl _⟩, fun u ⟨huS, hbu⟩ ↦ ⟨hbu, fun z hbz hzu ↦ ?_⟩⟩
        exact ⟨(hS.2 u huS).2 z (hvw.trans ((isChild_child b w).isPrefix.trans hbz)) hzu, hbz⟩
      have hS'_sub : S' ⊆ T := fun _ hu ↦ hST hu.1
      obtain ⟨R', hR', hsp_R'⟩ := ih hS'_sub hS'_tree hact_cb
      have hR'_S : IsRayIn S (child b w) R' := by
        refine ⟨fun _ hu ↦ (hR'.1 hu).1, ?_⟩
        rcases hR'.2 with hinf | ⟨len, g, hg0, hgstep, hgleaf, rfl⟩
        · exact Or.inl hinf
        · refine Or.inr ⟨len, g, hg0, hgstep, fun z hzS hc ↦ ?_, rfl⟩
          exact hgleaf z ⟨hzS,
            (hg0 ▸ fin_chain_isPrefix hgstep (Fin.zero_le (Fin.last len))).trans hc.isPrefix⟩ hc
      let P := {z : BinaryVertex | v.bits <+: z.bits ∧ z.bits <+: (child b w).bits}
      have hR_in : IsRayIn S v (P ∪ R') :=
        isRayIn_prepend (hvw.trans (isChild_child b w).isPrefix)
          (fun z hvz hzb ↦ (isRootedSubtree_iff_prefix.mp hS).2 (child b w) hcb_S |>.2 z hvz hzb)
          hR'_S
      refine ⟨P ∪ R', hR_in, ?_⟩
      have hsub_sp : {z ∈ P ∪ R' | IsSplittingVertex S z} ⊆
          insert w {z ∈ R' | IsSplittingVertex S' z} := by
        rintro z ⟨hzP | hzR', hsp_z⟩
        · rcases lt_trichotomy (height z) (height w) with hlt | heq | hgt
          · exact False.elim (hmin_sp z hsp_z.1 hlt hsp_z)
          · exact Or.inl (eq_of_isPrefix_of_height_eq hzP.2 (isChild_child b w).isPrefix heq)
          · have hge_cb : height (child b w) ≤ height z := by rw [height_child]; omega
            have hzeq : z = child b w := eq_of_isPrefix_of_height_eq hzP.2 (List.prefix_refl _)
              (le_antisymm (by simpa [height_def] using hzP.2.length_le) hge_cb)
            subst hzeq
            exact Or.inr ⟨hR'.mem_self,
              (isSplittingVertex_branchSubtree_iff (hR'.1 hR'.mem_self)).mpr hsp_z⟩
        · exact Or.inr ⟨hzR', (isSplittingVertex_branchSubtree_iff (hR'.1 hzR')).mpr hsp_z⟩
      calc
        splitRay S (P ∪ R') = {z ∈ P ∪ R' | IsSplittingVertex S z}.encard := rfl
        _ ≤ (insert w {z ∈ R' | IsSplittingVertex S' z}).encard := Set.encard_le_encard hsub_sp
        _ ≤ {z ∈ R' | IsSplittingVertex S' z}.encard + 1 := Set.encard_insert_le _ _
        _ = splitRay S' R' + 1 := rfl
        _ ≤ (m : ℕ∞) + 1 := add_le_add_left hsp_R' 1
        _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast
    · push Not at hex_sp
      obtain ⟨R, hR⟩ := raysIn_nonempty hS.1
      refine ⟨R, hR, ?_⟩
      have hemp : {u ∈ R | IsSplittingVertex S u} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun _ hsp ↦ hex_sp (height u) u hsp.1 hsp rfl
      rw [splitRay_def, hemp, Set.encard_empty]; exact zero_le

/-- Every subtree `T` of lacunary order at most `N` satisfies `splitTree T ≤ N`. -/
theorem splitTree_le_of_isLacunaryAtMost {T : Set BinaryVertex} {N : ℕ}
    (h : IsLacunaryAtMost T N) : splitTree T ≤ (N : ℕ∞) := by
  classical
  obtain ⟨L, hsub, hT, hstep⟩ := exists_lacunary_chain h
  rw [splitTree_def]; refine iSup₂_le fun v _ ↦ ?_
  rw [splitVertex_def]; refine iSup₂_le fun S ⟨hST, hS⟩ ↦ ?_
  have hcard : {k : Fin N | v ∈ L k}.ncard ≤ N := by
    have hle := Set.ncard_le_ncard (Set.subset_univ {k : Fin N | v ∈ L k})
    simpa using hle
  obtain ⟨R, hR, hle⟩ := exists_ray_splitRay_le_of_chain hsub hT hstep N hST hS hcard
  exact (iInf₂_le R hR).trans hle

theorem IsLacunaryOrder.splitTree_le {T : Set BinaryVertex} {N : ℕ}
    (h : IsLacunaryOrder T N) : splitTree T ≤ (N : ℕ∞) :=
  splitTree_le_of_isLacunaryAtMost h.1

/-- Pruned condition on a tree `T` of lacunary order `N` (with Bateman's splitting-vertex
qualifier). -/
def IsPruned (T : Set BinaryVertex) (N : ℕ) : Prop :=
  ∀ R ∈ raysIn T origin, ∀ j : ℕ, 1 ≤ j → j ≤ N →
    ∃! v : BinaryVertex, v ∈ R ∧ IsSplittingVertex T v ∧ splitVertex T v = (j : ℕ∞)

theorem isPruned_def (T : Set BinaryVertex) (N : ℕ) :
    IsPruned T N ↔
      ∀ R ∈ raysIn T origin, ∀ j : ℕ, 1 ≤ j → j ≤ N →
        ∃! v : BinaryVertex, v ∈ R ∧ IsSplittingVertex T v ∧ splitVertex T v = (j : ℕ∞) :=
  Iff.rfl

/-- Unqualified pruned condition corresponding literally to Section 2 (`p51f.tex`, line 218),
omitting the `IsSplittingVertex T v` conjunct. -/
def IsPrunedUnqualified (T : Set BinaryVertex) (N : ℕ) : Prop :=
  ∀ R ∈ raysIn T origin, ∀ j : ℕ, 1 ≤ j → j ≤ N →
    ∃! v : BinaryVertex, v ∈ R ∧ splitVertex T v = (j : ℕ∞)

theorem isPrunedUnqualified_def (T : Set BinaryVertex) (N : ℕ) :
    IsPrunedUnqualified T N ↔
      ∀ R ∈ raysIn T origin, ∀ j : ℕ, 1 ≤ j → j ≤ N →
        ∃! v : BinaryVertex, v ∈ R ∧ splitVertex T v = (j : ℕ∞) :=
  Iff.rfl

/-! ### 6. Sticky Maps -/

/-- A map $\sigma : \mathrm{BinaryVertex} \to \mathrm{BinaryVertex}$ is a sticky map on
$\mathscr{B}^M$ if it preserves vertex heights and the ancestor relation on $\mathscr{B}^M$. -/
def IsStickyMap (M : ℕ) (σ : BinaryVertex → BinaryVertex) : Prop :=
  (∀ v ∈ binaryTreeTrunc M, height (σ v) = height v) ∧
  (∀ u ∈ binaryTreeTrunc M, ∀ v ∈ binaryTreeTrunc M,
    IsAncestorIn (binaryTreeTrunc M) u v → IsAncestorIn (binaryTreeTrunc M) (σ u) (σ v))

theorem isStickyMap_def (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    IsStickyMap M σ ↔
      (∀ v ∈ binaryTreeTrunc M, height (σ v) = height v) ∧
      (∀ u ∈ binaryTreeTrunc M, ∀ v ∈ binaryTreeTrunc M,
        IsAncestorIn (binaryTreeTrunc M) u v → IsAncestorIn (binaryTreeTrunc M) (σ u) (σ v)) :=
  Iff.rfl

/-- Prefix characterization of sticky maps on $\mathscr{B}^M$. -/
theorem isStickyMap_iff_prefix {M : ℕ} {σ : BinaryVertex → BinaryVertex} :
    IsStickyMap M σ ↔
      (∀ v : BinaryVertex, height v ≤ M → height (σ v) = height v) ∧
      (∀ u v : BinaryVertex, height u ≤ M → height v ≤ M →
        u.bits <+: v.bits → (σ u).bits <+: (σ v).bits) := by
  have hsub := isSubtree_binaryTreeTrunc M
  constructor
  · rintro ⟨hh, hanc⟩
    refine ⟨fun v hv ↦ hh v (mem_binaryTreeTrunc_iff.mpr hv), fun u v hu hv huv ↦ ?_⟩
    have hu' : u ∈ binaryTreeTrunc M := mem_binaryTreeTrunc_iff.mpr hu
    have hv' : v ∈ binaryTreeTrunc M := mem_binaryTreeTrunc_iff.mpr hv
    exact (hanc u hu' v hv' ((isAncestorIn_iff_isPrefix hsub hu' hv').mpr huv)).isPrefix
  · rintro ⟨hh, hpref⟩
    refine ⟨fun v hv ↦ hh v (mem_binaryTreeTrunc_iff.mp hv), fun u hu v hv h_in ↦ ?_⟩
    have hu' : height u ≤ M := mem_binaryTreeTrunc_iff.mp hu
    have hv' : height v ≤ M := mem_binaryTreeTrunc_iff.mp hv
    have hσu : σ u ∈ binaryTreeTrunc M := by rw [mem_binaryTreeTrunc_iff, hh u hu']; exact hu'
    have hσv : σ v ∈ binaryTreeTrunc M := by rw [mem_binaryTreeTrunc_iff, hh v hv']; exact hv'
    exact (isAncestorIn_iff_isPrefix hsub hσu hσv).mpr (hpref u v hu' hv' h_in.isPrefix)

theorem IsStickyMap.height_eq {M : ℕ} {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMap M σ) {v : BinaryVertex} (hv : height v ≤ M) :
    height (σ v) = height v := (isStickyMap_iff_prefix.mp hσ).1 v hv

theorem IsStickyMap.isPrefix {M : ℕ} {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMap M σ) {u v : BinaryVertex} (hu : height u ≤ M) (hv : height v ≤ M)
    (huv : u.bits <+: v.bits) : (σ u).bits <+: (σ v).bits :=
  (isStickyMap_iff_prefix.mp hσ).2 u v hu hv huv

theorem IsStickyMap.map_origin {M : ℕ} {σ : BinaryVertex → BinaryVertex} (hσ : IsStickyMap M σ) :
    σ origin = origin := by
  rw [← height_eq_zero_iff]
  exact ((isStickyMap_iff_prefix.mp hσ).1 origin (Nat.zero_le M)).trans height_origin

/-- A sticky map on $\mathscr{B}^M$ commutes with `takeHeight k` whenever `height v ≤ M` and
`k ≤ height v`. -/
theorem takeHeight_sigma_eq {M k : ℕ} {σ : BinaryVertex → BinaryVertex} {v : BinaryVertex}
    (hσ : IsStickyMap M σ) (hv : height v ≤ M) (hk : k ≤ height v) :
    σ (takeHeight k v) = takeHeight k (σ v) := by
  have htk_h : height (takeHeight k v) = k := height_takeHeight_of_le hk
  have htk_le : height (takeHeight k v) ≤ M := htk_h.symm ▸ hk.trans hv
  have hpref : (σ (takeHeight k v)).bits <+: (σ v).bits :=
    hσ.isPrefix htk_le hv (takeHeight_bits_isPrefix k v)
  have hσ_h : height (σ (takeHeight k v)) = k := (hσ.height_eq htk_le).trans htk_h
  have htake := takeHeight_eq_of_isPrefix hpref
  rwa [hσ_h, eq_comm] at htake

/-- A sticky map on $\mathscr{B}^M$ taking values in a target tree `P`. -/
def IsStickyMapInto (M : ℕ) (P : Set BinaryVertex) (σ : BinaryVertex → BinaryVertex) : Prop :=
  IsStickyMap M σ ∧ ∀ v ∈ binaryTreeTrunc M, σ v ∈ P

theorem isStickyMapInto_def (M : ℕ) (P : Set BinaryVertex) (σ : BinaryVertex → BinaryVertex) :
    IsStickyMapInto M P σ ↔ IsStickyMap M σ ∧ ∀ v ∈ binaryTreeTrunc M, σ v ∈ P := Iff.rfl

theorem isStickyMapInto_iff_prefix {M : ℕ} {P : Set BinaryVertex}
    {σ : BinaryVertex → BinaryVertex} :
    IsStickyMapInto M P σ ↔
      (∀ v : BinaryVertex, height v ≤ M → height (σ v) = height v) ∧
      (∀ u v : BinaryVertex, height u ≤ M → height v ≤ M →
        u.bits <+: v.bits → (σ u).bits <+: (σ v).bits) ∧
      (∀ v : BinaryVertex, height v ≤ M → σ v ∈ P) := by
  rw [isStickyMapInto_def, isStickyMap_iff_prefix, and_assoc]; simp

/-- Subtype-domain sticky map $\sigma : \mathscr{B}^M \to P$. -/
def IsStickySubtypeMap {M : ℕ} {P : Set BinaryVertex} (σ : binaryTreeTrunc M → P) : Prop :=
  (∀ v : binaryTreeTrunc M, height (σ v).1 = height v.1) ∧
  (∀ u v : binaryTreeTrunc M,
    IsAncestorIn (binaryTreeTrunc M) u.1 v.1 →
      IsAncestorIn (binaryTreeTrunc M) (σ u).1 (σ v).1)

theorem isStickySubtypeMap_def {M : ℕ} {P : Set BinaryVertex} (σ : binaryTreeTrunc M → P) :
    IsStickySubtypeMap σ ↔
      (∀ v : binaryTreeTrunc M, height (σ v).1 = height v.1) ∧
      (∀ u v : binaryTreeTrunc M,
        IsAncestorIn (binaryTreeTrunc M) u.1 v.1 →
          IsAncestorIn (binaryTreeTrunc M) (σ u).1 (σ v).1) := Iff.rfl

/-- Extends a subtype-domain map $\sigma : \mathscr{B}^M \to P$ to `BinaryVertex`. -/
def extendTruncMap {M : ℕ} {P : Set BinaryVertex} (σ : binaryTreeTrunc M → P)
    (v : BinaryVertex) : BinaryVertex :=
  if hv : height v ≤ M then (σ ⟨v, mem_binaryTreeTrunc_iff.mpr hv⟩).1 else v

theorem extendTruncMap_def {M : ℕ} {P : Set BinaryVertex} (σ : binaryTreeTrunc M → P)
    (v : BinaryVertex) :
    extendTruncMap σ v =
      if hv : height v ≤ M then (σ ⟨v, mem_binaryTreeTrunc_iff.mpr hv⟩).1 else v := rfl

@[simp] theorem extendTruncMap_coe {M : ℕ} {P : Set BinaryVertex} (σ : binaryTreeTrunc M → P)
    (v : binaryTreeTrunc M) : extendTruncMap σ v.1 = (σ v).1 := by
  have hv : height v.1 ≤ M := mem_binaryTreeTrunc_iff.mp v.2; simp [extendTruncMap, hv]

theorem extendTruncMap_of_height_le {M : ℕ} {P : Set BinaryVertex} (σ : binaryTreeTrunc M → P)
    {v : BinaryVertex} (hv : height v ≤ M) :
    extendTruncMap σ v = (σ ⟨v, mem_binaryTreeTrunc_iff.mpr hv⟩).1 := by simp [extendTruncMap, hv]

@[simp] theorem isStickyMapInto_extendTruncMap_iff {M : ℕ} {P : Set BinaryVertex}
    (σ : binaryTreeTrunc M → P) :
    IsStickyMapInto M P (extendTruncMap σ) ↔ IsStickySubtypeMap σ := by
  constructor
  · rintro ⟨⟨hh, hanc⟩, _⟩
    exact ⟨fun v ↦ by simpa using hh v.1 v.2, fun u v huv ↦ by simpa using hanc u.1 u.2 v.1 v.2 huv⟩
  · rintro ⟨hh, hanc⟩
    refine ⟨⟨fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_⟩, fun v hv ↦ ?_⟩
    · rw [extendTruncMap_of_height_le σ (mem_binaryTreeTrunc_iff.mp hv)]; exact hh ⟨v, hv⟩
    · rw [extendTruncMap_of_height_le σ (mem_binaryTreeTrunc_iff.mp hu),
        extendTruncMap_of_height_le σ (mem_binaryTreeTrunc_iff.mp hv)]
      exact hanc ⟨u, hu⟩ ⟨v, hv⟩ huv
    · rw [extendTruncMap_of_height_le σ (mem_binaryTreeTrunc_iff.mp hv)]; exact (σ ⟨v, hv⟩).2

/-- Prefix characterization of subtype-domain sticky maps $\sigma : \mathscr{B}^M \to P$. -/
theorem isStickySubtypeMap_iff_prefix {M : ℕ} {P : Set BinaryVertex}
    {σ : binaryTreeTrunc M → P} :
    IsStickySubtypeMap σ ↔
      (∀ v : binaryTreeTrunc M, height (σ v).1 = height v.1) ∧
      (∀ u v : binaryTreeTrunc M, u.1.bits <+: v.1.bits → (σ u).1.bits <+: (σ v).1.bits) := by
  rw [← isStickyMapInto_extendTruncMap_iff, isStickyMapInto_iff_prefix]
  constructor
  · rintro ⟨hh, hpref, _⟩
    refine ⟨fun v ↦ by simpa using hh v.1 (mem_binaryTreeTrunc_iff.mp v.2), fun u v huv ↦ ?_⟩
    simpa using hpref u.1 v.1 (mem_binaryTreeTrunc_iff.mp u.2) (mem_binaryTreeTrunc_iff.mp v.2) huv
  · rintro ⟨hh, hpref⟩
    refine ⟨fun v hv ↦ ?_, fun u v hu hv huv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [extendTruncMap_of_height_le σ hv]; exact hh ⟨v, mem_binaryTreeTrunc_iff.mpr hv⟩
    · rw [extendTruncMap_of_height_le σ hu, extendTruncMap_of_height_le σ hv]
      exact hpref ⟨u, mem_binaryTreeTrunc_iff.mpr hu⟩ ⟨v, mem_binaryTreeTrunc_iff.mpr hv⟩ huv
    · rw [extendTruncMap_of_height_le σ hv]; exact (σ ⟨v, mem_binaryTreeTrunc_iff.mpr hv⟩).2

/-- Restricts a total sticky map `σ` into `P` on $\mathscr{B}^M$ to $\mathscr{B}^M \to P$. -/
def restrictStickyMap {M : ℕ} {P : Set BinaryVertex} (σ : BinaryVertex → BinaryVertex)
    (hσ : IsStickyMapInto M P σ) : binaryTreeTrunc M → P := fun v ↦ ⟨σ v.1, hσ.2 v.1 v.2⟩

@[simp] theorem restrictStickyMap_coe {M : ℕ} {P : Set BinaryVertex}
    (σ : BinaryVertex → BinaryVertex) (hσ : IsStickyMapInto M P σ) (v : binaryTreeTrunc M) :
    (restrictStickyMap σ hσ v).1 = σ v.1 := rfl

theorem isStickySubtypeMap_restrictStickyMap {M : ℕ} {P : Set BinaryVertex}
    (σ : BinaryVertex → BinaryVertex) (hσ : IsStickyMapInto M P σ) :
    IsStickySubtypeMap (restrictStickyMap σ hσ) :=
  ⟨fun v ↦ hσ.1.1 v.1 v.2, fun u v huv ↦ hσ.1.2 u.1 u.2 v.1 v.2 huv⟩

end Papers.arxiv_2409_12280
