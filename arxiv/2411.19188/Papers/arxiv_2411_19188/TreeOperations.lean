module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. A. Alochukwu, Audace A. V.
   Dossou-Olory, Fadekemi J. Osaye, Valisoa R. M. Rakotonarivo, Shashank Ravichandran, Sarah J.
   Selkirk, Hua Wang, Hays Whitlatch, "Characterization of Trees with Maximum Security",
   arXiv:2411.19188, https://arxiv.org/abs/2411.19188, DOI:
   https://doi.org/10.46298/dmtcs.14872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19188.Defs

/-!
# Tree Gluing (`graftRoot`) and Finite Edge Rewiring (`rewireEdges`)

Tree construction and surgery operations for Alochukwu et al.,
*Characterization of Trees with Maximum Security* (`arXiv:2411.19188`, DMTCS vol. 28:2, 2026),
formalized under standard Lean axioms:

1. Binary root attachment (`graftRoot`): gluing two rooted trees beneath a fresh root, with
   treehood, children, leaf-count, protection-number, security formulas, and sector decomposition
   (`exists_iso_graftRoot`).
2. Finite edge rewiring (`rewireEdges`): replacing edge set `del` by `add`, preserving treehood
   when connected and cardinality-balanced (`isTree_rewireEdges_of_connected`).

## Main declarations

- `Papers.arxiv_2411_19188.graftRoot`, `Papers.arxiv_2411_19188.isTree_graftRoot`,
  `Papers.arxiv_2411_19188.isProperBinaryTree_graftRoot`,
  `Papers.arxiv_2411_19188.numRootedLeaves_graftRoot`,
  `Papers.arxiv_2411_19188.protectionNumber_graftRoot_inl`,
  `Papers.arxiv_2411_19188.protectionNumber_graftRoot_inr`,
  `Papers.arxiv_2411_19188.protectionNumber_graftRoot_none`,
  `Papers.arxiv_2411_19188.security_graftRoot`,
  `Papers.arxiv_2411_19188.exists_iso_graftRoot`
- `Papers.arxiv_2411_19188.rewireEdges`,
  `Papers.arxiv_2411_19188.isTree_rewireEdges_of_connected`

## Source correspondence

- Section 2 (`sec:binary-power`, `def:T-L`, switching operations) and Section 3: `graftRoot`,
  `exists_iso_graftRoot`, `rewireEdges`, `isTree_rewireEdges_of_connected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19188

open SimpleGraph

/-! ### 1. Rooted Binary Gluing (`graftRoot`) -/

section GraftRoot

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Glue `G₁` and `G₂` beneath a fresh root `none` joined to `some (.inl r₁)` and
`some (.inr r₂)`. -/
def graftRoot (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) :
    SimpleGraph (Option (V₁ ⊕ V₂)) where
  Adj
    | none, some (.inl x) => x = r₁
    | none, some (.inr x) => x = r₂
    | some (.inl x), none => x = r₁
    | some (.inr x), none => x = r₂
    | some (.inl x), some (.inl y) => G₁.Adj x y
    | some (.inr x), some (.inr y) => G₂.Adj x y
    | _, _ => False
  symm := ⟨fun a b h ↦ by rcases a with _ | x | x <;> rcases b with _ | y | y <;>
    first | exact h | exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases a with _ | x | x
    · exact h
    · exact G₁.loopless.irrefl x h
    · exact G₂.loopless.irrefl x h⟩

theorem graftRoot_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂)
    (a b : Option (V₁ ⊕ V₂)) :
    (graftRoot G₁ G₂ r₁ r₂).Adj a b ↔ match a, b with
      | none, some (.inl x) => x = r₁
      | none, some (.inr x) => x = r₂
      | some (.inl x), none => x = r₁
      | some (.inr x), none => x = r₂
      | some (.inl x), some (.inl y) => G₁.Adj x y
      | some (.inr x), some (.inr y) => G₂.Adj x y
      | _, _ => False := Iff.rfl

/-- Decidability of adjacency in `graftRoot`. -/
instance instDecidableRelGraftRootAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (r₁ : V₁) (r₂ : V₂) : DecidableRel (graftRoot G₁ G₂ r₁ r₂).Adj := fun a b ↦ by
  rcases a with _ | x | x <;> rcases b with _ | y | y <;> rw [graftRoot_def] <;> infer_instance

@[simp, grind =] theorem graftRoot_adj_none_inl (r₁ : V₁) (r₂ : V₂) (x : V₁) :
    (graftRoot G₁ G₂ r₁ r₂).Adj none (some (.inl x)) ↔ x = r₁ := Iff.rfl

@[simp, grind =] theorem graftRoot_adj_none_inr (r₁ : V₁) (r₂ : V₂) (x : V₂) :
    (graftRoot G₁ G₂ r₁ r₂).Adj none (some (.inr x)) ↔ x = r₂ := Iff.rfl

@[simp, grind =] theorem graftRoot_adj_inl_none (r₁ : V₁) (r₂ : V₂) (x : V₁) :
    (graftRoot G₁ G₂ r₁ r₂).Adj (some (.inl x)) none ↔ x = r₁ := Iff.rfl

@[simp, grind =] theorem graftRoot_adj_inr_none (r₁ : V₁) (r₂ : V₂) (x : V₂) :
    (graftRoot G₁ G₂ r₁ r₂).Adj (some (.inr x)) none ↔ x = r₂ := Iff.rfl

@[simp, grind =] theorem graftRoot_adj_inl_inl (r₁ : V₁) (r₂ : V₂) (x y : V₁) :
    (graftRoot G₁ G₂ r₁ r₂).Adj (some (.inl x)) (some (.inl y)) ↔ G₁.Adj x y := Iff.rfl

@[simp, grind =] theorem graftRoot_adj_inr_inr (r₁ : V₁) (r₂ : V₂) (x y : V₂) :
    (graftRoot G₁ G₂ r₁ r₂).Adj (some (.inr x)) (some (.inr y)) ↔ G₂.Adj x y := Iff.rfl

theorem not_graftRoot_adj_none_none (r₁ : V₁) (r₂ : V₂) :
    ¬(graftRoot G₁ G₂ r₁ r₂).Adj none none := by
  rw [graftRoot_def]; exact id

@[simp] theorem not_graftRoot_adj_inl_inr (r₁ : V₁) (r₂ : V₂) (x : V₁) (y : V₂) :
    ¬(graftRoot G₁ G₂ r₁ r₂).Adj (some (.inl x)) (some (.inr y)) := by
  rw [graftRoot_def]; exact id

@[simp] theorem not_graftRoot_adj_inr_inl (r₁ : V₁) (r₂ : V₂) (x : V₂) (y : V₁) :
    ¬(graftRoot G₁ G₂ r₁ r₂).Adj (some (.inr x)) (some (.inl y)) := by
  rw [graftRoot_def]; exact id

/-- Symmetry isomorphism swapping the two grafted branches of `graftRoot`. -/
def graftRootSymmIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) :
    graftRoot G₁ G₂ r₁ r₂ ≃g graftRoot G₂ G₁ r₂ r₁ where
  toEquiv := Equiv.optionCongr (Equiv.sumComm V₁ V₂)
  map_rel_iff' {a b} := by rcases a with _ | x | x <;> rcases b with _ | y | y <;>
    simp [graftRoot_def]

@[simp] theorem graftRootSymmIso_none (r₁ : V₁) (r₂ : V₂) :
    graftRootSymmIso G₁ G₂ r₁ r₂ none = none := by rfl

@[simp] theorem graftRootSymmIso_inl (r₁ : V₁) (r₂ : V₂) (x : V₁) :
    graftRootSymmIso G₁ G₂ r₁ r₂ (some (.inl x)) = some (.inr x) := by rfl

@[simp] theorem graftRootSymmIso_inr (r₁ : V₁) (r₂ : V₂) (y : V₂) :
    graftRootSymmIso G₁ G₂ r₁ r₂ (some (.inr y)) = some (.inl y) := by rfl

private def graftRootInlHom (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) :
    G₁ →g graftRoot G₁ G₂ r₁ r₂ :=
  ⟨fun x ↦ some (.inl x), fun h ↦ (graftRoot_adj_inl_inl r₁ r₂ _ _).mpr h⟩

private def graftRootInrHom (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) :
    G₂ →g graftRoot G₁ G₂ r₁ r₂ :=
  ⟨fun x ↦ some (.inr x), fun h ↦ (graftRoot_adj_inr_inr r₁ r₂ _ _).mpr h⟩

private theorem isBridge_graftRoot_none_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) : (graftRoot G₁ G₂ r₁ r₂).IsBridge s(none, some (.inl r₁)) := by
  rw [isBridge_iff]; rintro ⟨p⟩
  have hpres : ∀ {c d} (q : ((graftRoot G₁ G₂ r₁ r₂).deleteEdges
      {s(none, some (.inl r₁))}).Walk c d), (∃ z, c = some (.inl z)) ↔ ∃ z, d = some (.inl z) :=
    fun q ↦ by
      induction q with
      | nil => exact Iff.rfl
      | @cons c d _ hcd _ ih =>
        refine Iff.trans ?_ ih; rw [deleteEdges_adj] at hcd
        rcases c with _ | c₁ | c₂ <;> rcases d with _ | d₁ | d₂ <;> simp_all [graftRoot_def]
  simpa using hpres p

private theorem isBridge_graftRoot_inl_inl (h₁ : G₁.IsTree) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) {x y : V₁} (hxy : G₁.Adj x y) :
    (graftRoot G₁ G₂ r₁ r₂).IsBridge s(some (.inl x), some (.inl y)) := by
  rw [isBridge_iff]; rintro ⟨p⟩
  let proj : Option (V₁ ⊕ V₂) → V₁ := Option.elim' r₁ (Sum.elim id (fun _ ↦ r₁))
  have hproj : ∀ {c d} (q : ((graftRoot G₁ G₂ r₁ r₂).deleteEdges
      {s(some (.inl x), some (.inl y))}).Walk c d),
      (G₁.deleteEdges {s(x, y)}).Reachable (proj c) (proj d) := fun q ↦ by
    induction q with
    | nil => exact Reachable.rfl
    | @cons c d _ hcd _ ih =>
      refine Reachable.trans ?_ ih; rw [deleteEdges_adj] at hcd
      rcases c with _ | c₁ | c₂ <;> rcases d with _ | d₁ | d₂
      · exact (not_graftRoot_adj_none_none r₁ r₂ hcd.1).elim
      · simp [proj, (graftRoot_adj_none_inl r₁ r₂ d₁).mp hcd.1]
      · exact Reachable.rfl
      · simp [proj, (graftRoot_adj_inl_none r₁ r₂ c₁).mp hcd.1]
      · refine Adj.reachable (deleteEdges_adj.mpr
          ⟨(graftRoot_adj_inl_inl r₁ r₂ c₁ d₁).mp hcd.1, fun h ↦ hcd.2 ?_⟩)
        dsimp only [proj] at h; simpa [Sym2.eq_iff] using h
      · exact (not_graftRoot_adj_inl_inr r₁ r₂ c₁ d₂ hcd.1).elim
      · exact Reachable.rfl
      · exact (not_graftRoot_adj_inr_inl r₁ r₂ c₂ d₁ hcd.1).elim
      · exact Reachable.rfl
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h₁.isAcyclic hxy) (hproj p)

private theorem isBridge_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {a b : V} (h : H.IsBridge s(e a, e b)) : G.IsBridge s(a, b) := by
  rw [isBridge_iff] at h ⊢; rintro ⟨p⟩
  refine h ⟨(p.map ⟨e, fun {c d} hcd ↦ ?_⟩).copy rfl rfl⟩
  rw [deleteEdges_adj] at hcd ⊢
  refine ⟨e.map_rel_iff.mpr hcd.1, fun heq ↦ hcd.2 (Set.mem_singleton_iff.mpr ?_)⟩
  exact Sym2.map.injective e.injective (by simpa using Set.mem_singleton_iff.mp heq)

/-- Grafting two trees onto a fresh root produces a tree. -/
theorem isTree_graftRoot (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) :
    (graftRoot G₁ G₂ r₁ r₂).IsTree := by
  let G := graftRoot G₁ G₂ r₁ r₂
  have hconn : G.Connected := (connected_iff _).mpr ⟨fun a b ↦ by
    have hreach : ∀ u : Option (V₁ ⊕ V₂), G.Reachable none u := fun
      | none => Reachable.rfl
      | some (.inl x) => (Adj.reachable ((graftRoot_adj_none_inl r₁ r₂ r₁).mpr rfl)).trans
          ((h₁.connected r₁ x).map (graftRootInlHom G₁ G₂ r₁ r₂))
      | some (.inr y) => (Adj.reachable ((graftRoot_adj_none_inr r₁ r₂ r₂).mpr rfl)).trans
          ((h₂.connected r₂ y).map (graftRootInrHom G₁ G₂ r₁ r₂))
    exact (hreach a).symm.trans (hreach b), ⟨none⟩⟩
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with _ | x | x <;> rcases b with _ | y | y
  · exact (not_graftRoot_adj_none_none r₁ r₂ hab).elim
  · rw [(graftRoot_adj_none_inl r₁ r₂ y).mp hab]; exact isBridge_graftRoot_none_inl G₁ G₂ r₁ r₂
  · rw [(graftRoot_adj_none_inr r₁ r₂ y).mp hab]
    exact isBridge_of_iso (graftRootSymmIso G₁ G₂ r₁ r₂) (isBridge_graftRoot_none_inl G₂ G₁ r₂ r₁)
  · rw [(graftRoot_adj_inl_none r₁ r₂ x).mp hab, Sym2.eq_swap]
    exact isBridge_graftRoot_none_inl G₁ G₂ r₁ r₂
  · exact isBridge_graftRoot_inl_inl h₁ G₂ r₁ r₂ ((graftRoot_adj_inl_inl r₁ r₂ x y).mp hab)
  · exact (not_graftRoot_adj_inl_inr r₁ r₂ x y hab).elim
  · rw [(graftRoot_adj_inr_none r₁ r₂ x).mp hab, Sym2.eq_swap]
    exact isBridge_of_iso (graftRootSymmIso G₁ G₂ r₁ r₂) (isBridge_graftRoot_none_inl G₂ G₁ r₂ r₁)
  · exact (not_graftRoot_adj_inr_inl r₁ r₂ x y hab).elim
  · exact isBridge_of_iso (graftRootSymmIso G₁ G₂ r₁ r₂)
      (isBridge_graftRoot_inl_inl h₂ G₁ r₂ r₁ ((graftRoot_adj_inr_inr r₁ r₂ x y).mp hab))

private theorem dist_graftRoot_none_inl (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂)
    (x : V₁) : (graftRoot G₁ G₂ r₁ r₂).dist none (some (.inl x)) = 1 + G₁.dist r₁ x := by
  let hG := isTree_graftRoot h₁ h₂ r₁ r₂
  let q : (graftRoot G₁ G₂ r₁ r₂).Walk none (some (.inl x)) :=
    Walk.cons ((graftRoot_adj_none_inl r₁ r₂ r₁).mpr rfl)
      ((h₁.uniquePath r₁ x).map (graftRootInlHom G₁ G₂ r₁ r₂))
  have hq : q.IsPath := Walk.cons_isPath_iff _ _ |>.mpr
    ⟨(h₁.uniquePath_isPath r₁ x).map (fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)),
      by simp [graftRootInlHom]⟩
  rw [← hG.uniquePath_length_eq_dist, ← hG.uniquePath_eq_of_isPath hq]
  simp only [q, graftRootInlHom, Walk.length_cons, Walk.length_map,
    h₁.uniquePath_length_eq_dist, add_comm]

private theorem dist_graftRoot_none_inr (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂)
    (y : V₂) : (graftRoot G₁ G₂ r₁ r₂).dist none (some (.inr y)) = 1 + G₂.dist r₂ y := by
  rw [← dist_graftRoot_none_inl h₂ h₁ r₂ r₁ y]
  exact ((graftRootSymmIso G₁ G₂ r₁ r₂).dist_eq none (some (.inr y))).symm

/-- Children of `none` in `graftRoot G₁ G₂ r₁ r₂`. -/
theorem children_graftRoot_none (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) :
    (isTree_graftRoot h₁ h₂ r₁ r₂).children none none = {some (.inl r₁), some (.inr r₂)} := by
  let hG := isTree_graftRoot h₁ h₂ r₁ r₂
  ext b; rw [IsTree.mem_children_iff, hG.isChild_def]
  rcases b with _ | x | y <;> simp

/-- Children of `some (.inl x)` in `graftRoot G₁ G₂ r₁ r₂`. -/
theorem children_graftRoot_inl (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) (x : V₁) :
    (isTree_graftRoot h₁ h₂ r₁ r₂).children none (some (.inl x)) =
      (fun y ↦ some (.inl y)) '' h₁.children r₁ x := by
  let hG := isTree_graftRoot h₁ h₂ r₁ r₂
  ext b; rw [IsTree.mem_children_iff, hG.isChild_iff_adj_and_dist_eq]
  rcases b with _ | y | y
  · simp only [graftRoot_adj_inl_none, dist_self, Set.mem_image, IsTree.mem_children_iff,
      reduceCtorEq, and_false, exists_false]
  · simp only [graftRoot_adj_inl_inl, dist_graftRoot_none_inl h₁ h₂, Set.mem_image,
      IsTree.mem_children_iff, Option.some.injEq, Sum.inl.injEq, exists_eq_right,
      h₁.isChild_iff_adj_and_dist_eq]
    exact and_congr_right fun _ ↦ by omega
  · simp

/-- Children of `some (.inr x)` in `graftRoot G₁ G₂ r₁ r₂`. -/
theorem children_graftRoot_inr (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) (x : V₂) :
    (isTree_graftRoot h₁ h₂ r₁ r₂).children none (some (.inr x)) =
      (fun y ↦ some (.inr y)) '' h₂.children r₂ x := by
  let hG := isTree_graftRoot h₁ h₂ r₁ r₂
  ext b; rw [IsTree.mem_children_iff, hG.isChild_iff_adj_and_dist_eq]
  rcases b with _ | y | y
  · simp only [graftRoot_adj_inr_none, dist_self, Set.mem_image, IsTree.mem_children_iff,
      reduceCtorEq, and_false, exists_false]
  · simp
  · simp only [graftRoot_adj_inr_inr, dist_graftRoot_none_inr h₁ h₂, Set.mem_image,
      IsTree.mem_children_iff, Option.some.injEq, Sum.inr.injEq, exists_eq_right,
      h₂.isChild_iff_adj_and_dist_eq]
    exact and_congr_right fun _ ↦ by omega

/-- Grafting two proper binary trees yields a proper binary tree at `none`. -/
theorem isProperBinaryTree_graftRoot {r₁ : V₁} {r₂ : V₂}
    (h₁ : IsProperBinaryTree G₁ r₁) (h₂ : IsProperBinaryTree G₂ r₂) :
    IsProperBinaryTree (graftRoot G₁ G₂ r₁ r₂) none := by
  refine isProperBinaryTree_iff.mpr
    ⟨isTree_graftRoot h₁.isTree h₂.isTree r₁ r₂, fun a ↦ ?_⟩
  rcases a with _ | x | x
  · right; rw [children_graftRoot_none h₁.isTree h₂.isTree]
    exact ⟨Set.toFinite _, Set.ncard_pair (by simp)⟩
  · rw [children_graftRoot_inl h₁.isTree h₂.isTree]
    rcases h₁.isRootedFullKaryTree.2 x with hem | ⟨hf, hnc⟩
    · exact Or.inl (by simp [hem])
    · exact Or.inr ⟨hf.image _, by
        rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)), hnc]⟩
  · rw [children_graftRoot_inr h₁.isTree h₂.isTree]
    rcases h₂.isRootedFullKaryTree.2 x with hem | ⟨hf, hnc⟩
    · exact Or.inl (by simp [hem])
    · exact Or.inr ⟨hf.image _, by
        rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)), hnc]⟩

/-- Number of rooted leaves of `graftRoot G₁ G₂ r₁ r₂` rooted at `none`. -/
theorem numRootedLeaves_graftRoot (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) [Fintype V₁] [Fintype V₂]
    (r₁ : V₁) (r₂ : V₂) : numRootedLeaves (isTree_graftRoot h₁ h₂ r₁ r₂) none =
      numRootedLeaves h₁ r₁ + numRootedLeaves h₂ r₂ := by
  classical
  let hG := isTree_graftRoot h₁ h₂ r₁ r₂
  have hpart : rootedLeaves hG none = (rootedLeaves h₁ r₁).image (fun x ↦ some (.inl x)) ∪
      (rootedLeaves h₂ r₂).image (fun y ↦ some (.inr y)) := by
    ext a; simp only [Finset.mem_union, Finset.mem_image, mem_rootedLeaves_iff]
    rcases a with _ | x | y
    · rw [isRootedLeaf_def, children_graftRoot_none h₁ h₂ r₁ r₂]
      simp only [reduceCtorEq, and_false, exists_false, or_self, iff_false]
      exact fun h ↦ by simpa using Set.ext_iff.mp h (some (.inl r₁))
    · rw [isRootedLeaf_def, children_graftRoot_inl h₁ h₂ r₁ r₂ x, Set.image_eq_empty,
        ← isRootedLeaf_def]; simp
    · rw [isRootedLeaf_def, children_graftRoot_inr h₁ h₂ r₁ r₂ y, Set.image_eq_empty,
        ← isRootedLeaf_def]; simp
  have hdisj : Disjoint ((rootedLeaves h₁ r₁).image (fun x : V₁ ↦ some (Sum.inl x : V₁ ⊕ V₂)))
      ((rootedLeaves h₂ r₂).image (fun y : V₂ ↦ some (Sum.inr y : V₁ ⊕ V₂))) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  rw [numRootedLeaves_def, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)),
    numRootedLeaves_def, numRootedLeaves_def]

/-- Protection number of `some (.inl x)` in `graftRoot G₁ G₂ r₁ r₂` equals its rank in `G₁`. -/
theorem protectionNumber_graftRoot_inl (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) [Fintype V₁] [Fintype V₂]
    (r₁ : V₁) (r₂ : V₂) (x : V₁) :
    protectionNumber (isTree_graftRoot h₁ h₂ r₁ r₂) none (some (.inl x)) =
      protectionNumber h₁ r₁ x := by
  classical
  let hG := isTree_graftRoot h₁ h₂ r₁ r₂
  let g : V₁ → ℕ := fun u ↦ protectionNumber hG none (some (.inl u))
  refine (protectionNumber_eq_of_step_eq h₁ r₁ g ?_ ?_ ?_ x).symm
  · intro u hu; dsimp only [g]
    rw [protectionNumber_eq_zero_iff, isRootedLeaf_def, children_graftRoot_inl h₁ h₂ r₁ r₂ u,
      (isRootedLeaf_def h₁ r₁ u).mp hu, Set.image_empty]
  · intro u _ c hc
    have hc' : some (.inl c) ∈ hG.childrenFinset none (some (.inl u)) := by
      rw [IsTree.mem_childrenFinset_iff, ← IsTree.mem_children_iff,
        children_graftRoot_inl h₁ h₂ r₁ r₂ u]; exact ⟨c, hc, rfl⟩
    dsimp only [g]; rw [protectionNumber_eq_one_add_inf'_children hG ⟨_, hc'⟩]
    have := Finset.inf'_le (fun a ↦ protectionNumber hG none a) hc'; omega
  · intro u hu
    obtain ⟨c₀, hc₀⟩ := Set.nonempty_iff_ne_empty.mpr (mt (isRootedLeaf_def h₁ r₁ u).mpr hu)
    have hne : (hG.childrenFinset none (some (.inl u))).Nonempty := ⟨some (.inl c₀), by
      rw [IsTree.mem_childrenFinset_iff, ← IsTree.mem_children_iff,
        children_graftRoot_inl h₁ h₂ r₁ r₂ u]; exact ⟨c₀, hc₀, rfl⟩⟩
    obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_inf' hne (fun a ↦ protectionNumber hG none a)
    rw [IsTree.mem_childrenFinset_iff, ← IsTree.mem_children_iff,
      children_graftRoot_inl h₁ h₂ r₁ r₂ u] at hb_mem
    obtain ⟨c, hc, rfl⟩ := hb_mem
    exact ⟨c, hc, by dsimp only [g]; rw [protectionNumber_eq_one_add_inf'_children hG hne, hb_eq]⟩

/-- Protection number of `some (.inr y)` in `graftRoot G₁ G₂ r₁ r₂` equals its rank in `G₂`. -/
theorem protectionNumber_graftRoot_inr (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) [Fintype V₁] [Fintype V₂]
    (r₁ : V₁) (r₂ : V₂) (y : V₂) :
    protectionNumber (isTree_graftRoot h₁ h₂ r₁ r₂) none (some (.inr y)) =
      protectionNumber h₂ r₂ y := by
  have heq := iso_protectionNumber_eq (graftRootSymmIso G₁ G₂ r₁ r₂)
    (isTree_graftRoot h₁ h₂ r₁ r₂) none (some (.inr y))
  rw [graftRootSymmIso_none, graftRootSymmIso_inr,
    protectionNumber_graftRoot_inl h₂ h₁ r₂ r₁ y] at heq
  exact heq.symm

/-- Protection number of the fresh root `none` in `graftRoot G₁ G₂ r₁ r₂`. -/
theorem protectionNumber_graftRoot_none (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) [Fintype V₁] [Fintype V₂]
    (r₁ : V₁) (r₂ : V₂) : protectionNumber (isTree_graftRoot h₁ h₂ r₁ r₂) none none =
      1 + min (protectionNumber h₁ r₁ r₁) (protectionNumber h₂ r₂ r₂) := by
  rw [protectionNumber_eq_one_add_min (isTree_graftRoot h₁ h₂ r₁ r₂)
      (children_graftRoot_none h₁ h₂ r₁ r₂),
    protectionNumber_graftRoot_inl h₁ h₂, protectionNumber_graftRoot_inr h₁ h₂]

/-- Security of `graftRoot G₁ G₂ r₁ r₂` rooted at `none`. -/
theorem security_graftRoot (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) [Fintype V₁] [Fintype V₂]
    (r₁ : V₁) (r₂ : V₂) : security (isTree_graftRoot h₁ h₂ r₁ r₂) none =
      (1 + min (protectionNumber h₁ r₁ r₁) (protectionNumber h₂ r₂ r₂)) +
        security h₁ r₁ + security h₂ r₂ := by
  rw [security_def, Fintype.sum_option, Fintype.sum_sum_type,
    protectionNumber_graftRoot_none h₁ h₂ r₁ r₂]
  simp_rw [protectionNumber_graftRoot_inl h₁ h₂, protectionNumber_graftRoot_inr h₁ h₂]
  rw [← security_def h₁ r₁, ← security_def h₂ r₂]; omega

/-- Any proper binary tree whose root is not a leaf decomposes as `graftRoot` of the induced
subtrees on its two child sectors. -/
theorem exists_iso_graftRoot {V : Type*} {T : SimpleGraph V} {r : V}
    (hT : IsProperBinaryTree T r) (hr : ¬IsRootedLeaf hT.isTree r r) :
    ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ hT.isTree.children r r = {c₁, c₂} ∧
      ∃ e : T ≃g graftRoot (T.induce (hT.isTree.sector r c₁))
          (T.induce (hT.isTree.sector r c₂))
          ⟨c₁, hT.isTree.self_mem_sector r c₁⟩ ⟨c₂, hT.isTree.self_mem_sector r c₂⟩,
        e r = none := by
  classical
  obtain ⟨c₁, c₂, hne, hch⟩ := exists_children_pair_of_not_isRootedLeaf hT hr
  let hTree := hT.isTree; let S₁ := hTree.sector r c₁; let S₂ := hTree.sector r c₂
  have hc₁ : hTree.IsChild r r c₁ := by rw [← IsTree.mem_children_iff, hch]; simp
  have hc₂ : hTree.IsChild r r c₂ := by rw [← IsTree.mem_children_iff, hch]; simp
  have hdisj : Disjoint S₁ S₂ := hTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne
  have hr₁ : r ∉ S₁ := hTree.notMem_sector_of_isChild hc₁
  have hr₂ : r ∉ S₂ := hTree.notMem_sector_of_isChild hc₂
  have hcover : ∀ w : V, w ≠ r → w ∈ S₁ ∨ w ∈ S₂ := fun w hw ↦ by
    obtain ⟨c, ⟨hrc, hwc⟩, -⟩ := (hTree.mem_sector_ne_iff_existsUnique_child (o := r) (u := r)
      (v := w)).mp ⟨hTree.isAncestor_root r w, hw⟩
    have hc_mem : c ∈ hTree.children r r := hrc
    rw [hch] at hc_mem
    rcases hc_mem with rfl | rfl
    · exact Or.inl hwc
    · exact Or.inr hwc
  let G := graftRoot (T.induce S₁) (T.induce S₂)
    ⟨c₁, hTree.self_mem_sector r c₁⟩ ⟨c₂, hTree.self_mem_sector r c₂⟩
  let toFun : V → Option (S₁ ⊕ S₂) := fun w ↦ if hwr : w = r then none else
    if hw₁ : w ∈ S₁ then some (.inl ⟨w, hw₁⟩) else some (.inr ⟨w, (hcover w hwr).resolve_left hw₁⟩)
  let invFun : Option (S₁ ⊕ S₂) → V := fun | none => r | some (.inl x) => x.1 | some (.inr y) => y.1
  have hleft : Function.LeftInverse invFun toFun := fun w ↦ by
    dsimp only [toFun]; split_ifs with h <;> simp [invFun, h]
  have hright : Function.RightInverse invFun toFun := fun a ↦ by
    rcases a with _ | x | y
    · dsimp only [invFun, toFun]; simp
    · simp only [invFun, toFun, show x.1 ≠ r from fun h ↦ hr₁ (h ▸ x.2), ↓reduceDIte, x.2]
    · simp only [invFun, toFun, show y.1 ≠ r from fun h ↦ hr₂ (h ▸ y.2), ↓reduceDIte,
        Set.disjoint_left.mp hdisj.symm y.2]
  have hno_cross : ∀ (x : S₁) (y : S₂), ¬T.Adj x.1 y.1 := fun x y hadj ↦
    ((hTree.adj_iff_isChild_or_isChild (o := r)).mp hadj).elim
      (fun hxy ↦ Set.disjoint_left.mp hdisj (hTree.isAncestor_trans x.2 hxy.isAncestor) y.2)
      (fun hyx ↦ Set.disjoint_left.mp hdisj x.2 (hTree.isAncestor_trans y.2 hyx.isAncestor))
  have hroot_mem : ∀ w : V, T.Adj r w → w = c₁ ∨ w = c₂ := fun w hadj ↦ by
    have hw : w ∈ hTree.children r r := ⟨hadj, hTree.isAncestor_root r w⟩
    rw [hch] at hw; exact hw
  have hinv_adj : ∀ a b : Option (S₁ ⊕ S₂), T.Adj (invFun a) (invFun b) ↔ G.Adj a b := fun a b ↦ by
    rcases a with _ | x | x <;> rcases b with _ | y | y <;> dsimp only [invFun, G]
    · simp
    · rw [graftRoot_adj_none_inl]
      refine ⟨fun h ↦ (hroot_mem y.1 h).elim (fun hy ↦ Subtype.ext hy) fun hy ↦
        (Set.disjoint_left.mp hdisj y.2 (hy ▸ hTree.self_mem_sector r c₂)).elim,
        fun hy ↦ Subtype.ext_iff.mp hy ▸ hc₁.adj⟩
    · rw [graftRoot_adj_none_inr]
      refine ⟨fun h ↦ (hroot_mem y.1 h).elim (fun hy ↦
        (Set.disjoint_left.mp hdisj (hy ▸ hTree.self_mem_sector r c₁) y.2).elim)
        (fun hy ↦ Subtype.ext hy), fun hy ↦ Subtype.ext_iff.mp hy ▸ hc₂.adj⟩
    · rw [graftRoot_adj_inl_none]
      refine ⟨fun h ↦ (hroot_mem x.1 h.symm).elim (fun hx ↦ Subtype.ext hx) fun hx ↦
        (Set.disjoint_left.mp hdisj x.2 (hx ▸ hTree.self_mem_sector r c₂)).elim,
        fun hx ↦ Subtype.ext_iff.mp hx ▸ hc₁.adj.symm⟩
    · rfl
    · simp [hno_cross x y]
    · rw [graftRoot_adj_inr_none]
      refine ⟨fun h ↦ (hroot_mem x.1 h.symm).elim (fun hx ↦
        (Set.disjoint_left.mp hdisj (hx ▸ hTree.self_mem_sector r c₁) x.2).elim)
        (fun hx ↦ Subtype.ext hx), fun hx ↦ Subtype.ext_iff.mp hx ▸ hc₂.adj.symm⟩
    · simp only [not_graftRoot_adj_inr_inl, iff_false]
      exact fun (h : T.Adj x.1 y.1) ↦ hno_cross y x h.symm
    · rfl
  let eInv : G ≃g T := ⟨⟨invFun, toFun, hright, hleft⟩, fun {a b} ↦ hinv_adj a b⟩
  refine ⟨c₁, c₂, hne, hch, eInv.symm, ?_⟩
  change toFun r = none; dsimp only [toFun]; simp

end GraftRoot

/-! ### 2. Finite Edge Rewiring (`rewireEdges`) -/

section RewireEdges

variable {V : Type*}

/-- Replace a set `del` of edges in `G` by a set `add` of edges. -/
def rewireEdges (G : SimpleGraph V) (del add : Set (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges del ⊔ SimpleGraph.fromEdgeSet add

theorem rewireEdges_def (G : SimpleGraph V) (del add : Set (Sym2 V)) :
    rewireEdges G del add = G.deleteEdges del ⊔ SimpleGraph.fromEdgeSet add := by rfl

/-- Decidability of adjacency in `rewireEdges`. -/
instance instDecidableRelRewireEdgesAdj (G : SimpleGraph V) (del add : Set (Sym2 V))
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ del)]
    [DecidablePred (· ∈ add)] : DecidableRel (rewireEdges G del add).Adj :=
  inferInstanceAs <| DecidableRel (G.deleteEdges del ⊔ SimpleGraph.fromEdgeSet add).Adj

@[simp, grind =] theorem rewireEdges_adj (G : SimpleGraph V) (del add : Set (Sym2 V)) {u v : V} :
    (rewireEdges G del add).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ∉ del) ∨ (s(u, v) ∈ add ∧ u ≠ v) := by
  rw [rewireEdges_def, sup_adj, deleteEdges_adj, fromEdgeSet_adj]

/-- Exact edge set of `rewireEdges G del add`. -/
theorem edgeSet_rewireEdges (G : SimpleGraph V) (del add : Set (Sym2 V)) :
    (rewireEdges G del add).edgeSet = (G.edgeSet \ del) ∪ (add \ Sym2.diagSet) := by
  rw [rewireEdges_def, edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet]

/-- Edge set of `rewireEdges G del add` when `add` contains no diagonal loops. -/
theorem edgeSet_rewireEdges_of_disjoint (G : SimpleGraph V) (del add : Set (Sym2 V))
    (hdiag : Disjoint add Sym2.diagSet) :
    (rewireEdges G del add).edgeSet = (G.edgeSet \ del) ∪ add := by
  rw [edgeSet_rewireEdges, hdiag.sdiff_eq_left]

private theorem reachable_or_reachable_deleteEdges_singleton {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (w : V) :
    (G.deleteEdges {s(u, v)}).Reachable u w ∨ (G.deleteEdges {s(u, v)}).Reachable v w := by
  obtain ⟨p⟩ := hconn u w
  have aux : ∀ {a b : V} (q : G.Walk a b),
      ((G.deleteEdges {s(u, v)}).Reachable u a ∨ (G.deleteEdges {s(u, v)}).Reachable v a) →
      (G.deleteEdges {s(u, v)}).Reachable u b ∨ (G.deleteEdges {s(u, v)}).Reachable v b :=
    fun q hstart ↦ by
      induction q with
      | nil => exact hstart
      | @cons a b c hab _ ih =>
        refine ih ?_; by_cases hmem : s(a, b) ∈ ({s(u, v)} : Set (Sym2 V))
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr Reachable.rfl
          · exact Or.inl Reachable.rfl
        · exact hstart.elim (fun h ↦ Or.inl (h.trans (deleteEdges_adj.mpr ⟨hab, hmem⟩).reachable))
            (fun h ↦ Or.inr (h.trans (deleteEdges_adj.mpr ⟨hab, hmem⟩).reachable))
  exact aux p (Or.inl Reachable.rfl)

/-- Rewiring finitely many edges of a tree by equally many edges preserves treehood when
connected. -/
theorem isTree_rewireEdges_of_connected {G : SimpleGraph V} (hG : G.IsTree)
    {del add : Set (Sym2 V)} (hdel_sub : del ⊆ G.edgeSet) (hdisj : Disjoint add (G.edgeSet \ del))
    (hdiag : Disjoint add Sym2.diagSet) (hdel_fin : del.Finite) (hadd_fin : add.Finite)
    (hcard : del.ncard = add.ncard) (hconn : (rewireEdges G del add).Connected) :
    (rewireEdges G del add).IsTree := by
  classical
  suffices h : ∀ n : ℕ, ∀ {G : SimpleGraph V} {del add : Set (Sym2 V)},
      G.IsTree → del ⊆ G.edgeSet → Disjoint add (G.edgeSet \ del) →
      Disjoint add Sym2.diagSet → del.Finite → add.Finite →
      del.ncard = n → add.ncard = n → (rewireEdges G del add).Connected →
      (rewireEdges G del add).IsTree from
    h del.ncard hG hdel_sub hdisj hdiag hdel_fin hadd_fin rfl hcard.symm hconn
  intro n; induction n with
  | zero =>
    intro G del add hG _ _ _ hdel_fin hadd_fin hn1 hn2 _
    obtain rfl := (Set.ncard_eq_zero hdel_fin).mp hn1
    obtain rfl := (Set.ncard_eq_zero hadd_fin).mp hn2
    simpa [rewireEdges_def, deleteEdges_empty] using hG
  | succ n ih =>
    intro G del add hG hdel_sub hdisj hdiag hdel_fin hadd_fin hn1 hn2 hconn
    obtain ⟨e, he_del⟩ := Set.nonempty_of_ncard_ne_zero (by omega : del.ncard ≠ 0)
    obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e
    have he_eq : e = s(u, v) := huv.symm; subst he_eq
    have hbr :=
      isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic ((mem_edgeSet G).1 (hdel_sub he_del))
    let H := G.deleteEdges {s(u, v)}; let S : Set V := {w : V | H.Reachable u w}
    obtain ⟨p⟩ := hconn u v
    obtain ⟨d, -, hx_S, hy_S⟩ :=
      p.exists_boundary_dart S Reachable.rfl (fun hv ↦ isBridge_iff.mp hbr hv)
    let x := d.fst; let y := d.snd
    have hxy_add : s(x, y) ∈ add := by
      have hadj := d.adj; rw [rewireEdges_adj] at hadj
      rcases hadj with ⟨hxy_G, hxy_ndel⟩ | ⟨hxy_add, _⟩
      · exact (hy_S (hx_S.trans (deleteEdges_adj.mpr
          ⟨hxy_G, fun h ↦ hxy_ndel ((Set.mem_singleton_iff.mp h).symm ▸ he_del)⟩).reachable)).elim
      · exact hxy_add
    have hxy_nH : ¬H.Reachable x y := fun h ↦ hy_S (hx_S.trans h)
    let G₁ : SimpleGraph V := H ⊔ edge x y
    have hG₁_conn : G₁.Connected := by
      have hreach_uv : G₁.Reachable u v :=
        (hx_S.mono le_sup_left).trans ((Adj.reachable (Or.inr
          ((edge_adj x y x y).mpr ⟨Or.inl ⟨rfl, rfl⟩, d.adj.ne⟩))).trans
          (((reachable_or_reachable_deleteEdges_singleton hG.connected y).resolve_left
            hy_S).symm.mono le_sup_left))
      refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨u⟩⟩
      have ha := (reachable_or_reachable_deleteEdges_singleton hG.connected a).elim
        (fun h ↦ h.mono le_sup_left) (fun h ↦ hreach_uv.trans (h.mono le_sup_left))
      have hb := (reachable_or_reachable_deleteEdges_singleton hG.connected b).elim
        (fun h ↦ h.mono le_sup_left) (fun h ↦ hreach_uv.trans (h.mono le_sup_left))
      exact ha.symm.trans hb
    have hG₁ : G₁.IsTree :=
      ⟨hG₁_conn, (hG.isAcyclic.anti (deleteEdges_le _)).sup_edge_of_not_reachable hxy_nH⟩
    have hG₁_edge : G₁.edgeSet = (G.edgeSet \ {s(u, v)}) ∪ {s(x, y)} := by
      rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne d.adj.ne]
    let del' := del \ {s(u, v)}; let add' := add \ {s(x, y)}
    have hnot_G_or_eq : s(x, y) = s(u, v) ∨ s(x, y) ∉ G.edgeSet := by
      by_cases h : s(x, y) = s(u, v)
      · exact Or.inl h
      · exact Or.inr fun hxG ↦
          hxy_nH ((mem_edgeSet H).1 (by rw [edgeSet_deleteEdges]; exact ⟨hxG, h⟩)).reachable
    have heq_graph : rewireEdges G₁ del' add' = rewireEdges G del add := by
      rw [← edgeSet_inj, edgeSet_rewireEdges_of_disjoint _ _ _ (hdiag.mono_left Set.sdiff_subset),
        edgeSet_rewireEdges_of_disjoint _ _ _ hdiag, hG₁_edge]
      ext z; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, del']
      refine ⟨?_, ?_⟩
      · rintro (⟨⟨hzG, hzne⟩ | rfl, hzndel⟩ | ⟨hzadd, _⟩)
        exacts [Or.inl ⟨hzG, fun hd ↦ hzndel ⟨hd, hzne⟩⟩, Or.inr hxy_add, Or.inr hzadd]
      · rintro (⟨hzG, hzndel⟩ | hzadd)
        · exact Or.inl ⟨Or.inl ⟨hzG, fun h ↦ hzndel (h ▸ he_del)⟩, fun h ↦ hzndel h.1⟩
        · by_cases hzx : z = s(x, y)
          · subst hzx
            exact Or.inl ⟨Or.inr rfl, fun h ↦ hnot_G_or_eq.elim h.2 fun hn ↦ hn (hdel_sub h.1)⟩
          · exact Or.inr ⟨hzadd, hzx⟩
    have hdisj' : Disjoint add' (G₁.edgeSet \ del') := Set.disjoint_left.mpr fun z hza hzG₁ ↦ by
      rw [hG₁_edge] at hzG₁; rcases hzG₁ with ⟨⟨hzG, hzne⟩ | rfl, hzndel⟩
      · exact Set.disjoint_left.mp hdisj hza.1 ⟨hzG, fun h ↦ hzndel ⟨h, hzne⟩⟩
      · exact hza.2 rfl
    have hdel'_card : del'.ncard = n := by
      dsimp only [del']; have := Set.ncard_sdiff_singleton_add_one he_del hdel_fin; omega
    have hadd'_card : add'.ncard = n := by
      dsimp only [add']; have := Set.ncard_sdiff_singleton_add_one hxy_add hadd_fin; omega
    rw [← heq_graph]
    exact ih hG₁ (fun z hz ↦ hG₁_edge ▸ Or.inl ⟨hdel_sub hz.1, hz.2⟩) hdisj'
      (hdiag.mono_left Set.sdiff_subset) hdel_fin.sdiff hadd_fin.sdiff hdel'_card hadd'_card
      (heq_graph ▸ hconn)

end RewireEdges

end Papers.arxiv_2411_19188
