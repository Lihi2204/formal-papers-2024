module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2409_11559.InvariantsCorr

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_11559.Simplifications

/-!
# Decorated Trees: General Additive Formulas for Global Multiplicity $M$

This module proves Theorem 4.16 (`sfcv073btFbhd8SwAQedfffGnUd21653OLlp743`) of Cassou-Noguès
and Daigle (`arXiv:2409.11559v3`) under standard Lean axioms, expressing $M(\mathcal{T})$ for
an arbitrary pseudo-rooted decorated tree in terms of branch multiplicities $M(\mathcal{T}_X)$,
correction terms $\mathfrak{M}(\mathcal{T}, X)$, and intersection numbers $I(X, Y)$.

## Main declarations

* `PseudoRootedTree.M_eq_sum_arrowSubTree_add_corrM_sub_interNum`:
  general single-arrow additive formula for $M(\mathcal{T})$.
* `PseudoRootedTree.M_eq_sum_subTree_add_corrM_sub_interNum_partition`,
  `PseudoRootedTree.M_eq_sum_subTree_add_corrM_sub_interNum_partition_fin`:
  general partition additive formulas for $M(\mathcal{T})$ over `Finset (Finset A)` and
  `Fin n → Finset A`.
-/

namespace Papers.arxiv_2409_11559

public section

universe u

namespace PseudoRootedTree

section AdditiveM

variable {V A : Type u} [Fintype V] [Fintype A]

/-! #### Graph embedding from `T` into `T.splitLeft hadj` and subtree comparison for Eq. (76d2) -/

private noncomputable abbrev splitArrowLeftExplicit (T : PseudoRootedTree V A) {v : V} {α : A}
    (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    PseudoRootedTree (T.tree.CutVert (.inl v) (.inr α) ⊕ Unit)
      (T.tree.CutArrow (.inl v) (.inr α) ⊕ (Unit ⊕ Fin (T.tree.splitDegree hadj))) :=
  ⟨T.tree.splitLeft hadj,
    .inl ⟨T.root, T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj T.root⟩,
    T.tree.isPseudoRoot_splitLeft_arrow hadj T.is_pseudoRoot⟩

private theorem splitArrowLeft_eq_explicit (T : PseudoRootedTree V A) {v : V} {α : A}
    (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    T.splitArrowLeft hadj = splitArrowLeftExplicit T hadj := by
  have ht := T.splitArrowLeft_tree hadj
  have hr := T.splitArrowLeft_root hadj
  cases h : T.splitArrowLeft hadj with
  | mk t r hp =>
    rw [h] at ht hr; dsimp only at ht hr; subst ht; subst hr; rfl

private theorem isPath_append_cons_nil {X : Type*} {G : SimpleGraph X} {x y z : X}
    {p : G.Walk x y} (hp : p.IsPath) (h : G.Adj y z) (hz : z ∉ p.support) :
    (p.append (.cons h .nil)).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
    show (SimpleGraph.Walk.cons h .nil).support.tail = [z] from rfl, List.nodup_append]
  exact ⟨hp.support_nodup, List.nodup_singleton _, fun _ ha _ hb hab ↦
    hz ((List.mem_singleton.mp hb ▸ hab) ▸ ha)⟩

private theorem mem_edges_map_iff_of_injective {X Y : Type*} {G : SimpleGraph X}
    {H : SimpleGraph Y} (e : G →g H) (he : Function.Injective e) {a b : X} (p : G.Walk a b)
    (u v : X) : s(e u, e v) ∈ (p.map e).edges ↔ s(u, v) ∈ p.edges := by
  rw [SimpleGraph.Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨e', he', hm⟩ ↦ Sym2.map.injective he
      (show Sym2.map e e' = Sym2.map e s(u, v) from hm) ▸ he',
    fun h ↦ ⟨s(u, v), h, rfl⟩⟩

private noncomputable def origToSplitHom (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.graph →g (T.splitLeft hadj).graph where
  toFun := by
    classical
    exact fun
      | .inl w => .inl (.inl ⟨w, T.notMem_edges_uniquePath_inl_of_adj_inr hadj w⟩)
      | .inr β => if h : β = α then .inl (.inr ())
          else .inr (.inl ⟨β, (T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β).mpr h⟩)
  map_rel' {x y} h := by
    classical
    have huniq : ∀ {z : V ⊕ A}, T.graph.Adj (.inr α) z → z = .inl v := fun hz ↦
      ((T.arrowNeighbor_spec α).2 _ hz).trans ((T.arrowNeighbor_spec α).2 (.inl v) hadj.symm).symm
    rcases x with u | β₁ <;> rcases y with w | β₂
    · exact (T.splitLeft_adj_liftCell_iff hadj _ _).mpr h
    · by_cases hβ₂ : β₂ = α
      · subst hβ₂; simp only [↓reduceDIte]
        obtain rfl : u = v := Sum.inl.inj (huniq h.symm); exact T.splitLeft_adj_anchor_z hadj
      · simp only [hβ₂, ↓reduceDIte]
        exact (T.splitLeft_adj_liftCell_iff hadj _
          ((T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β₂).mpr hβ₂)).mpr h
    · by_cases hβ₁ : β₁ = α
      · subst hβ₁; simp only [↓reduceDIte]
        obtain rfl : w = v := Sum.inl.inj (huniq h); exact T.splitLeft_adj_z_anchor hadj
      · simp only [hβ₁, ↓reduceDIte]
        exact (T.splitLeft_adj_liftCell_iff hadj
          ((T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β₁).mpr hβ₁) _).mpr h
    · by_cases hβ₁ : β₁ = α <;> by_cases hβ₂ : β₂ = α <;> simp only [hβ₁, hβ₂, ↓reduceDIte]
      · exact (h.ne (by rw [hβ₁, hβ₂])).elim
      · subst hβ₁; exact (Sum.inl_ne_inr (huniq h).symm).elim
      · subst hβ₂; exact (Sum.inl_ne_inr (huniq h.symm).symm).elim
      · exact (T.splitLeft_adj_liftCell_iff hadj
          ((T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β₁).mpr hβ₁)
          ((T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β₂).mpr hβ₂)).mpr h

private theorem origToSplitHom_inl (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (w : V) :
    origToSplitHom T hadj (.inl w) =
      .inl (.inl ⟨w, T.notMem_edges_uniquePath_inl_of_adj_inr hadj w⟩) := rfl

private theorem origToSplitHom_inr_self (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) :
    origToSplitHom T hadj (.inr α) = .inl (.inr ()) := by classical simp [origToSplitHom]

private theorem origToSplitHom_inr_ne (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) {β : A} (hβ : β ≠ α) :
    origToSplitHom T hadj (.inr β) =
      .inr (.inl ⟨β, (T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β).mpr hβ⟩) := by
  classical simp [origToSplitHom, hβ]

private theorem origToSplitHom_injective (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) : Function.Injective (origToSplitHom T hadj) := by
  intro x y h
  rcases x with u | β₁ <;> rcases y with w | β₂
  · exact congrArg Sum.inl (Subtype.mk.inj (Sum.inl.inj (Sum.inl.inj h)))
  · by_cases h₂ : β₂ = α <;> simp [origToSplitHom, h₂] at h
  · by_cases h₁ : β₁ = α <;> simp [origToSplitHom, h₁] at h
  · by_cases h₁ : β₁ = α <;> by_cases h₂ : β₂ = α
    · rw [h₁, h₂]
    · rw [h₁, origToSplitHom_inr_self, origToSplitHom_inr_ne _ _ h₂] at h; cases h
    · rw [h₂, origToSplitHom_inr_ne _ _ h₁, origToSplitHom_inr_self] at h; cases h
    · rw [origToSplitHom_inr_ne _ _ h₁, origToSplitHom_inr_ne _ _ h₂] at h
      exact congrArg Sum.inr (Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj h)))

private theorem origToSplitHom_ne_new (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (x : V ⊕ A)
    (γ : Unit ⊕ Fin (T.splitDegree hadj)) : origToSplitHom T hadj x ≠ .inr (.inr γ) := by
  rcases x with w | β
  · simp [origToSplitHom_inl]
  · by_cases hβ : β = α <;> simp [origToSplitHom, hβ]

private theorem splitLeft_uniquePath_origToSplitHom (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (x y : V ⊕ A) :
    (T.splitLeft hadj).uniquePath (origToSplitHom T hadj x) (origToSplitHom T hadj y) =
      (T.uniquePath x y).map (origToSplitHom T hadj) :=
  (T.splitLeft hadj).uniquePath_eq_of_isPath
    ((T.uniquePath_isPath x y).map (origToSplitHom_injective T hadj))

private theorem splitLeft_uniquePath_orig_unitArrow (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (x : V ⊕ A) (j : Fin (T.splitDegree hadj)) :
    (T.splitLeft hadj).uniquePath (origToSplitHom T hadj x) (.inr (.inr (.inr j))) =
      ((T.uniquePath x (.inr α)).map (origToSplitHom T hadj)).append
        (.cons (by rw [origToSplitHom_inr_self]; exact T.splitLeft_adj_z_unitArrow hadj j) .nil) :=
  (T.splitLeft hadj).uniquePath_eq_of_isPath <| isPath_append_cons_nil
    ((T.uniquePath_isPath x (.inr α)).map (origToSplitHom_injective T hadj)) _ fun hmem ↦ by
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
      obtain ⟨u, _, hu⟩ := hmem; exact origToSplitHom_ne_new T hadj u (.inr j) hu

private theorem splitLeft_adj_orig_inl_exists (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (u : V) {c : T.SplitCell hadj}
    (hc : (T.splitLeft hadj).graph.Adj (origToSplitHom T hadj (.inl u)) c) :
    ∃ (y : V ⊕ A) (hy : T.graph.Adj (.inl u) y),
      origToSplitHom T hadj y = c ∧ (T.splitLeft hadj).adjDec hc = T.adjDec hy := by
  have hu := T.notMem_edges_uniquePath_inl_of_adj_inr hadj u
  rcases c with (w | ⟨⟩) | (β | γ)
  · exact ⟨.inl w.1, (T.splitLeft_adj_liftCell_iff hadj hu w.2).mp hc, rfl,
      T.splitLeft_adjDec_liftCell hadj hu w.2 hc⟩
  · have hanc : origToSplitHom T hadj (.inl u) = T.splitAnchor hadj :=
      ((T.splitLeft_adj_z_right_iff hadj _).mp hc).resolve_right (by rintro ⟨_, h⟩; cases h)
    have huv : u = v := by
      rw [origToSplitHom_inl, T.splitAnchor_def, T.splitLiftCell_inl] at hanc
      exact congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj hanc))
    refine ⟨.inr α, huv ▸ hadj, origToSplitHom_inr_self T hadj, ?_⟩
    rw [(T.splitLeft hadj).adjDec_congr hanc rfl hc (T.splitLeft_adj_anchor_z hadj),
      T.splitLeft_adjDec_anchor_z hadj]
    exact T.adjDec_congr (congrArg Sum.inl huv.symm) rfl hadj (huv ▸ hadj)
  · have hβ_ne : β.1 ≠ α := (T.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β.1).mp β.2
    exact ⟨.inr β.1, (T.splitLeft_adj_liftCell_iff hadj hu β.2).mp hc,
      origToSplitHom_inr_ne T hadj hβ_ne, T.splitLeft_adjDec_liftCell hadj hu β.2 hc⟩
  · exfalso; cases (T.splitLeft_adj_new_right_iff hadj _ γ).mp hc

private theorem M_arrowSubTree_congr {W B : Type u} [Fintype W] [Fintype B]
    {T₁ T₂ : PseudoRootedTree W B} (hT : T₁ = T₂) {β : B}
    (h₁ : β ∈ T₁.tree.nonZeroArrows) (h₂ : β ∈ T₂.tree.nonZeroArrows) :
    (T₁.arrowSubTree h₁).tree.M = (T₂.arrowSubTree h₂).tree.M := by subst hT; rfl

/-- For any old arrow `β₀ ∈ 𝔸` (`β₀.1 ≠ α`), the single-arrow subtree `(T₁)_{β₀}` is isomorphic to
`T_{β₀}`, so they have equal multiplicity `M`. -/
private theorem M_arrowSubTree_splitArrowLeft_inl (T : PseudoRootedTree V A) {v : V} {α : A}
    (hadj : T.tree.graph.Adj (.inl v) (.inr α)) (β₀ : T.tree.CutArrow (.inl v) (.inr α))
    (hβ : β₀.1 ∈ T.tree.nonZeroArrows) :
    ((T.splitArrowLeft hadj).arrowSubTree
      (show (.inl β₀ : T.tree.CutArrow (.inl v) (.inr α) ⊕
          (Unit ⊕ Fin (T.tree.splitDegree hadj))) ∈ (T.splitArrowLeft hadj).tree.nonZeroArrows by
        rw [T.splitArrowLeft_tree, DecoratedTree.mem_nonZeroArrows, T.tree.splitLeft_f_inl]
        exact T.tree.mem_nonZeroArrows.mp hβ)).tree.M =
      (T.arrowSubTree hβ).tree.M := by
  classical
  let T₁ := splitArrowLeftExplicit T hadj
  have hβ_ne : β₀.1 ≠ α := (T.tree.notMem_edges_uniquePath_inr_of_adj_inr_iff hadj β₀.1).mp β₀.2
  have hβ₁ : (.inl β₀ : T.tree.CutArrow (.inl v) (.inr α) ⊕
      (Unit ⊕ Fin (T.tree.splitDegree hadj))) ∈ T₁.tree.nonZeroArrows := by
    rw [DecoratedTree.mem_nonZeroArrows]; change (T.tree.splitLeft hadj).f (.inl β₀) ≠ 0
    rw [T.tree.splitLeft_f_inl]; exact T.tree.mem_nonZeroArrows.mp hβ
  rw [M_arrowSubTree_congr (splitArrowLeft_eq_explicit T hadj) _ hβ₁,
    T₁.arrowSubTree_def hβ₁, T.arrowSubTree_def hβ]
  let S :=
    (T.subTree {β₀.1} (Finset.singleton_subset_iff.mpr hβ) (Finset.singleton_nonempty _)).tree
  let S₁ := (T₁.subTree {.inl β₀} (Finset.singleton_subset_iff.mpr hβ₁)
    (Finset.singleton_nonempty _)).tree
  have hβ₀_eq : (.inr (.inl β₀) : T.tree.SplitCell hadj) = origToSplitHom T.tree hadj (.inr β₀.1) :=
    (origToSplitHom_inr_ne T.tree hadj hβ_ne).symm
  have hsupp_iff : ∀ u : T.tree.CutVert (.inl v) (.inr α) ⊕ Unit,
      (Sum.inl u ∈ (T₁.tree.uniquePath (.inl T₁.root) (.inr (.inl β₀))).support) ↔
        ∃ w : V, u = .inl ⟨w, T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj w⟩ ∧
          Sum.inl w ∈ (T.tree.uniquePath (.inl T.root) (.inr β₀.1)).support := fun u ↦ by
    have hgen : ∀ (c : T.tree.SplitCell hadj), c = origToSplitHom T.tree hadj (.inr β₀.1) →
        ((Sum.inl u ∈ ((T.tree.splitLeft hadj).uniquePath
            (origToSplitHom T.tree hadj (.inl T.root)) c).support) ↔
          ∃ w : V, u = .inl ⟨w, T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj w⟩ ∧
            Sum.inl w ∈ (T.tree.uniquePath (.inl T.root) (.inr β₀.1)).support) := by
      rintro _ rfl
      rw [splitLeft_uniquePath_origToSplitHom, SimpleGraph.Walk.support_map, List.mem_map]
      refine ⟨fun ⟨x, hx, hx_eq⟩ ↦ ?_, fun ⟨w, hw, hx⟩ ↦ ⟨.inl w, hx, hw ▸ rfl⟩⟩
      rcases x with w | γ
      · exact ⟨w, (Sum.inl.inj hx_eq).symm, hx⟩
      · rcases T.tree.eq_endpoints_of_inr_mem_support (T.tree.uniquePath_isPath _ _) hx with h1 | h2
        · exact (Sum.inl_ne_inr h1.symm).elim
        · rw [Sum.inr.inj h2, origToSplitHom_inr_ne T.tree hadj hβ_ne] at hx_eq; cases hx_eq
    exact hgen _ hβ₀_eq
  let vEquiv : T.SubTreeVert {β₀.1} ≃ T₁.SubTreeVert {.inl β₀} :=
    { toFun := fun w ↦ ⟨.inl ⟨w.1, T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj w.1⟩,
        (mem_subTreeVert_singleton_iff T₁ (.inl β₀) _).mpr
          ((hsupp_iff _).mpr ⟨w.1, rfl, (mem_subTreeVert_singleton_iff T β₀.1 w.1).mp w.2⟩)⟩
      invFun := fun
        | ⟨.inl w, hu⟩ => ⟨w.1, (mem_subTreeVert_singleton_iff T β₀.1 w.1).mpr <| by
            obtain ⟨_, hw', h3⟩ := (hsupp_iff (.inl w)).mp
              ((mem_subTreeVert_singleton_iff T₁ (.inl β₀) (.inl w)).mp hu)
            exact (Subtype.mk.inj (Sum.inl.inj hw')) ▸ h3⟩
        | ⟨.inr (), hu⟩ => absurd (by
            obtain ⟨_, hw', _⟩ := (hsupp_iff (.inr ())).mp
              ((mem_subTreeVert_singleton_iff T₁ (.inl β₀) (.inr ())).mp hu); cases hw') id
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun
        | ⟨.inl _, _⟩ => Subtype.ext rfl
        | ⟨.inr (), hu⟩ => by
            obtain ⟨_, hw', _⟩ := (hsupp_iff (.inr ())).mp
              ((mem_subTreeVert_singleton_iff T₁ (.inl β₀) (.inr ())).mp hu); cases hw' }
  have hcoeff_vEquiv : ∀ w : T.SubTreeVert {β₀.1},
      T₁.subTreeCoeff {.inl β₀} (vEquiv w) = T.subTreeCoeff {β₀.1} w := fun w ↦ by
    have hgen : ∀ (c : T.tree.SplitCell hadj), c = origToSplitHom T.tree hadj (.inr β₀.1) →
        (T.tree.splitLeft hadj).pathBigQ
            ((T.tree.splitLeft hadj).uniquePath (origToSplitHom T.tree hadj (.inl T.root)) c)
            (origToSplitHom T.tree hadj (.inl w.1)) =
          T.tree.pathBigQ (T.tree.uniquePath (.inl T.root) (.inr β₀.1)) (.inl w.1) := by
      rintro _ rfl
      refine DecoratedTree.pathBigQ_eq_of_hom (origToSplitHom T.tree hadj)
        (origToSplitHom_injective T.tree hadj)
        _ _ (.inl w.1) (fun hz₁ ↦ splitLeft_adj_orig_inl_exists T.tree hadj w.1 hz₁) fun z ↦ by
          rw [splitLeft_uniquePath_origToSplitHom]
          exact mem_edges_map_iff_of_injective _ (origToSplitHom_injective T.tree hadj) _ _ _
    exact (T₁.subTreeCoeff_singleton (.inl β₀) _).trans
      ((hgen _ hβ₀_eq).trans (T.subTreeCoeff_singleton β₀.1 w).symm)
  let aEquiv : ({ γ : A // γ ∈ ({β₀.1} : Finset A) } ⊕
      { w : T.SubTreeVert {β₀.1} // T.subTreeCoeff {β₀.1} w ≠ 1 }) ≃
      ({ γ : T.tree.CutArrow (.inl v) (.inr α) ⊕ (Unit ⊕ Fin (T.tree.splitDegree hadj)) //
          γ ∈ ({Sum.inl β₀} : Finset _) } ⊕
        { u : T₁.SubTreeVert {.inl β₀} // T₁.subTreeCoeff {.inl β₀} u ≠ 1 }) :=
    Equiv.sumCongr
      ⟨fun _ ↦ ⟨.inl β₀, Finset.mem_singleton_self _⟩, fun _ ↦ ⟨β₀.1, Finset.mem_singleton_self _⟩,
        fun γ ↦ Subtype.ext (Finset.mem_singleton.mp γ.2).symm,
        fun γ ↦ Subtype.ext (Finset.mem_singleton.mp γ.2).symm⟩
      ⟨fun w ↦ ⟨vEquiv w.1, by rw [hcoeff_vEquiv]; exact w.2⟩,
        fun u ↦ ⟨vEquiv.symm u.1, by rw [← hcoeff_vEquiv, vEquiv.apply_symm_apply]; exact u.2⟩,
        fun w ↦ Subtype.ext (vEquiv.symm_apply_apply w.1),
        fun u ↦ Subtype.ext (vEquiv.apply_symm_apply u.1)⟩
  let φ : S.Iso S₁ :=
    { vertEquiv := vEquiv
      arrowEquiv := aEquiv
      adj_iff := fun x y ↦ by
        rcases x with w₁ | (γ₁ | d₁) <;> rcases y with w₂ | (γ₂ | d₂) <;>
          simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, aEquiv, Equiv.coe_fn_mk]
        · refine (T₁.subTree_adj_old_iff _ _ _ (.inl (vEquiv w₁)) (.inl (vEquiv w₂))).trans ?_
          refine Iff.trans ?_ (T.subTree_adj_old_iff _ _ _ (.inl w₁) (.inl w₂)).symm
          rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inl, T.subTreePrimeIncl_inl,
            T.subTreePrimeIncl_inl]
          exact (T.tree.splitLiftCell_inl hadj w₁.1 _).symm ▸
            (T.tree.splitLiftCell_inl hadj w₂.1 _).symm ▸ T.tree.splitLeft_adj_liftCell_iff hadj _ _
        · have hγ₂ : γ₂.1 = β₀.1 := Finset.mem_singleton.mp γ₂.2
          refine (T₁.subTree_adj_old_iff _ _ _ (.inl (vEquiv w₁))
            (.inr ⟨.inl β₀, Finset.mem_singleton_self _⟩)).trans ?_
          refine Iff.trans ?_ (T.subTree_adj_old_iff _ _ _ (.inl w₁) (.inr γ₂)).symm
          rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inr, T.subTreePrimeIncl_inl,
            T.subTreePrimeIncl_inr, hγ₂]
          exact (T.tree.splitLiftCell_inl hadj w₁.1 _).symm ▸
            (T.tree.splitLiftCell_inr hadj β₀.1 β₀.2).symm ▸
            T.tree.splitLeft_adj_liftCell_iff hadj _ β₀.2
        · rw [T₁.subTree_adj_added_right_iff, T.subTree_adj_added_right_iff]
          simp [vEquiv.injective.eq_iff]
        · have hγ₁ : γ₁.1 = β₀.1 := Finset.mem_singleton.mp γ₁.2
          refine (T₁.subTree_adj_old_iff _ _ _ (.inr ⟨.inl β₀, Finset.mem_singleton_self _⟩)
            (.inl (vEquiv w₂))).trans ?_
          refine Iff.trans ?_ (T.subTree_adj_old_iff _ _ _ (.inr γ₁) (.inl w₂)).symm
          rw [T₁.subTreePrimeIncl_inr, T₁.subTreePrimeIncl_inl, T.subTreePrimeIncl_inr,
            T.subTreePrimeIncl_inl, hγ₁]
          exact (T.tree.splitLiftCell_inr hadj β₀.1 β₀.2).symm ▸
            (T.tree.splitLiftCell_inl hadj w₂.1 _).symm ▸
            T.tree.splitLeft_adj_liftCell_iff hadj β₀.2 _
        · refine (T₁.subTree_adj_old_iff _ _ _ (.inr ⟨.inl β₀, Finset.mem_singleton_self _⟩)
            (.inr ⟨.inl β₀, Finset.mem_singleton_self _⟩)).trans ?_
          refine Iff.trans ?_ (T.subTree_adj_old_iff _ _ _ (.inr γ₁) (.inr γ₂)).symm
          rw [T₁.subTreePrimeIncl_inr, T.subTreePrimeIncl_inr, T.subTreePrimeIncl_inr,
            Finset.mem_singleton.mp γ₁.2, Finset.mem_singleton.mp γ₂.2]
          simp
        · rw [T₁.subTree_adj_added_right_iff, T.subTree_adj_added_right_iff]; simp
        · rw [T₁.subTree_adj_added_iff, T.subTree_adj_added_iff]; simp [vEquiv.injective.eq_iff]
        · rw [T₁.subTree_adj_added_iff, T.subTree_adj_added_iff]; simp
        · rw [T₁.subTree_adj_added_iff, T.subTree_adj_added_iff]; simp
      f_map := fun a ↦ by
        rcases a with γ | d
        · exact (T₁.subTree_f_inl _ _ _ ⟨.inl β₀, _⟩).trans <|
            (T.tree.splitLeft_f_inl hadj β₀).trans <|
              (congrArg T.tree.f (Finset.mem_singleton.mp γ.2).symm).trans
                (T.subTree_f_inl _ _ _ γ).symm
        · exact (T₁.subTree_f_inr _ _ _ _).trans (T.subTree_f_inr _ _ _ d).symm
      adjDec_map := fun {x y} h₁ h₂ ↦ by
        rcases x with w₁ | (γ₁ | d₁) <;> rcases y with w₂ | (γ₂ | d₂)
        · have h1' : T.tree.graph.Adj (.inl w₁.1) (.inl w₂.1) := by
            have h := (T.subTree_adj_old_iff _ _ _ (.inl w₁) (.inl w₂)).mp h₁
            rwa [T.subTreePrimeIncl_inl, T.subTreePrimeIncl_inl] at h
          have hLift := (T.tree.splitLeft_adj_liftCell_iff hadj
            (T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj w₁.1)
            (T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj w₂.1)).mpr h1'
          exact (T₁.subTree_adjDec_old _ _ _ (x := .inl (vEquiv w₁)) (y := .inl (vEquiv w₂))
              h₂).trans <|
            ((T.tree.splitLeft hadj).adjDec_congr
              ((T₁.subTreePrimeIncl_inl _ _).trans (T.tree.splitLiftCell_inl _ _ _).symm)
              ((T₁.subTreePrimeIncl_inl _ _).trans (T.tree.splitLiftCell_inl _ _ _).symm)
              _ hLift).trans <| (T.tree.splitLeft_adjDec_liftCell hadj _ _ hLift).trans <|
              (T.tree.adjDec_congr (T.subTreePrimeIncl_inl _ _).symm
                (T.subTreePrimeIncl_inl _ _).symm _ _).trans
                (T.subTree_adjDec_old _ _ _ (x := .inl w₁) (y := .inl w₂) h₁).symm
        · have hγ₂ : γ₂.1 = β₀.1 := Finset.mem_singleton.mp γ₂.2
          have h1' : T.tree.graph.Adj (.inl w₁.1) (.inr β₀.1) := by
            have h := (T.subTree_adj_old_iff _ _ _ (.inl w₁) (.inr γ₂)).mp h₁
            rwa [T.subTreePrimeIncl_inl, T.subTreePrimeIncl_inr, hγ₂] at h
          have hLift := (T.tree.splitLeft_adj_liftCell_iff hadj
            (T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj w₁.1) β₀.2).mpr h1'
          exact (T₁.subTree_adjDec_old _ _ _ (x := .inl (vEquiv w₁))
              (y := .inr ⟨.inl β₀, Finset.mem_singleton_self _⟩) h₂).trans <|
            ((T.tree.splitLeft hadj).adjDec_congr
              ((T₁.subTreePrimeIncl_inl _ _).trans (T.tree.splitLiftCell_inl _ _ _).symm)
              ((T₁.subTreePrimeIncl_inr _ _).trans (T.tree.splitLiftCell_inr _ _ _).symm)
              _ hLift).trans <| (T.tree.splitLeft_adjDec_liftCell hadj _ _ hLift).trans <|
              (T.tree.adjDec_congr (T.subTreePrimeIncl_inl _ _).symm
                (by rw [T.subTreePrimeIncl_inr, hγ₂]) _ _).trans
                (T.subTree_adjDec_old _ _ _ (x := .inl w₁) (y := .inr γ₂) h₁).symm
        · have hw : w₁ = d₂.1 := Sum.inl.inj ((T.subTree_adj_added_right_iff _ _ _ _ _).mp h₁)
          subst hw
          exact (T₁.subTree_adjDec_added _ _ _ ⟨vEquiv d₂.1, _⟩ h₂).trans <|
            (hcoeff_vEquiv d₂.1).trans (T.subTree_adjDec_added _ _ _ d₂ h₁).symm
        all_goals exact (S₁.adjDec_inr h₂).trans (S.adjDec_inr h₁).symm }
  exact φ.M_eq

/-- Key comparison for a new unit arrow `j ∈ 𝔹` in `T₁ = T.splitArrowLeft hadj`:
$F(\alpha) \cdot M((\mathcal{T}_1)_j) = M(\mathcal{T}_\alpha) + F(\alpha)(a_1 a_2 - a_2)$. -/
private theorem splitDegree_mul_M_arrowSubTree_splitArrowLeft_unitArrow (T : PseudoRootedTree V A)
    {v : V} {α : A} (hα : α ∈ T.tree.nonZeroArrows) (hadj : T.tree.graph.Adj (.inl v) (.inr α))
    (j : Fin (T.tree.splitDegree hadj)) :
    (T.tree.splitDegree hadj : ℤ) *
        ((T.splitArrowLeft hadj).arrowSubTree
          (show (.inr (.inr j) : T.tree.CutArrow (.inl v) (.inr α) ⊕
              (Unit ⊕ Fin (T.tree.splitDegree hadj))) ∈
              (T.splitArrowLeft hadj).tree.nonZeroArrows by
            rw [T.splitArrowLeft_tree, DecoratedTree.mem_nonZeroArrows,
              T.tree.splitLeft_f_unitArrow]; exact one_ne_zero)).tree.M =
      (T.arrowSubTree hα).tree.M +
        (T.tree.splitDegree hadj : ℤ) *
          (T.tree.splitParamA1 hadj * T.tree.splitParamA2 hadj - T.tree.splitParamA2 hadj) := by
  classical
  let T₁ := splitArrowLeftExplicit T hadj
  let d := T.tree.splitDegree hadj; let a₁ := T.tree.splitParamA1 hadj
  let a₂ := T.tree.splitParamA2 hadj
  let β : T.tree.CutArrow (.inl v) (.inr α) ⊕ (Unit ⊕ Fin d) := .inr (.inr j)
  have hd_pos : 0 < d := T.tree.splitDegree_nonZeroArrow_pos hα hadj
  have hx1 : T.tree.splitParamX1 hadj = -a₂ := by
    rw [T.tree.splitParamX1_def hadj, ite_eq_right_iff.mpr fun h0 ↦ (hd_pos.ne' h0).elim]
  have hβ₁ : β ∈ T₁.tree.nonZeroArrows := by
    rw [DecoratedTree.mem_nonZeroArrows]; change (T.tree.splitLeft hadj).f (.inr (.inr j)) ≠ 0
    rw [T.tree.splitLeft_f_unitArrow]; exact one_ne_zero
  rw [M_arrowSubTree_congr (splitArrowLeft_eq_explicit T hadj) _ hβ₁,
    T₁.arrowSubTree_def hβ₁, T.arrowSubTree_def hα]
  let S := (T.subTree {α} (Finset.singleton_subset_iff.mpr hα) (Finset.singleton_nonempty α)).tree
  let S₁ :=
    (T₁.subTree {β} (Finset.singleton_subset_iff.mpr hβ₁) (Finset.singleton_nonempty β)).tree
  have hpath := splitLeft_uniquePath_orig_unitArrow T.tree hadj (.inl T.root) j
  have hpath_supp : (T₁.tree.uniquePath (.inl T₁.root) (.inr β)).support =
      ((T.tree.uniquePath (.inl T.root) (.inr α)).map (origToSplitHom T.tree hadj)).support ++
        [.inr β] :=
    (congrArg SimpleGraph.Walk.support hpath).trans (SimpleGraph.Walk.support_append _ _)
  have hpath_edges : (T₁.tree.uniquePath (.inl T₁.root) (.inr β)).edges =
      ((T.tree.uniquePath (.inl T.root) (.inr α)).map (origToSplitHom T.tree hadj)).edges ++
        [s(origToSplitHom T.tree hadj (.inr α), .inr β)] :=
    (congrArg SimpleGraph.Walk.edges hpath).trans (SimpleGraph.Walk.edges_append _ _)
  have hv_edge : s(.inl v, .inr α) ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).edges :=
    T.tree.mem_edges_uniquePath_of_adj_inr (by simp) hadj
  have hsupp_iff : ∀ u : T.tree.CutVert (.inl v) (.inr α) ⊕ Unit,
      (Sum.inl u ∈ (T₁.tree.uniquePath (.inl T₁.root) (.inr β)).support) ↔
        u = .inr () ∨ ∃ w : V, u = .inl ⟨w, T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj w⟩ ∧
          Sum.inl w ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := fun u ↦ by
    rw [hpath_supp, List.mem_append, SimpleGraph.Walk.support_map, List.mem_map]
    simp only [List.mem_singleton, Sum.inl_ne_inr, or_false]
    refine ⟨fun ⟨x, hx, hx_eq⟩ ↦ ?_, by
      rintro (rfl | ⟨w, rfl, hw⟩)
      · exact ⟨.inr α, (T.tree.uniquePath _ _).end_mem_support, origToSplitHom_inr_self T.tree hadj⟩
      · exact ⟨.inl w, hw, rfl⟩⟩
    rcases x with w | γ
    · exact Or.inr ⟨w, (Sum.inl.inj hx_eq).symm, hx⟩
    · rcases T.tree.eq_endpoints_of_inr_mem_support (T.tree.uniquePath_isPath _ _) hx with h1 | h2
      · exact (Sum.inl_ne_inr h1.symm).elim
      · rw [Sum.inr.inj h2, origToSplitHom_inr_self] at hx_eq; exact Or.inl (Sum.inl.inj hx_eq).symm
  let z₁V : T₁.SubTreeVert {β} :=
    ⟨.inr (), (mem_subTreeVert_singleton_iff T₁ β _).mpr ((hsupp_iff (.inr ())).mpr (Or.inl rfl))⟩
  let liftV : T.SubTreeVert {α} → T₁.SubTreeVert {β} := fun w ↦
    ⟨.inl ⟨w.1, T.tree.notMem_edges_uniquePath_inl_of_adj_inr hadj w.1⟩,
      (mem_subTreeVert_singleton_iff T₁ β _).mpr
        ((hsupp_iff _).mpr (Or.inr ⟨w.1, rfl, (mem_subTreeVert_singleton_iff T α w.1).mp w.2⟩))⟩
  have hliftV_inj : Function.Injective liftV := fun _ _ h ↦
    Subtype.ext (Subtype.mk.inj (Sum.inl.inj (congrArg Subtype.val h)))
  have hliftV_ne_z₁ : ∀ w, liftV w ≠ z₁V := fun _ h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
  have hcoeff_lift : ∀ w : T.SubTreeVert {α},
      T₁.subTreeCoeff {β} (liftV w) = T.subTreeCoeff {α} w := fun w ↦ by
    rw [T₁.subTreeCoeff_singleton, T.subTreeCoeff_singleton]
    refine DecoratedTree.pathBigQ_eq_of_hom (origToSplitHom T.tree hadj)
      (origToSplitHom_injective T.tree hadj)
      _ _ (.inl w.1) (fun hz₁ ↦ splitLeft_adj_orig_inl_exists T.tree hadj w.1 hz₁) fun y ↦ ?_
    rw [hpath_edges, List.mem_append, List.mem_singleton,
      mem_edges_map_iff_of_injective _ (origToSplitHom_injective T.tree hadj)]
    refine or_iff_left fun hEq ↦ ?_
    rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact origToSplitHom_ne_new T.tree hadj y (.inr j) h2
    · exact origToSplitHom_ne_new T.tree hadj (.inl w.1) (.inr j) h1
  have hcoeff_z₁ : T₁.subTreeCoeff {β} z₁V = a₁ := by
    rw [T₁.subTreeCoeff_singleton, T₁.tree.pathBigQ_eq_prod_neighbors]
    let Sz := (Set.toFinite { z : { z // T₁.tree.graph.Adj (.inl (.inr ())) z } |
      s(.inl (.inr ()), z.1) ∉ (T₁.tree.uniquePath (.inl T₁.root) (.inr β)).edges }).toFinset
    let w_zero : { z // T₁.tree.graph.Adj (.inl (.inr ())) z } :=
      ⟨.inr (.inr (.inl ())), T.tree.splitLeft_adj_z_zeroArrow hadj⟩
    have hanc_edge : s(.inl (.inr ()), T.tree.splitAnchor hadj) ∈
        (T₁.tree.uniquePath (.inl T₁.root) (.inr β)).edges := by
      rw [hpath_edges, List.mem_append, SimpleGraph.Walk.edges_map, List.mem_map]
      refine Or.inl ⟨s(.inl v, .inr α), hv_edge, ?_⟩
      change s(origToSplitHom T.tree hadj (.inl v), origToSplitHom T.tree hadj (.inr α)) = _
      rw [origToSplitHom_inl, origToSplitHom_inr_self, Sym2.eq_swap, T.tree.splitAnchor_def,
        T.tree.splitLiftCell_inl]
    have hzero_mem : w_zero ∈ Sz := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hpath_edges, List.mem_append,
        SimpleGraph.Walk.edges_map, List.mem_map, not_or]
      refine ⟨fun ⟨e, _, heq⟩ ↦ ?_, by simp [origToSplitHom_inr_self, β, w_zero]⟩
      induction e with | h c₁ c₂ =>
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact origToSplitHom_ne_new T.tree hadj c₂ (.inl ()) h2
      · exact origToSplitHom_ne_new T.tree hadj c₁ (.inl ()) h1
    rw [← Finset.mul_prod_erase Sz (fun z ↦ T₁.tree.adjDec z.2) hzero_mem,
      show T₁.tree.adjDec w_zero.2 = a₁ from T.tree.splitLeft_adjDec_z_zeroArrow hadj]
    suffices h1 : (∏ z ∈ Sz.erase w_zero, T₁.tree.adjDec z.2) = 1 by rw [h1, mul_one]
    refine Finset.prod_eq_one fun z hz ↦ ?_
    obtain ⟨hz_ne, hz_Sz⟩ := Finset.mem_erase.mp hz
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz_Sz
    rcases (T.tree.splitLeft_adj_z_left_iff hadj z.1).mp z.2 with hanc | ⟨⟨⟩ | k, hγ⟩
    · exact (hz_Sz (hanc ▸ hanc_edge)).elim
    · exact (hz_ne (Subtype.ext hγ)).elim
    · exact (T₁.tree.adjDec_congr rfl hγ z.2 (T.tree.splitLeft_adj_z_unitArrow hadj k)).trans
        (T.tree.splitLeft_adjDec_z_unitArrow hadj k)
  let embFun : (T.SubTreeVert {α} ⊕ ({ γ : A // γ ∈ ({α} : Finset A) } ⊕
        { w : T.SubTreeVert {α} // T.subTreeCoeff {α} w ≠ 1 })) →
      (T₁.SubTreeVert {β} ⊕ ({ γ // γ ∈ ({β} : Finset _) } ⊕
        { u : T₁.SubTreeVert {β} // T₁.subTreeCoeff {β} u ≠ 1 }))
    | .inl w => .inl (liftV w)
    | .inr (.inl _) => .inl z₁V
    | .inr (.inr dw) => .inr (.inr ⟨liftV dw.1, by rw [hcoeff_lift]; exact dw.2⟩)
  have hemb_inj : Function.Injective embFun := fun x y h ↦ by
    rcases x with w₁ | (γ₁ | d₁) <;> rcases y with w₂ | (γ₂ | d₂) <;>
      simp only [embFun, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl (hliftV_inj h)
    · exact (hliftV_ne_z₁ w₁ h).elim
    · exact (hliftV_ne_z₁ w₂ h.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl)
        (Subtype.ext ((Finset.mem_singleton.mp γ₁.2).trans (Finset.mem_singleton.mp γ₂.2).symm))
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (hliftV_inj h))
  let emb : S.graph →g S₁.graph :=
    { toFun := embFun
      map_rel' := fun {x y} h ↦ by
        have huniq : ∀ {w : V}, T.tree.graph.Adj (.inl w) (.inr α) → w = v := fun hw ↦
          Sum.inl.inj (((T.tree.arrowNeighbor_spec α).2 _ hw.symm).trans
            ((T.tree.arrowNeighbor_spec α).2 (.inl v) hadj.symm).symm)
        rcases x with w₁ | (γ₁ | d₁) <;> rcases y with w₂ | (γ₂ | d₂) <;> dsimp only [embFun]
        · refine (T₁.subTree_adj_old_iff _ _ _ (.inl (liftV w₁)) (.inl (liftV w₂))).mpr ?_
          rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inl]
          have h' := (T.subTree_adj_old_iff _ _ _ (.inl w₁) (.inl w₂)).mp h
          rw [T.subTreePrimeIncl_inl, T.subTreePrimeIncl_inl] at h'
          exact (T.tree.splitLiftCell_inl hadj w₁.1 _).symm ▸
            (T.tree.splitLiftCell_inl hadj w₂.1 _).symm ▸
            (T.tree.splitLeft_adj_liftCell_iff hadj _ _).mpr h'
        · have h' := (T.subTree_adj_old_iff _ _ _ (.inl w₁) (.inr γ₂)).mp h
          rw [T.subTreePrimeIncl_inl, T.subTreePrimeIncl_inr, Finset.mem_singleton.mp γ₂.2] at h'
          refine (T₁.subTree_adj_old_iff _ _ _ (.inl (liftV w₁)) (.inl z₁V)).mpr ?_
          rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inl]
          have hm := (origToSplitHom T.tree hadj).map_rel (huniq h' ▸ hadj)
          rwa [origToSplitHom_inl, origToSplitHom_inr_self] at hm
        · rw [T₁.subTree_adj_added_right_iff]; rw [T.subTree_adj_added_right_iff] at h
          exact congrArg (Sum.inl ∘ liftV) (Sum.inl.inj h)
        · have h' := (T.subTree_adj_old_iff _ _ _ (.inr γ₁) (.inl w₂)).mp h
          rw [T.subTreePrimeIncl_inr, T.subTreePrimeIncl_inl, Finset.mem_singleton.mp γ₁.2] at h'
          refine (T₁.subTree_adj_old_iff _ _ _ (.inl z₁V) (.inl (liftV w₂))).mpr ?_
          rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inl]
          have hm := (origToSplitHom T.tree hadj).map_rel (huniq h'.symm ▸ hadj.symm)
          rwa [origToSplitHom_inl, origToSplitHom_inr_self] at hm
        · have h' := (T.subTree_adj_old_iff _ _ _ (.inr γ₁) (.inr γ₂)).mp h
          rw [T.subTreePrimeIncl_inr, T.subTreePrimeIncl_inr, Finset.mem_singleton.mp γ₁.2,
            Finset.mem_singleton.mp γ₂.2] at h'; exact (h'.ne rfl).elim
        · rw [T.subTree_adj_added_right_iff] at h; cases h
        · rw [T₁.subTree_adj_added_iff]; rw [T.subTree_adj_added_iff] at h
          exact congrArg (Sum.inl ∘ liftV) (Sum.inl.inj h)
        · rw [T.subTree_adj_added_iff] at h; cases h
        · rw [T.subTree_adj_added_iff] at h; cases h }
  let αS : { γ : A // γ ∈ ({α} : Finset A) } := ⟨α, Finset.mem_singleton_self α⟩
  let βS : { γ // γ ∈ ({β} : Finset _) } := ⟨β, Finset.mem_singleton_self β⟩
  let vV : T.SubTreeVert {α} :=
    ⟨v, (mem_subTreeVert_singleton_iff T α v).mpr
      ((T.tree.uniquePath _ _).fst_mem_support_of_mem_edges hv_edge)⟩
  have hS₁_z₁_β : S₁.graph.Adj (.inl z₁V) (.inr (.inl βS)) := by
    refine (T₁.subTree_adj_old_iff _ _ _ (.inl z₁V) (.inr βS)).mpr ?_
    rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inr]
    exact T.tree.splitLeft_adj_z_unitArrow hadj j
  have hemb_ne_β : ∀ x, emb x ≠ .inr (.inl βS) := by rintro (w | (γ | dw)) <;> simp [emb, embFun]
  have hS_not_zero : ∀ γ : { γ : A // γ ∈ ({α} : Finset A) },
      (.inr (.inl γ) : T.SubTreeVert {α} ⊕ _) ∉ S.zeroCells := fun γ hx ↦ by
    rw [S.mem_zeroCells, S.isZeroCell_inr, S.mem_zeroArrows, T.subTree_f_inl,
      Finset.mem_singleton.mp γ.2] at hx
    exact T.tree.mem_nonZeroArrows.mp hα hx
  have hS_zero_to_S₁ : ∀ {x}, x ∈ S.zeroCells → emb x ∈ S₁.zeroCells := fun {x} hx ↦ by
    rcases x with w | (γ | dw)
    · exact S₁.mem_zeroCells.mpr (S₁.isZeroCell_inl _)
    · exact (hS_not_zero γ hx).elim
    · exact S₁.mem_zeroCells.mpr
        (S₁.isZeroCell_inr.mpr (S₁.mem_zeroArrows.mpr (T₁.subTree_f_inr _ _ _ _)))
  have hS₁_adj_emb_zero : ∀ {x} (_hx : x ∈ S.zeroCells) {y₁}
      (hy₁ : S₁.graph.Adj (emb x) y₁),
      ∃ (y : _) (hy : S.graph.Adj x y), emb y = y₁ ∧ S₁.adjDec hy₁ = S.adjDec hy :=
    fun {x} hx {y₁} hy₁ ↦ by
    rcases x with w | (γ | dw)
    · rcases y₁ with u₁ | (γ₁ | du₁)
      · have h' := (T₁.subTree_adj_old_iff _ _ _ (.inl (liftV w)) (.inl u₁)).mp hy₁
        rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inl] at h'
        obtain ⟨y₀, hy₀, hy₀_eq, hdec⟩ := splitLeft_adj_orig_inl_exists T.tree hadj w.1 h'
        rcases y₀ with w' | γ'
        · rw [origToSplitHom_inl] at hy₀_eq
          have hw'_mem : Sum.inl w' ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := by
            rcases (hsupp_iff u₁.1).mp
                ((mem_subTreeVert_singleton_iff T₁ β u₁.1).mp u₁.2) with h1 | ⟨_, h2, h3⟩
            · rw [h1] at hy₀_eq; cases Sum.inl.inj hy₀_eq
            · rw [h2] at hy₀_eq; exact (Subtype.mk.inj (Sum.inl.inj (Sum.inl.inj hy₀_eq))) ▸ h3
          let w'V : T.SubTreeVert {α} := ⟨w', (mem_subTreeVert_singleton_iff T α w').mpr hw'_mem⟩
          have hadjS : S.graph.Adj (.inl w) (.inl w'V) :=
            (T.subTree_adj_old_iff _ _ _ (.inl w) (.inl w'V)).mpr
              (by rwa [T.subTreePrimeIncl_inl, T.subTreePrimeIncl_inl])
          refine ⟨.inl w'V, hadjS, congrArg Sum.inl (Subtype.ext (Sum.inl.inj hy₀_eq)),
            (T₁.subTree_adjDec_old _ _ _ (x := .inl (liftV w)) (y := .inl u₁) hy₁).trans <|
              ((T.tree.splitLeft hadj).adjDec_congr (T₁.subTreePrimeIncl_inl _ _)
                (T₁.subTreePrimeIncl_inl _ _) _ _).trans <| hdec.trans <|
                (T.tree.adjDec_congr (T.subTreePrimeIncl_inl _ _).symm
                  (T.subTreePrimeIncl_inl _ _).symm _ _).trans
                  (T.subTree_adjDec_old _ _ _ (x := .inl w) (y := .inl w'V) hadjS).symm⟩
        · by_cases hγ' : γ' = α
          · subst hγ'; rw [origToSplitHom_inr_self] at hy₀_eq
            have hadjS : S.graph.Adj (.inl w) (.inr (.inl αS)) :=
              (T.subTree_adj_old_iff _ _ _ (.inl w) (.inr αS)).mpr
                (by rwa [T.subTreePrimeIncl_inl, T.subTreePrimeIncl_inr])
            refine ⟨.inr (.inl αS), hadjS, congrArg Sum.inl (Subtype.ext (Sum.inl.inj hy₀_eq)),
              (T₁.subTree_adjDec_old _ _ _ (x := .inl (liftV w)) (y := .inl u₁) hy₁).trans <|
                ((T.tree.splitLeft hadj).adjDec_congr (T₁.subTreePrimeIncl_inl _ _)
                  (T₁.subTreePrimeIncl_inl _ _) _ _).trans <| hdec.trans <|
                  (T.tree.adjDec_congr (T.subTreePrimeIncl_inl _ _).symm
                    (T.subTreePrimeIncl_inr _ _).symm _ _).trans
                    (T.subTree_adjDec_old _ _ _ (x := .inl w) (y := .inr αS) hadjS).symm⟩
          · rw [origToSplitHom_inr_ne T.tree hadj hγ'] at hy₀_eq; cases hy₀_eq
      · have h' := (T₁.subTree_adj_old_iff _ _ _ (.inl (liftV w)) (.inr γ₁)).mp hy₁
        rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inr, Finset.mem_singleton.mp γ₁.2] at h'
        cases Sum.inl.inj ((T.tree.splitLeft_adj_new_right_iff hadj _ (.inr j)).mp h')
      · have hEq : liftV w = du₁.1 :=
          Sum.inl.inj ((T₁.subTree_adj_added_right_iff _ _ _ _ _).mp hy₁)
        have hne : T.subTreeCoeff {α} w ≠ 1 := by rw [← hcoeff_lift w, hEq]; exact du₁.2
        let dw : { w : T.SubTreeVert {α} // T.subTreeCoeff {α} w ≠ 1 } := ⟨w, hne⟩
        have hadjS : S.graph.Adj (.inl w) (.inr (.inr dw)) :=
          (T.subTree_adj_added_right_iff _ _ _ _ _).mpr rfl
        have hdu : du₁ = ⟨liftV w, by rw [hcoeff_lift]; exact hne⟩ := Subtype.ext hEq.symm
        subst hdu
        exact ⟨.inr (.inr dw), hadjS, by simp [emb, embFun, dw],
          (T₁.subTree_adjDec_added _ _ _ ⟨liftV w, _⟩ hy₁).trans <|
            (hcoeff_lift w).trans (T.subTree_adjDec_added _ _ _ dw hadjS).symm⟩
    · exact (hS_not_zero γ hx).elim
    · have hadjS : S.graph.Adj (.inr (.inr dw)) (.inl dw.1) :=
        (T.subTree_adj_added_iff _ _ _ _ _).mpr rfl
      exact ⟨.inl dw.1, hadjS, ((T₁.subTree_adj_added_iff _ _ _ _ _).mp hy₁).symm,
        (S₁.adjDec_inr hy₁).trans (S.adjDec_inr hadjS).symm⟩
  have hval_emb : ∀ x ∈ S.zeroCells, S₁.valency (emb x) = S.valency x := fun x hx ↦ by
    rw [S₁.valency_eq_ncard_neighborSet, S.valency_eq_ncard_neighborSet,
      show S₁.graph.neighborSet (emb x) = emb '' S.graph.neighborSet x by
        ext y₁; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
        exact ⟨fun hy₁ ↦ let ⟨y, hy, heq, _⟩ := hS₁_adj_emb_zero hx hy₁; ⟨y, hy, heq⟩,
          fun ⟨y, hy, heq⟩ ↦ heq ▸ emb.map_rel hy⟩,
      Set.ncard_image_of_injective _ (show Function.Injective emb from hemb_inj)]
  have hS₁_z₁_adj_iff : ∀ y₁, S₁.graph.Adj (.inl z₁V) y₁ ↔
      y₁ = .inl (liftV vV) ∨ y₁ = .inr (.inl βS) ∨
        ∃ h : T₁.subTreeCoeff {β} z₁V ≠ 1, y₁ = .inr (.inr ⟨z₁V, h⟩) := fun y₁ ↦ by
    refine ⟨fun hy₁ ↦ ?_, ?_⟩
    · rcases y₁ with u₁ | (γ₁ | du₁)
      · have h' := (T₁.subTree_adj_old_iff _ _ _ (.inl z₁V) (.inl u₁)).mp hy₁
        rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inl] at h'
        have hanc := ((T.tree.splitLeft_adj_z_left_iff hadj (.inl u₁.1)).mp h').resolve_right
          (by rintro ⟨_, h⟩; cases h)
        rw [T.tree.splitAnchor_def, T.tree.splitLiftCell_inl] at hanc
        exact Or.inl (congrArg Sum.inl (Subtype.ext (Sum.inl.inj hanc)))
      · exact Or.inr (Or.inl (congrArg (Sum.inr ∘ Sum.inl)
          (Subtype.ext (Finset.mem_singleton.mp γ₁.2))))
      · have hEq : z₁V = du₁.1 := Sum.inl.inj ((T₁.subTree_adj_added_right_iff _ _ _ _ _).mp hy₁)
        exact Or.inr (Or.inr ⟨hEq ▸ du₁.2, congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hEq.symm)⟩)
    · rintro (rfl | rfl | ⟨h, rfl⟩)
      · refine (T₁.subTree_adj_old_iff _ _ _ (.inl z₁V) (.inl (liftV vV))).mpr ?_
        rw [T₁.subTreePrimeIncl_inl, T₁.subTreePrimeIncl_inl]
        have hza := T.tree.splitLeft_adj_z_anchor hadj
        rwa [T.tree.splitAnchor_def, T.tree.splitLiftCell_inl] at hza
      · exact hS₁_z₁_β
      · exact (T₁.subTree_adj_added_right_iff _ _ _ _ _).mpr rfl
  have hmult_emb : ∀ x ∈ S.zeroCells, S.mult x = (d : ℤ) * S₁.mult (emb x) := fun x hx ↦ by
    have hx_ne : x ≠ .inr (.inl αS) := fun h ↦ hS_not_zero αS (h ▸ hx)
    rw [mult_subTree_singleton_eq_xVal T hα hx,
      mult_subTree_singleton_eq_xVal T₁ hβ₁ (hS_zero_to_S₁ hx),
      S.xVal_eq_f_mul_prod_support, S₁.xVal_eq_f_mul_prod_support, T.subTree_f_inl,
      T₁.subTree_f_inl, show T₁.tree.f β = 1 from T.tree.splitLeft_f_unitArrow hadj j, one_mul]
    let p := S.uniquePath x (.inr (.inl αS))
    let p₁ := S₁.uniquePath (emb x) (.inr (.inl βS))
    have hp₁_eq : p₁ = (p.map emb).append (.cons hS₁_z₁_β .nil) :=
      S₁.uniquePath_eq_of_isPath <| isPath_append_cons_nil
        ((S.uniquePath_isPath _ _).map hemb_inj) hS₁_z₁_β fun hmem ↦ by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
          obtain ⟨u, _, hu⟩ := hmem; exact hemb_ne_β u hu
    let U := (Set.toFinite { u | u ∈ p.support }).toFinset
    let U₁ := (Set.toFinite { u | u ∈ p₁.support }).toFinset
    have hβ_in : (.inr (.inl βS)) ∈ U₁ := (Set.Finite.mem_toFinset _).mpr p₁.end_mem_support
    have hα_in : (.inr (.inl αS)) ∈ U := (Set.Finite.mem_toFinset _).mpr p.end_mem_support
    have hz₁_in : (.inl z₁V) ∈ U₁.erase (.inr (.inl βS)) := by
      rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hp₁_eq,
        SimpleGraph.Walk.support_append, List.mem_append]
      exact ⟨by simp,
        Or.inl (SimpleGraph.Walk.support_map emb p ▸ List.mem_map_of_mem p.end_mem_support)⟩
    have hz₁_bigQ : S₁.pathBigQ p₁ (.inl z₁V) = a₁ := by
      have hv_on_p : s(.inl (liftV vV), .inl z₁V) ∈ p₁.edges := by
        rw [hp₁_eq, SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_map,
          List.mem_map]
        exact Or.inl ⟨s(.inl vV, .inr (.inl αS)), S.mem_edges_uniquePath_of_adj_inr hx_ne <|
          (T.subTree_adj_old_iff _ _ _ (.inl vV) (.inr αS)).mpr
            (by rwa [T.subTreePrimeIncl_inl, T.subTreePrimeIncl_inr]), rfl⟩
      have hβ_on_p : s(.inl z₁V, .inr (.inl βS)) ∈ p₁.edges := by
        rw [hp₁_eq, SimpleGraph.Walk.edges_append, List.mem_append]
        exact Or.inr (List.mem_singleton.mpr rfl)
      rw [S₁.pathBigQ_eq_prod_neighbors]
      by_cases ha₁ : a₁ = 1
      · rw [ha₁]; refine Finset.prod_eq_one fun z hz ↦ ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
        rcases (hS₁_z₁_adj_iff z.1).mp z.2 with h1 | h2 | ⟨h3, _⟩
        · exact (hz (by rw [h1, Sym2.eq_swap]; exact hv_on_p)).elim
        · exact (hz (by rw [h2]; exact hβ_on_p)).elim
        · exact (h3 (hcoeff_z₁.trans ha₁)).elim
      · have hne_z₁ : T₁.subTreeCoeff {β} z₁V ≠ 1 := by rwa [hcoeff_z₁]
        let w_z : { z // S₁.graph.Adj (.inl z₁V) z } :=
          ⟨.inr (.inr ⟨z₁V, hne_z₁⟩), (hS₁_z₁_adj_iff _).mpr (Or.inr (Or.inr ⟨hne_z₁, rfl⟩))⟩
        rw [Finset.prod_eq_single w_z]
        · exact (T₁.subTree_adjDec_added _ _ _ ⟨z₁V, hne_z₁⟩ w_z.2).trans hcoeff_z₁
        · intro z hz hne; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
          rcases (hS₁_z₁_adj_iff z.1).mp z.2 with h1 | h2 | ⟨_, h4⟩
          · exact (hz (by rw [h1, Sym2.eq_swap]; exact hv_on_p)).elim
          · exact (hz (by rw [h2]; exact hβ_on_p)).elim
          · exact (hne (Subtype.ext h4)).elim
        · intro hnot; exfalso; apply hnot
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hp₁_eq, SimpleGraph.Walk.edges_append,
            List.mem_append, SimpleGraph.Walk.edges_map, List.mem_map, not_or]
          refine ⟨fun ⟨e, _, heq⟩ ↦ ?_, by simp [w_z]⟩
          induction e with | h c₁ c₂ =>
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · change embFun c₂ = .inr (.inr ⟨z₁V, hne_z₁⟩) at h2
            rcases c₂ with w | (γ | dw)
            · cases h2
            · cases h2
            · exact hliftV_ne_z₁ dw.1 (Subtype.mk.inj (Sum.inr.inj (Sum.inr.inj h2)))
          · change embFun c₁ = .inr (.inr ⟨z₁V, hne_z₁⟩) at h1
            rcases c₁ with w | (γ | dw)
            · cases h1
            · cases h1
            · exact hliftV_ne_z₁ dw.1 (Subtype.mk.inj (Sum.inr.inj (Sum.inr.inj h1)))
    have hprod_rest : ∏ u ∈ (U₁.erase (.inr (.inl βS))).erase (.inl z₁V), S₁.pathBigQ p₁ u =
        ∏ u ∈ U.erase (.inr (.inl αS)), S.pathBigQ p u := by
      symm
      refine Finset.prod_bij (fun u _ ↦ emb u)
        (fun u hu ↦ by
          obtain ⟨hu_ne, hu_mem⟩ := Finset.mem_erase.mp hu
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu_mem
          rw [Finset.mem_erase, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            hp₁_eq, SimpleGraph.Walk.support_append, List.mem_append]
          exact ⟨fun h ↦ hu_ne (hemb_inj h), hemb_ne_β u,
            Or.inl (SimpleGraph.Walk.support_map emb p ▸ List.mem_map_of_mem hu_mem)⟩)
        (fun _ _ _ _ h ↦ hemb_inj h)
        (fun u₁ hu₁ ↦ by
          obtain ⟨hu₁_z, hu₁'⟩ := Finset.mem_erase.mp hu₁
          obtain ⟨hu₁_β, hu₁_m⟩ := Finset.mem_erase.mp hu₁'
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hp₁_eq,
            SimpleGraph.Walk.support_append, List.mem_append] at hu₁_m
          obtain ⟨u, hu_m, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map emb p ▸
            hu₁_m.resolve_right (by simp [hu₁_β]))
          exact ⟨u, Finset.mem_erase.mpr ⟨fun h ↦ hu₁_z (h ▸ rfl),
            (Set.Finite.mem_toFinset _).mpr hu_m⟩, rfl⟩)
        (fun u hu ↦ by
          have hu_zero : u ∈ S.zeroCells := by
            rcases u with w | (γ | dw)
            · exact S.mem_zeroCells.mpr (S.isZeroCell_inl w)
            · exact ((Finset.mem_erase.mp hu).1 (congrArg (Sum.inr ∘ Sum.inl)
                (Subtype.ext (Finset.mem_singleton.mp γ.2)))).elim
            · exact S.mem_zeroCells.mpr
                (S.isZeroCell_inr.mpr (S.mem_zeroArrows.mpr (T.subTree_f_inr _ _ _ _)))
          refine (DecoratedTree.pathBigQ_eq_of_hom emb hemb_inj p p₁ u
            (fun hy₁ ↦ hS₁_adj_emb_zero hu_zero hy₁) fun y ↦ ?_).symm
          rw [hp₁_eq, SimpleGraph.Walk.edges_append, List.mem_append,
            mem_edges_map_iff_of_injective emb hemb_inj]
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
          refine or_iff_left fun hEq ↦ ?_
          rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hemb_ne_β y h2
          · exact hemb_ne_β u h1)
    change T.tree.f α * (∏ u ∈ U, S.pathBigQ p u) = (d : ℤ) * (∏ u ∈ U₁, S₁.pathBigQ p₁ u)
    rw [← Finset.mul_prod_erase U _ hα_in, S.pathBigQ_end_eq_adjBigQ (S.uniquePath_isPath _ _)
        (SimpleGraph.Walk.not_nil_of_ne hx_ne), S.adjBigQ_inr, one_mul,
      ← Finset.mul_prod_erase U₁ _ hβ_in, S₁.pathBigQ_end_eq_adjBigQ (S₁.uniquePath_isPath _ _)
        (SimpleGraph.Walk.not_nil_of_ne (hemb_ne_β x)), S₁.adjBigQ_inr, one_mul,
      ← Finset.mul_prod_erase (U₁.erase (.inr (.inl βS))) _ hz₁_in, hz₁_bigQ, hprod_rest,
      ← T.tree.pVal_nonZeroArrow_left hα hadj, ← T.tree.splitParamA1_mul_splitDegree hadj]
    ring
  have hz₁_extra :
      -(∑ y ∈ S₁.zeroCells.filter (fun y ↦ ¬∃ x ∈ S.zeroCells, emb x = y),
          S₁.mult y * ((S₁.valency y : ℤ) - 2)) = a₁ * a₂ - a₂ := by
    have hrem_mem : ∀ y, y ∈ S₁.zeroCells.filter (fun y ↦ ¬∃ x ∈ S.zeroCells, emb x = y) ↔
        y = .inl z₁V ∨ ∃ h : T₁.subTreeCoeff {β} z₁V ≠ 1, y = .inr (.inr ⟨z₁V, h⟩) := fun y ↦ by
      rw [Finset.mem_filter]; refine ⟨fun ⟨hy_zero, hy_not⟩ ↦ ?_, ?_⟩
      · rcases y with u₁ | (γ₁ | du₁)
        · rcases (hsupp_iff u₁.1).mp
              ((mem_subTreeVert_singleton_iff T₁ β u₁.1).mp u₁.2) with h1 | ⟨w, h2, h3⟩
          · exact Or.inl (congrArg Sum.inl (Subtype.ext h1))
          · exact (hy_not ⟨.inl ⟨w, (mem_subTreeVert_singleton_iff T α w).mpr h3⟩,
              S.mem_zeroCells.mpr (S.isZeroCell_inl _),
              congrArg Sum.inl (Subtype.ext h2.symm)⟩).elim
        · rw [S₁.mem_zeroCells, S₁.isZeroCell_inr, S₁.mem_zeroArrows, T₁.subTree_f_inl,
            Finset.mem_singleton.mp γ₁.2] at hy_zero
          exact (T₁.tree.mem_nonZeroArrows.mp hβ₁ hy_zero).elim
        · rcases (hsupp_iff du₁.1.1).mp
              ((mem_subTreeVert_singleton_iff T₁ β du₁.1.1).mp du₁.1.2) with h1 | ⟨w, h2, h3⟩
          · have hEq : du₁.1 = z₁V := Subtype.ext h1
            exact Or.inr ⟨hEq ▸ du₁.2, congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hEq)⟩
          · let wV : T.SubTreeVert {α} := ⟨w, (mem_subTreeVert_singleton_iff T α w).mpr h3⟩
            have hEq : liftV wV = du₁.1 := Subtype.ext h2.symm
            exact (hy_not ⟨.inr (.inr ⟨wV, by rw [← hcoeff_lift, hEq]; exact du₁.2⟩),
              S.mem_zeroCells.mpr
                (S.isZeroCell_inr.mpr (S.mem_zeroArrows.mpr (T.subTree_f_inr _ _ _ _))),
              congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hEq)⟩).elim
      · rintro (rfl | ⟨h, rfl⟩)
        · refine ⟨S₁.mem_zeroCells.mpr (S₁.isZeroCell_inl z₁V), fun ⟨x, hx, hEq⟩ ↦ ?_⟩
          rcases x with w | (γ | dw)
          · exact hliftV_ne_z₁ w (Sum.inl.inj hEq)
          · exact hS_not_zero γ hx
          · cases hEq
        · refine ⟨S₁.mem_zeroCells.mpr (S₁.isZeroCell_inr.mpr
            (S₁.mem_zeroArrows.mpr (T₁.subTree_f_inr _ _ _ _))), fun ⟨x, _, hEq⟩ ↦ ?_⟩
          change embFun x = .inr (.inr ⟨z₁V, h⟩) at hEq
          rcases x with w | (γ | dw)
          · cases hEq
          · cases hEq
          · exact hliftV_ne_z₁ dw.1 (Subtype.mk.inj (Sum.inr.inj (Sum.inr.inj hEq)))
    by_cases ha₁ : a₁ = 1
    · have hfilt : S₁.zeroCells.filter (fun y ↦ ¬∃ x ∈ S.zeroCells, emb x = y) = {.inl z₁V} := by
        ext y; rw [hrem_mem, Finset.mem_singleton]
        exact ⟨fun h ↦ h.resolve_right (fun ⟨hc, _⟩ ↦ hc (hcoeff_z₁.trans ha₁)), Or.inl⟩
      have hval_z₁ : S₁.valency (.inl z₁V) = 2 := by
        rw [S₁.valency_eq_ncard_neighborSet,
          show S₁.graph.neighborSet (.inl z₁V) = {.inl (liftV vV), .inr (.inl βS)} by
            ext y₁; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
              Set.mem_singleton_iff, hS₁_z₁_adj_iff]
            exact ⟨fun h ↦ h.imp_right (fun h' ↦ h'.resolve_right
              (fun ⟨hc, _⟩ ↦ hc (hcoeff_z₁.trans ha₁))), fun h ↦ h.imp_right Or.inl⟩,
          Set.ncard_pair (by simp)]
      rw [hfilt, Finset.sum_singleton, hval_z₁, ha₁]; ring
    · have hne_z₁ : T₁.subTreeCoeff {β} z₁V ≠ 1 := by rwa [hcoeff_z₁]
      let wz₁ : { u : T₁.SubTreeVert {β} // T₁.subTreeCoeff {β} u ≠ 1 } := ⟨z₁V, hne_z₁⟩
      have hfilt : S₁.zeroCells.filter (fun y ↦ ¬∃ x ∈ S.zeroCells, emb x = y) =
          {.inl z₁V, .inr (.inr wz₁)} := by
        ext y; rw [hrem_mem, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.imp_right (fun ⟨_, heq⟩ ↦ heq),
          fun h ↦ h.imp_right (fun heq ↦ ⟨hne_z₁, heq⟩)⟩
      have hval_z₁ : S₁.valency (.inl z₁V) = 3 := by
        rw [S₁.valency_eq_ncard_neighborSet,
          show S₁.graph.neighborSet (.inl z₁V) =
              {.inl (liftV vV), .inr (.inl βS), .inr (.inr wz₁)} by
            ext y₁; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
              Set.mem_singleton_iff, hS₁_z₁_adj_iff]
            exact ⟨fun h ↦ h.imp_right (fun h' ↦ h'.imp_right (fun ⟨_, heq⟩ ↦ heq)),
              fun h ↦ h.imp_right (fun h' ↦ h'.imp_right (fun heq ↦ ⟨hne_z₁, heq⟩))⟩,
          Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
      have hmult_z₁ : S₁.mult (.inl z₁V) = -a₁ * a₂ := by
        have hfβ : S₁.f (.inl βS) = 1 :=
          (T₁.subTree_f_inl _ _ _ βS).trans (T.tree.splitLeft_f_unitArrow hadj j)
        rw [mult_subTree_singleton_eq_xVal T₁ hβ₁ (S₁.mem_zeroCells.mpr (S₁.isZeroCell_inl z₁V)),
          S₁.xVal_eq_adjBigQ_mul_xHatVal, S₁.xHatVal_eq_f_mul_pathQStar, S₁.uniquePath_adj hS₁_z₁_β,
          S₁.pathQStar_adj, show S₁.f (.inl βS) * 1 = 1 by rw [hfβ, one_mul], mul_one,
          (S₁.pathBigQ_start_eq_adjBigQ (p := SimpleGraph.Walk.cons hS₁_z₁_β .nil)
            (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp)) (by simp)).symm,
          S₁.pathBigQ_eq_prod_neighbors]
        let Nz := (Set.toFinite { z : { z // S₁.graph.Adj (.inl z₁V) z } |
          s(.inl z₁V, z.1) ∉ (SimpleGraph.Walk.cons hS₁_z₁_β .nil).edges }).toFinset
        let zv : { z // S₁.graph.Adj (.inl z₁V) z } :=
          ⟨.inl (liftV vV), (hS₁_z₁_adj_iff _).mpr (Or.inl rfl)⟩
        let zw : { z // S₁.graph.Adj (.inl z₁V) z } :=
          ⟨.inr (.inr wz₁), (hS₁_z₁_adj_iff _).mpr (Or.inr (Or.inr ⟨hne_z₁, rfl⟩))⟩
        have hNz : Nz = {zv, zw} := by
          ext z; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
            Finset.mem_singleton]
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
          refine ⟨fun hnot ↦ ?_, by rintro (rfl | rfl) <;> simp [zv, zw]⟩
          rcases (hS₁_z₁_adj_iff z.1).mp z.2 with h1 | h2 | ⟨_, h3⟩
          · exact Or.inl (Subtype.ext h1)
          · exact (hnot (by rw [h2])).elim
          · exact Or.inr (Subtype.ext h3)
        have hzv_dec : S₁.adjDec zv.2 = -a₂ :=
          (T₁.subTree_adjDec_old _ _ _ (x := .inl z₁V) (y := .inl (liftV vV)) zv.2).trans <|
            ((T.tree.splitLeft hadj).adjDec_congr (T₁.subTreePrimeIncl_inl _ _)
              (by rw [T₁.subTreePrimeIncl_inl, T.tree.splitAnchor_def, T.tree.splitLiftCell_inl])
              _ (T.tree.splitLeft_adj_z_anchor hadj)).trans <|
              (T.tree.splitLeft_adjDec_z_anchor hadj).trans hx1
        have hzw_dec : S₁.adjDec zw.2 = a₁ :=
          (T₁.subTree_adjDec_added _ _ _ wz₁ zw.2).trans hcoeff_z₁
        change (∏ z ∈ Nz, S₁.adjDec z.2) = -a₁ * a₂
        rw [hNz, Finset.prod_pair (by intro h; cases congrArg Subtype.val h), hzv_dec, hzw_dec]
        ring
      have hmult_w : S₁.mult (.inr (.inr wz₁)) = -a₂ := by
        have hmul := S₁.mult_inl_eq_adjDec_mul_mult_inr
          ((hS₁_z₁_adj_iff _).mpr (Or.inr (Or.inr ⟨hne_z₁, rfl⟩)))
          (S₁.mem_zeroArrows.mpr (T₁.subTree_f_inr _ _ _ _))
        rw [hmult_z₁, (T₁.subTree_adjDec_added _ _ _ wz₁ _).trans hcoeff_z₁] at hmul
        exact mul_left_cancel₀ (T.tree.splitParamA1_nonZeroArrow_ne_zero hα hadj) (by linarith)
      rw [hfilt, Finset.sum_pair (by simp), hval_z₁, S₁.valency_inr, hmult_z₁, hmult_w]; ring
  have hS₁_M : S₁.M = -(∑ x ∈ S.zeroCells, S₁.mult (emb x) * ((S₁.valency (emb x) : ℤ) - 2)) +
      (a₁ * a₂ - a₂) := by
    rw [S₁.M_def, ← Finset.sum_filter_add_sum_filter_not S₁.zeroCells
      (fun y ↦ ∃ x ∈ S.zeroCells, emb x = y), neg_add, hz₁_extra]
    congr 1; congr 1; symm
    refine Finset.sum_bij (fun x _ ↦ emb x) (fun x hx ↦ Finset.mem_filter.mpr ⟨hS_zero_to_S₁ hx,
      ⟨x, hx, rfl⟩⟩) (fun _ _ _ _ h ↦ hemb_inj h)
      (fun y hy ↦ let ⟨_, x, hx, hxy⟩ := Finset.mem_filter.mp hy; ⟨x, hx, hxy⟩) (fun _ _ ↦ rfl)
  rw [hS₁_M, mul_add, mul_neg, Finset.mul_sum, S.M_def]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun x hx ↦ by rw [hval_emb x hx, hmult_emb x hx]; ring

/-- Equation (76d2) of Theorem 4.16: sum of single-arrow subtree multiplicities under arrow
splitting. -/
private theorem sum_M_arrowSubTree_splitArrowLeft (T : PseudoRootedTree V A) {v : V} {α : A}
    (hα : α ∈ T.tree.nonZeroArrows) (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    ∑ β ∈ (T.splitArrowLeft hadj).tree.nonZeroArrows.attach,
        ((T.splitArrowLeft hadj).arrowSubTree β.2).tree.M =
      (∑ β ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree β.2).tree.M) +
        (T.tree.splitDegree hadj : ℤ) *
          (T.tree.splitParamA1 hadj * T.tree.splitParamA2 hadj - T.tree.splitParamA2 hadj) := by
  classical
  let T₁ := T.splitArrowLeft hadj; let d := T.tree.splitDegree hadj
  let a₁ := T.tree.splitParamA1 hadj; let a₂ := T.tree.splitParamA2 hadj
  have hd_pos : 0 < d := T.tree.splitDegree_nonZeroArrow_pos hα hadj
  let g₁ : T.tree.CutArrow (.inl v) (.inr α) ⊕ (Unit ⊕ Fin d) → ℤ :=
    fun β ↦ if h : β ∈ T₁.tree.nonZeroArrows then (T₁.arrowSubTree h).tree.M else 0
  let g : A → ℤ := fun β ↦ if h : β ∈ T.tree.nonZeroArrows then (T.arrowSubTree h).tree.M else 0
  rw [show ∑ β ∈ T₁.tree.nonZeroArrows.attach, (T₁.arrowSubTree β.2).tree.M =
      ∑ β ∈ T₁.tree.nonZeroArrows, g₁ β from
        (Finset.sum_congr rfl fun β _ ↦ by
          dsimp only [g₁]; rw [dite_eq_left_of_eq_true (eq_true β.2)]).trans
          (Finset.sum_attach _ g₁),
    show ∑ β ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree β.2).tree.M =
      ∑ β ∈ T.tree.nonZeroArrows, g β from
        (Finset.sum_congr rfl fun β _ ↦ by
          dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true β.2)]).trans
          (Finset.sum_attach _ g),
    show T₁.tree.nonZeroArrows =
      ((T.tree.nonZeroArrows.erase α).attach.map (T.tree.splitOldEmb hadj)).disjUnion
        ((Finset.univ : Finset (Fin d)).map (T.tree.splitNewEmb hadj))
        (T.tree.split_nonZeroArrows_disjoint hadj) by
      rw [T.splitArrowLeft_tree]; exact T.tree.split_nonZeroArrows_eq_disjUnion hadj,
    Finset.sum_disjUnion]
  have hA : ∑ β ∈ (T.tree.nonZeroArrows.erase α).attach.map (T.tree.splitOldEmb hadj), g₁ β =
      ∑ β ∈ T.tree.nonZeroArrows.erase α, g β := by
    rw [Finset.sum_map, ← Finset.sum_attach (T.tree.nonZeroArrows.erase α)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hβ : β.1 ∈ T.tree.nonZeroArrows := (Finset.mem_erase.mp β.2).2
    have hβ' : (T.tree.splitOldArrow hadj β).1 ∈ T.tree.nonZeroArrows := by
      rw [T.tree.splitOldArrow_val]; exact hβ
    have hβ₁ : (.inl (T.tree.splitOldArrow hadj β) :
        T.tree.CutArrow (.inl v) (.inr α) ⊕ (Unit ⊕ Fin d)) ∈ T₁.tree.nonZeroArrows := by
      rw [T.splitArrowLeft_tree, DecoratedTree.mem_nonZeroArrows, T.tree.splitLeft_f_inl]
      exact T.tree.mem_nonZeroArrows.mp hβ'
    dsimp only [g₁, g]
    rw [T.tree.splitOldEmb_apply, dite_eq_left_of_eq_true (eq_true hβ₁),
      dite_eq_left_of_eq_true (eq_true hβ)]
    refine (M_arrowSubTree_splitArrowLeft_inl T hadj (T.tree.splitOldArrow hadj β) hβ').trans ?_
    have hcongr : ∀ (x y : A) (hx : x ∈ T.tree.nonZeroArrows) (hy : y ∈ T.tree.nonZeroArrows),
        x = y → (T.arrowSubTree hx).tree.M = (T.arrowSubTree hy).tree.M := by
      rintro _ _ _ _ rfl; rfl
    exact hcongr _ _ hβ' hβ (T.tree.splitOldArrow_val hadj β)
  have hB : ∑ β ∈ (Finset.univ : Finset (Fin d)).map (T.tree.splitNewEmb hadj), g₁ β =
      g α + (d : ℤ) * (a₁ * a₂ - a₂) := by
    rw [Finset.sum_map]
    have hmul : ∀ j : Fin d,
        (d : ℤ) * g₁ (T.tree.splitNewEmb hadj j) = g α + (d : ℤ) * (a₁ * a₂ - a₂) := fun j ↦ by
      have hj : (.inr (.inr j) :
          T.tree.CutArrow (.inl v) (.inr α) ⊕ (Unit ⊕ Fin d)) ∈ T₁.tree.nonZeroArrows := by
        rw [T.splitArrowLeft_tree, DecoratedTree.mem_nonZeroArrows, T.tree.splitLeft_f_unitArrow]
        exact one_ne_zero
      dsimp only [g₁, g]
      rw [T.tree.splitNewEmb_apply, dite_eq_left_of_eq_true (eq_true hj),
        dite_eq_left_of_eq_true (eq_true hα)]
      exact splitDegree_mul_M_arrowSubTree_splitArrowLeft_unitArrow T hα hadj j
    let j₀ : Fin d := ⟨0, hd_pos⟩
    rw [Finset.sum_congr rfl fun j _ ↦ mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd_pos.ne')
          ((hmul j).trans (hmul j₀).symm), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact hmul j₀
  rw [hA, hB, ← add_assoc, Finset.sum_erase_add _ _ hα]

private theorem M_eq_sum_arrowSubTree_add_corrM_sub_interNum_aux (n : ℕ) :
    ∀ (V A : Type u) [Fintype V] [Fintype A] (T : PseudoRootedTree V A),
      (T.tree.nonZeroArrows.filter (fun α ↦ T.tree.f α ≠ 1)).card = n →
      T.tree.M =
        ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M +
          ∑ α ∈ T.tree.nonZeroArrows, T.tree.corrM {α} -
          T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows := by
  refine Nat.strongRecOn n fun m ih V A _ _ T hm ↦ ?_
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hf : ∀ α ∈ T.tree.nonZeroArrows, T.tree.f α = 1 := fun α hα ↦ by
      by_contra hne
      have hpos : 0 < (T.tree.nonZeroArrows.filter (fun β ↦ T.tree.f β ≠ 1)).card :=
        Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hne⟩⟩
      omega
    have hcorr : ∑ α ∈ T.tree.nonZeroArrows, T.tree.corrM {α} = 0 :=
      Finset.sum_eq_zero fun α hα ↦ T.tree.corrM_eq_zero_of_f_eq_one
        fun β hβ ↦ hf β (Finset.mem_singleton.mp hβ ▸ hα)
    rw [hcorr, add_zero]; exact T.M_eq_sum_arrowSubTree_sub_interNum hf
  · obtain ⟨α, hα_filt⟩ := Finset.card_pos.mp (hm ▸ hm_pos)
    obtain ⟨hα, hfα⟩ := Finset.mem_filter.mp hα_filt
    obtain ⟨v, hadj⟩ := exists_adj_inl_of_arrow T α
    let T₁ := T.splitArrowLeft hadj
    have hih := ih _ (hm ▸ T.card_nonUnitNonZeroArrows_splitArrowLeft_lt hα hfα hadj) _ _ T₁ rfl
    have hM : T₁.tree.M = T.tree.M := T.M_splitArrowLeft hα hadj
    have hI : T₁.tree.interNum T₁.tree.nonZeroArrows T₁.tree.nonZeroArrows =
        T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows -
          T.tree.splitParamA1 hadj * T.tree.splitParamA2 hadj * (T.tree.splitDegree hadj : ℤ) *
            ((T.tree.splitDegree hadj : ℤ) - 1) := by
      rw [T.splitArrowLeft_tree]; exact T.tree.interNum_splitLeft_nonZeroArrows hα hadj
    have hC : ∑ β ∈ T₁.tree.nonZeroArrows, T₁.tree.corrM {β} =
        (∑ β ∈ T.tree.nonZeroArrows, T.tree.corrM {β}) - T.tree.corrM {α} := by
      rw [T.splitArrowLeft_tree]; exact T.tree.sum_corrM_splitLeft_nonZeroArrows hα hadj
    have hS := sum_M_arrowSubTree_splitArrowLeft T hα hadj
    have hcorr_α : T.tree.corrM {α} =
        (T.tree.splitParamA1 hadj * (T.tree.splitDegree hadj : ℤ) - 1) *
          (T.tree.splitParamA2 hadj * (T.tree.splitDegree hadj : ℤ)) := by
      rw [T.tree.corrM_singleton_of_adj hα hadj, ← T.tree.pVal_nonZeroArrow_left hα hadj,
        ← T.tree.splitParamA1_mul_splitDegree hadj, ← T.tree.splitParamA2_mul_splitDegree hadj]
    rw [hM, hI, hC, hS, hcorr_α] at hih; linarith

/-- General additive formula for global multiplicity over single arrows:
$M(\mathcal{T}) = \sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0} M(\mathcal{T}_\alpha) +
\sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0} \mathfrak{M}(\mathcal{T}, \{\alpha\}) -
I(\mathcal{A} \setminus \mathcal{A}_0, \mathcal{A} \setminus \mathcal{A}_0)$. -/
theorem M_eq_sum_arrowSubTree_add_corrM_sub_interNum (T : PseudoRootedTree V A) :
    T.tree.M =
      ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M +
        ∑ α ∈ T.tree.nonZeroArrows, T.tree.corrM {α} -
        T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows :=
  M_eq_sum_arrowSubTree_add_corrM_sub_interNum_aux _ V A T rfl

private theorem M_subTree_eq_sum_arrowSubTree_general (T : PseudoRootedTree V A)
    (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    (T.subTree X hX_sub hX_ne).tree.M =
      (∑ α ∈ X.attach, (T.arrowSubTree (hX_sub α.2)).tree.M) +
        ((∑ α ∈ X, T.tree.corrM {α}) - T.tree.corrM X) - T.tree.interNum X X := by
  classical
  let S := T.subTree X hX_sub hX_ne
  rw [S.M_eq_sum_arrowSubTree_add_corrM_sub_interNum,
    T.interNum_subTree_nonZeroArrows X hX_sub hX_ne]
  have h1 : ∑ a ∈ S.tree.nonZeroArrows.attach, (S.arrowSubTree a.2).tree.M =
      ∑ α ∈ X.attach, (T.arrowSubTree (hX_sub α.2)).tree.M := by
    symm
    refine Finset.sum_bij
      (fun α _ ↦ ⟨.inl α, T.inl_mem_nonZeroArrows_subTree X hX_sub hX_ne α⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ heq ↦ Sum.inl.inj (congrArg Subtype.val heq))
      (fun a _ ↦ let ⟨α, hα⟩ := (T.mem_nonZeroArrows_subTree_iff X hX_sub hX_ne a.1).mp a.2
        ⟨α, Finset.mem_attach _ _, Subtype.ext hα.symm⟩)
      (fun α _ ↦ (T.M_subTree_arrowSubTree X hX_sub α.2).symm)
  have h2 : ∑ a ∈ S.tree.nonZeroArrows, S.tree.corrM {a} =
      (∑ α ∈ X, T.tree.corrM {α}) - T.tree.corrM X := by
    rw [T.nonZeroArrows_subTree_eq X hX_sub hX_ne, Finset.sum_map,
      T.tree.corrM_def, ← Finset.sum_sub_distrib, ← Finset.sum_attach X]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hα_nz : α.1 ∈ T.tree.nonZeroArrows := hX_sub α.2
    have hne : T.tree.f α.1 ≠ 0 := T.tree.mem_nonZeroArrows.mp hα_nz
    have hS_corr : S.tree.corrM {.inl α} =
        (T.tree.f α.1 - 1) * (T.tree.interNum {α.1} X / T.tree.f α.1) := by
      have hp := S.tree.arrowInterNum_eq_f_mul_pVal_arrowEdge (.inl α)
      rw [T.subTree_f_inl, T.arrowInterNum_subTree X hX_sub hX_ne α] at hp
      rw [S.tree.corrM_singleton (T.inl_mem_nonZeroArrows_subTree X hX_sub hX_ne α),
        T.subTree_f_inl, ← Int.mul_ediv_cancel_left
          (S.tree.pVal (.inr (.inl α)) (S.tree.arrowEdge (.inl α))) hne, ← hp]
    have hT_corr : T.tree.corrM {α.1} =
        (T.tree.f α.1 - 1) * (T.tree.arrowInterNum α.1 / T.tree.f α.1) := by
      rw [T.tree.corrM_singleton hα_nz, ← Int.mul_ediv_cancel_left
        (T.tree.pVal (.inr α.1) (T.tree.arrowEdge α.1)) hne,
        ← T.tree.arrowInterNum_eq_f_mul_pVal_arrowEdge]
    have hI_split : T.tree.arrowInterNum α.1 =
        T.tree.interNum {α.1} X + T.tree.interNum {α.1} (T.tree.nonZeroArrows \ X) := by
      rw [T.tree.arrowInterNum_eq_interNum_singleton,
        ← T.tree.interNum_union_right {α.1} Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hX_sub]
    dsimp only [Function.Embedding.coeFn_mk]
    rw [hS_corr, hT_corr, hI_split,
      Int.add_ediv_of_dvd_left (T.tree.f_dvd_interNum_singleton α.1 X)]
    ring
  rw [h1, h2]

private theorem sum_arrowSubTree_eq_sum_ite [DecidableEq A] (T : PseudoRootedTree V A)
    {X : Finset A} (hX : X ⊆ T.tree.nonZeroArrows) :
    ∑ α ∈ X.attach, (T.arrowSubTree (hX α.2)).tree.M =
      ∑ α ∈ X, if h : α ∈ T.tree.nonZeroArrows then (T.arrowSubTree h).tree.M else 0 := by
  rw [← Finset.sum_attach X]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [dite_eq_left_of_eq_true (eq_true (hX α.2))]

/-- General additive formula for global multiplicity over a partition $\mathcal{P}$ of
$\mathcal{A} \setminus \mathcal{A}_0$ into nonempty blocks:
$M(\mathcal{T}) = \sum_{X \in \mathcal{P}} M(\mathcal{T}_X) +
\sum_{X \in \mathcal{P}} \mathfrak{M}(\mathcal{T}, X) -
\sum_{(X, Y) \in \mathcal{P}^{\mathrm{off}}} I(X, Y)$. -/
theorem M_eq_sum_subTree_add_corrM_sub_interNum_partition [DecidableEq A]
    (T : PseudoRootedTree V A) (P : Finset (Finset A))
    (hP_ne : ∀ X ∈ P, X.Nonempty)
    (hP_disj : (P : Set (Finset A)).PairwiseDisjoint id)
    (hP_cov : P.biUnion id = T.tree.nonZeroArrows) :
    T.tree.M =
      ∑ X ∈ P.attach,
          (T.subTree X.1 (fun _ h ↦ hP_cov ▸ Finset.mem_biUnion.mpr ⟨X.1, X.2, h⟩)
            (hP_ne X.1 X.2)).tree.M +
        ∑ X ∈ P, T.tree.corrM X - ∑ p ∈ P.offDiag, T.tree.interNum p.1 p.2 := by
  have hsub : ∀ X ∈ P, X ⊆ T.tree.nonZeroArrows := fun X hX _ h ↦
    hP_cov ▸ Finset.mem_biUnion.mpr ⟨X, hX, h⟩
  let fM : A → ℤ := fun α ↦ if h : α ∈ T.tree.nonZeroArrows then (T.arrowSubTree h).tree.M else 0
  have hsum_blocks :
      ∑ X ∈ P.attach, (T.subTree X.1 (hsub X.1 X.2) (hP_ne X.1 X.2)).tree.M =
        (∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M) +
          ((∑ α ∈ T.tree.nonZeroArrows, T.tree.corrM {α}) - ∑ X ∈ P, T.tree.corrM X) -
          ∑ X ∈ P, T.tree.interNum X X := by
    rw [Finset.sum_congr rfl
        (fun X _ ↦ T.M_subTree_eq_sum_arrowSubTree_general X.1 (hsub X.1 X.2) (hP_ne X.1 X.2)),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_attach P (fun X ↦ T.tree.interNum X X),
      Finset.sum_attach P (fun X ↦ T.tree.corrM X),
      Finset.sum_attach P (fun X ↦ ∑ α ∈ X, T.tree.corrM {α}),
      Finset.sum_congr rfl (fun X _ ↦ sum_arrowSubTree_eq_sum_ite T (hsub X.1 X.2)),
      Finset.sum_attach P (fun X ↦ ∑ α ∈ X, fM α),
      sum_arrowSubTree_eq_sum_ite T (Finset.Subset.refl _),
      show ∑ X ∈ P, ∑ α ∈ X, T.tree.corrM {α} = ∑ α ∈ T.tree.nonZeroArrows, T.tree.corrM {α} by
        rw [← hP_cov, Finset.sum_biUnion hP_disj]; rfl,
      show ∑ X ∈ P, ∑ α ∈ X, fM α = ∑ α ∈ T.tree.nonZeroArrows, fM α by
        rw [← hP_cov, Finset.sum_biUnion hP_disj]; rfl]
  have hpart := T.tree.interNum_partition P hP_disj hP_cov
  have hmain := T.M_eq_sum_arrowSubTree_add_corrM_sub_interNum
  omega

/-- General additive formula for global multiplicity over an indexed partition
$\mathcal{P} = \{X_1, \dots, X_n\}$ of $\mathcal{A} \setminus \mathcal{A}_0$:
$M(\mathcal{T}) = \sum_{i=1}^n M(\mathcal{T}_{X_i}) + \sum_{i=1}^n \mathfrak{M}(\mathcal{T}, X_i) -
2 \sum_{i < j} I(X_i, X_j)$. -/
theorem M_eq_sum_subTree_add_corrM_sub_interNum_partition_fin [DecidableEq A]
    (T : PseudoRootedTree V A) {n : ℕ} (X : Fin n → Finset A)
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_disj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hX_cov : Finset.univ.biUnion X = T.tree.nonZeroArrows) :
    T.tree.M =
      ∑ i : Fin n,
          (T.subTree (X i) (fun _ h ↦ hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
            (hX_ne i)).tree.M +
        ∑ i : Fin n, T.tree.corrM (X i) -
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), T.tree.interNum (X i) (X j) := by
  have hsub : ∀ i : Fin n, X i ⊆ T.tree.nonZeroArrows := fun i _ h ↦
    hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩
  let fM : A → ℤ := fun α ↦ if h : α ∈ T.tree.nonZeroArrows then (T.arrowSubTree h).tree.M else 0
  have hsum_blocks :
      ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.M =
        (∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M) +
          ((∑ α ∈ T.tree.nonZeroArrows, T.tree.corrM {α}) - ∑ i : Fin n, T.tree.corrM (X i)) -
          ∑ i : Fin n, T.tree.interNum (X i) (X i) := by
    rw [Finset.sum_congr rfl
        (fun i _ ↦ T.M_subTree_eq_sum_arrowSubTree_general (X i) (hsub i) (hX_ne i)),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun i _ ↦ sum_arrowSubTree_eq_sum_ite T (hsub i)),
      sum_arrowSubTree_eq_sum_ite T (Finset.Subset.refl _),
      show ∑ i : Fin n, ∑ α ∈ X i, T.tree.corrM {α} =
          ∑ α ∈ T.tree.nonZeroArrows, T.tree.corrM {α} by
        rw [← hX_cov, Finset.sum_biUnion (fun _ _ _ _ hne ↦ hX_disj hne)],
      show ∑ i : Fin n, ∑ α ∈ X i, fM α = ∑ α ∈ T.tree.nonZeroArrows, fM α by
        rw [← hX_cov, Finset.sum_biUnion (fun _ _ _ _ hne ↦ hX_disj hne)]]
  have hpart := T.tree.interNum_partition_fin X hX_disj hX_cov
  have hmain := T.M_eq_sum_arrowSubTree_add_corrM_sub_interNum
  omega

end AdditiveM

end PseudoRootedTree

end

end Papers.arxiv_2409_11559
