module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.SplitRibbonGraph

import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Ribbon-Graph Edge Contraction Surgery (`contractRG`)

This module implements the Type (II) edge contraction surgery on `TauCeti.RibbonGraph.{0}` needed
for Lemma 3.3 of `arXiv:2409.01651v1`:

* `contractRG M e`: contracts the edge `{e, M.edgeRev e}` via `(M.dual.deleteEdge e).dual`.
* `contractRG_isPlanar`, `contractVertEquiv`, `contractRG_vertexDegree_none`,
  `contractRG_vertexDegree_some`: planarity, vertex bijection, and degree formulas.
* `contractRG_outerFace_edgeRev_ne`, `contractRG_outerFace_simple`,
  `contractRG_isBoundaryVertex_none`, `contractRG_isBoundaryVertex_some_iff`,
  `contractRG_nextBoundary`: outer-face and boundary-chain preservation.

All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset PaperLib TauCeti

/-! ### 1. Edge Contraction Definition, Planarity, and Face Structure -/

/-- Contract the edge `{e, M.edgeRev e}` of `M` by dualizing, deleting `e`, and dualizing back.
Via `M.dualDualIso`, each surviving dart `x` corresponds to `M.edgeRev x.1` in `M`. -/
@[expose] def contractRG (M : RibbonGraph.{0}) (e : M.D) : RibbonGraph.{0} :=
  (M.dual.deleteEdge e).dual

@[simp] theorem contractRG_edgeRev_apply (M : RibbonGraph.{0}) (e : M.D)
    (x : (contractRG M e).D) :
    ((contractRG M e).edgeRev x).1 = M.edgeRev x.1 := rfl

theorem contractRG_faceOf_eq_iff (M : RibbonGraph.{0}) (e : M.D)
    (x y : (contractRG M e).D) :
    (contractRG M e).faceOf x = (contractRG M e).faceOf y ↔
      M.faceOf (M.edgeRev x.1) = M.faceOf (M.edgeRev y.1) := by
  let e' : M.dual.D := e
  let M₁ := M.dual.deleteEdge e'
  let x₁ : M₁.D := x
  let y₁ : M₁.D := y
  have hx : M₁.dual.faceOf x₁ = M₁.dualFaceEquivVertex.symm (M₁.vertexOf (M₁.edgeRev x₁)) := by
    have h := M₁.dualFaceEquivVertex_symm_vertexOf (M₁.edgeRev x₁)
    rw [M₁.edgeRev_apply_apply] at h; exact h.symm
  have hy : M₁.dual.faceOf y₁ = M₁.dualFaceEquivVertex.symm (M₁.vertexOf (M₁.edgeRev y₁)) := by
    have h := M₁.dualFaceEquivVertex_symm_vertexOf (M₁.edgeRev y₁)
    rw [M₁.edgeRev_apply_apply] at h; exact h.symm
  have h1 : (contractRG M e).faceOf x = (contractRG M e).faceOf y ↔
      M₁.vertexOf (M₁.edgeRev x₁) = M₁.vertexOf (M₁.edgeRev y₁) := by
    change M₁.dual.faceOf x₁ = M₁.dual.faceOf y₁ ↔ _
    rw [hx, hy, M₁.dualFaceEquivVertex.symm.injective.eq_iff]
  have h2 : M₁.vertexOf (M₁.edgeRev x₁) = M₁.vertexOf (M₁.edgeRev y₁) ↔
      M.dual.rot.SameCycle (M₁.edgeRev x₁).1 (M₁.edgeRev y₁).1 := by
    rw [M₁.vertexOf_eq_vertexOf_iff]
    exact sameCycle_skipPerm_iff M.dual.rot e' (M.dual.edgeRev e') (M₁.edgeRev x₁) (M₁.edgeRev y₁)
  have h3 : M.dual.rot.SameCycle (M₁.edgeRev x₁).1 (M₁.edgeRev y₁).1 ↔
      M.facePerm.SameCycle (M.edgeRev x.1) (M.edgeRev y.1) := by
    have hrot : M.dual.rot = M.facePerm := M.rot_dual
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hrot]; exact hk⟩,
           fun ⟨k, hk⟩ ↦ ⟨k, by rw [hrot]; exact hk⟩⟩
  exact h1.trans (h2.trans (h3.trans M.faceOf_eq_faceOf_iff.symm))

theorem contractRG_isPlanar (M : RibbonGraph.{0}) (hM : M.IsPlanar) (e : M.D)
    (hE : 2 ≤ M.edgeCount) (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e)) :
    (contractRG M e).IsPlanar := by
  have hM_dual_conn : M.dual.IsConnected :=
    M.isConnected_dual_iff.mpr (M.isPlanar_iff.mp hM).1
  have hE_dual : 2 ≤ M.dual.edgeCount := by rwa [M.edgeCount_dual]
  let e' : M.dual.D := e
  have hface_ne : M.dual.faceOf e' ≠ M.dual.faceOf (M.dual.edgeRev e') := fun hfeq ↦ hv_ne <| by
    have heq' : M.vertexOf (M.edgeRev e) = M.vertexOf (M.edgeRev (M.edgeRev e)) :=
      (M.dualFaceEquivVertex_faceOf e').symm.trans
        ((congrArg M.dualFaceEquivVertex hfeq).trans
          (M.dualFaceEquivVertex_faceOf (M.dual.edgeRev e')))
    rw [M.edgeRev_apply_apply] at heq'
    exact heq'.symm
  exact (M.dual.deleteEdge e').isPlanar_dual_iff.mpr
    ((hM_dual_conn.isPlanar_deleteEdge_iff_of_faceOf_ne hE_dual hface_ne).mpr
      (M.isPlanar_dual_iff.mpr hM))

/-! ### 2. Vertex Equivalence and Degree Formulas -/

private theorem permCongr_edgeRev_rot_swap (M : RibbonGraph.{0}) (e : M.D) :
    M.edgeRev.permCongr (M.rot * Equiv.swap e (M.edgeRev e)) =
      (M.edgeRev * M.rot * M.edgeRev) * Equiv.swap e (M.edgeRev e) := by
  ext z
  simp only [Equiv.permCongr_apply, Perm.mul_apply]
  have hrev_inv : ∀ w : M.D, M.edgeRev.symm w = M.edgeRev w := fun w ↦ by
    apply M.edgeRev.injective; rw [M.edgeRev.apply_symm_apply, M.edgeRev_apply_apply]
  rw [hrev_inv]
  by_cases h1 : M.edgeRev z = e
  · have hz : z = M.edgeRev e := by rw [← h1, M.edgeRev_apply_apply]
    simp [hz]
  · by_cases h2 : M.edgeRev z = M.edgeRev e
    · have hz : z = e := M.edgeRev.injective h2
      simp [hz]
    · have hz1 : z ≠ M.edgeRev e := fun h ↦ h1 (by rw [h, M.edgeRev_apply_apply])
      have hz2 : z ≠ e := fun h ↦ h2 (by rw [h])
      simp only [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne hz2 hz1]

theorem contractRG_vertexOf_eq_iff (M : RibbonGraph.{0}) (e : M.D)
    (x y : (contractRG M e).D) :
    (contractRG M e).vertexOf x = (contractRG M e).vertexOf y ↔
      (M.rot * Equiv.swap e (M.edgeRev e)).SameCycle (M.edgeRev x.1) (M.edgeRev y.1) := by
  let e' : M.dual.D := e
  let M₁ := M.dual.deleteEdge e'
  let x₁ : M₁.D := x
  let y₁ : M₁.D := y
  have h1 : (contractRG M e).vertexOf x = (contractRG M e).vertexOf y ↔
      M₁.faceOf x₁ = M₁.faceOf y₁ := Iff.rfl
  have h2 : M₁.faceOf x₁ = M₁.faceOf y₁ ↔
      (M.dual.facePerm * Equiv.swap e' (M.dual.edgeRev e')).SameCycle x₁.1 y₁.1 := by
    rw [M₁.faceOf_eq_faceOf_iff, M.dual.facePerm_deleteEdge e']
    exact sameCycle_skipPerm_iff _ e' (M.dual.edgeRev e') x₁ y₁
  have hperm : M.dual.facePerm * Equiv.swap e' (M.dual.edgeRev e') =
      M.edgeRev.permCongr (M.rot * Equiv.swap e (M.edgeRev e)) := by
    rw [permCongr_edgeRev_rot_swap, M.facePerm_dual]
    exact congrArg _ (congrArg (Equiv.swap e')
      (congrArg (fun p : Perm M.D ↦ p e') M.edgeRev_dual))
  have h3 : (M.dual.facePerm * Equiv.swap e' (M.dual.edgeRev e')).SameCycle x₁.1 y₁.1 ↔
      (M.edgeRev.permCongr (M.rot * Equiv.swap e (M.edgeRev e))).SameCycle x.1 y.1 := by
    rw [hperm]; rfl
  have h4 : (M.edgeRev.permCongr (M.rot * Equiv.swap e (M.edgeRev e))).SameCycle x.1 y.1 ↔
      (M.rot * Equiv.swap e (M.edgeRev e)).SameCycle (M.edgeRev x.1) (M.edgeRev y.1) := by
    have heq := Equiv.Perm.sameCycle_permCongr
      (σ := M.rot * Equiv.swap e (M.edgeRev e)) M.edgeRev
      (x := M.edgeRev x.1) (y := M.edgeRev y.1)
    have hx : (M.edgeRev : M.D ≃ M.D) (M.edgeRev x.1) = x.1 := M.edgeRev_apply_apply x.1
    have hy : (M.edgeRev : M.D ≃ M.D) (M.edgeRev y.1) = y.1 := M.edgeRev_apply_apply y.1
    exact Eq.mp (congrArg (· ↔ (M.rot * Equiv.swap e (M.edgeRev e)).SameCycle
      (M.edgeRev x.1) (M.edgeRev y.1))
      (congrArg₂ (M.edgeRev.permCongr (M.rot * Equiv.swap e (M.edgeRev e))).SameCycle hx hy)) heq
  exact h1.trans (h2.trans (h3.trans h4))

private theorem mul_swap_eq_swap_mul {α : Type*} [DecidableEq α] (σ : Perm α) (a b : α) :
    σ * Equiv.swap a b = Equiv.swap (σ a) (σ b) * σ := by
  ext z
  simp only [Perm.mul_apply, Equiv.swap_apply_def, σ.apply_eq_iff_eq]
  split_ifs <;> rfl

private theorem sameCycle_mul_swap_iff {α : Type*} [Finite α] [DecidableEq α]
    (σ : Perm α) {a b : α} (hab : ¬ σ.SameCycle a b) (x y : α) :
    (σ * Equiv.swap a b).SameCycle x y ↔
      σ.SameCycle x y ∨
        ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b)) := by
  rw [mul_swap_eq_swap_mul]
  have hab' : ¬ σ.SameCycle (σ a) (σ b) := fun h ↦
    hab ((SameCycle.apply_right (SameCycle.refl σ a)).trans
      (h.trans (SameCycle.apply_right (SameCycle.refl σ b)).symm))
  have hmerge : (Equiv.swap (σ a) (σ b) * σ).SameCycle (σ a) (σ b) :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (σ.injective.mem_periodicPts (σ b)) hab'
  have hsa (z : α) : σ.SameCycle z (σ a) ↔ σ.SameCycle z a :=
    ⟨fun h ↦ h.trans (SameCycle.apply_right (SameCycle.refl σ a)).symm,
     fun h ↦ h.trans (SameCycle.apply_right (SameCycle.refl σ a))⟩
  have hsb (z : α) : σ.SameCycle z (σ b) ↔ σ.SameCycle z b :=
    ⟨fun h ↦ h.trans (SameCycle.apply_right (SameCycle.refl σ b)).symm,
     fun h ↦ h.trans (SameCycle.apply_right (SameCycle.refl σ b))⟩
  constructor
  · intro h
    rcases h.sameCycle_or_of_swap_mul with hxy | ⟨hx, hy⟩
    · exact Or.inl hxy
    · rw [hsa, hsb] at hx hy; exact Or.inr ⟨hx, hy⟩
  · rintro (hxy | ⟨hx, hy⟩)
    · exact hmerge.swap_mul_of_sameCycle hxy
    · rw [← hsa, ← hsb] at hx hy
      have hx' : (Equiv.swap (σ a) (σ b) * σ).SameCycle x (σ a) :=
        hx.elim (fun h ↦ hmerge.swap_mul_of_sameCycle h)
          (fun h ↦ (hmerge.swap_mul_of_sameCycle h).trans hmerge.symm)
      have hy' : (Equiv.swap (σ a) (σ b) * σ).SameCycle y (σ a) :=
        hy.elim (fun h ↦ hmerge.swap_mul_of_sameCycle h)
          (fun h ↦ (hmerge.swap_mul_of_sameCycle h).trans hmerge.symm)
      exact hx'.trans hy'.symm

/-- Canonical vertex decomposition of `contractRG M e`: `none` is the merged vertex of
`M.vertexOf e` and `M.vertexOf (M.edgeRev e)`, while `some ⟨v, hv⟩` preserves every other vertex. -/
noncomputable def contractVertEquiv (M : RibbonGraph.{0}) (e : M.D)
    (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e))
    (hnd1 : M.rot e ≠ e) :
    (contractRG M e).Vertex ≃
      Option {v : M.Vertex // v ≠ M.vertexOf e ∧ v ≠ M.vertexOf (M.edgeRev e)} := by
  have hab : ¬ M.rot.SameCycle e (M.edgeRev e) := fun h ↦
    hv_ne (M.vertexOf_eq_vertexOf_iff.mpr h)
  have hro_ne : M.rot e ≠ e ∧ M.rot e ≠ M.edgeRev e :=
    ⟨hnd1, fun h ↦ hab ⟨1, by simpa using h⟩⟩
  let x₀ : (contractRG M e).D := ⟨M.edgeRev (M.rot e), fun h ↦ hro_ne.2
      (M.edgeRev.injective (h.trans (M.edgeRev_apply_apply e).symm)),
    fun h ↦ hro_ne.1 (M.edgeRev.injective h)⟩
  let f : Option {v : M.Vertex // v ≠ M.vertexOf e ∧ v ≠ M.vertexOf (M.edgeRev e)} →
      (contractRG M e).Vertex
    | none => (contractRG M e).vertexOf x₀
    | some ⟨v, hv⟩ =>
      let z := (M.vertexOf_surjective v).choose
      have hzv : M.vertexOf z = v := (M.vertexOf_surjective v).choose_spec
      (contractRG M e).vertexOf ⟨M.edgeRev z,
        fun h ↦ hv.2 (by rw [← hzv, ← h, M.edgeRev_apply_apply]),
        fun h ↦ hv.1 (by rw [← hzv, M.edgeRev.injective h])⟩
  have hnone_iff (y : (contractRG M e).D) :
      (contractRG M e).vertexOf y = (contractRG M e).vertexOf x₀ ↔
        M.vertexOf (M.edgeRev y.1) = M.vertexOf e ∨
          M.vertexOf (M.edgeRev y.1) = M.vertexOf (M.edgeRev e) := by
    rw [contractRG_vertexOf_eq_iff, sameCycle_mul_swap_iff M.rot hab]
    have hx₀ : M.edgeRev x₀.1 = M.rot e := M.edgeRev_apply_apply _
    rw [hx₀]
    simp only [← M.vertexOf_eq_vertexOf_iff, M.vertexOf_rot]
    tauto
  have hf_inj : Function.Injective f := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some p₂ =>
        rcases p₂ with ⟨v₂, hv₂⟩
        simp only [f] at h
        have hh := (hnone_iff _).mp h.symm
        rw [M.edgeRev_apply_apply, (M.vertexOf_surjective v₂).choose_spec] at hh
        exact absurd hh (not_or.mpr hv₂)
    | some p₁ =>
      cases b with
      | none =>
        rcases p₁ with ⟨v₁, hv₁⟩
        simp only [f] at h
        have hh := (hnone_iff _).mp h
        rw [M.edgeRev_apply_apply, (M.vertexOf_surjective v₁).choose_spec] at hh
        exact absurd hh (not_or.mpr hv₁)
      | some p₂ =>
        rcases p₁ with ⟨v₁, hv₁⟩; rcases p₂ with ⟨v₂, hv₂⟩
        simp only [f] at h
        have hz₁ := (M.vertexOf_surjective v₁).choose_spec
        have hz₂ := (M.vertexOf_surjective v₂).choose_spec
        have hh := (contractRG_vertexOf_eq_iff M e _ _).mp h
        rw [sameCycle_mul_swap_iff M.rot hab] at hh
        simp only [M.edgeRev_apply_apply] at hh
        rcases hh with hsc | ⟨h1, _⟩
        · exact congrArg some (Subtype.ext (hz₁.symm.trans
            ((M.vertexOf_eq_vertexOf_iff.mpr hsc).trans hz₂)))
        · exfalso; rcases h1 with h | h
          · exact hv₁.1 (hz₁.symm.trans (M.vertexOf_eq_vertexOf_iff.mpr h))
          · exact hv₁.2 (hz₁.symm.trans (M.vertexOf_eq_vertexOf_iff.mpr h))
  have hf_surj : Function.Surjective f := fun u ↦ by
    obtain ⟨y, rfl⟩ := (contractRG M e).vertexOf_surjective u
    by_cases hy : M.vertexOf (M.edgeRev y.1) = M.vertexOf e ∨
        M.vertexOf (M.edgeRev y.1) = M.vertexOf (M.edgeRev e)
    · exact ⟨none, ((hnone_iff y).mpr hy).symm⟩
    · obtain ⟨h1, h2⟩ := not_or.mp hy
      have hyz := (M.vertexOf_surjective (M.vertexOf (M.edgeRev y.1))).choose_spec
      refine ⟨some ⟨M.vertexOf (M.edgeRev y.1), h1, h2⟩, ?_⟩
      simp only [f]
      exact (contractRG_vertexOf_eq_iff M e _ _).mpr
        ((sameCycle_mul_swap_iff M.rot hab _ _).mpr
          (Or.inl (M.vertexOf_eq_vertexOf_iff.mp
            (by dsimp only; rw [M.edgeRev_apply_apply]; exact hyz))))
  exact (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

theorem contractVertEquiv_vertexOf_of_mem (M : RibbonGraph.{0}) (e : M.D)
    (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e))
    (hnd1 : M.rot e ≠ e)
    (x : (contractRG M e).D)
    (hx : M.vertexOf (M.edgeRev x.1) = M.vertexOf e ∨
      M.vertexOf (M.edgeRev x.1) = M.vertexOf (M.edgeRev e)) :
    contractVertEquiv M e hv_ne hnd1 ((contractRG M e).vertexOf x) = none := by
  apply (Equiv.eq_symm_apply _).mp
  refine (contractRG_vertexOf_eq_iff M e _ _).mpr
    ((sameCycle_mul_swap_iff M.rot (fun h ↦ hv_ne (M.vertexOf_eq_vertexOf_iff.mpr h)) _ _).mpr
      (Or.inr ⟨?_, Or.inl ?_⟩))
  · simpa [M.vertexOf_eq_vertexOf_iff] using hx
  · change M.rot.SameCycle (M.edgeRev (M.edgeRev (M.rot e))) e
    rw [M.edgeRev_apply_apply]
    exact ⟨-1, by simp⟩

theorem contractVertEquiv_vertexOf_of_ne (M : RibbonGraph.{0}) (e : M.D)
    (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e))
    (hnd1 : M.rot e ≠ e)
    (x : (contractRG M e).D)
    (h1 : M.vertexOf (M.edgeRev x.1) ≠ M.vertexOf e)
    (h2 : M.vertexOf (M.edgeRev x.1) ≠ M.vertexOf (M.edgeRev e)) :
    contractVertEquiv M e hv_ne hnd1 ((contractRG M e).vertexOf x) =
      some ⟨M.vertexOf (M.edgeRev x.1), h1, h2⟩ := by
  apply (Equiv.eq_symm_apply _).mp
  refine (contractRG_vertexOf_eq_iff M e _ _).mpr
    ((sameCycle_mul_swap_iff M.rot
      (fun h ↦ hv_ne (M.vertexOf_eq_vertexOf_iff.mpr h)) _ _).mpr (Or.inl ?_))
  rw [M.edgeRev_apply_apply, ← M.vertexOf_eq_vertexOf_iff]
  exact ((M.vertexOf_surjective (M.vertexOf (M.edgeRev x.1))).choose_spec).symm

theorem contractVertEquiv_symm_some (M : RibbonGraph.{0}) (e : M.D)
    (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e))
    (hnd1 : M.rot e ≠ e)
    {v : M.Vertex} (hv : v ≠ M.vertexOf e ∧ v ≠ M.vertexOf (M.edgeRev e))
    {x : (contractRG M e).D} (hx : M.vertexOf (M.edgeRev x.1) = v) :
    (contractVertEquiv M e hv_ne hnd1).symm (some ⟨v, hv⟩) =
      (contractRG M e).vertexOf x := by
  apply (contractVertEquiv M e hv_ne hnd1).injective
  rw [(contractVertEquiv M e hv_ne hnd1).apply_symm_apply,
    contractVertEquiv_vertexOf_of_ne M e hv_ne hnd1 x (hx.symm ▸ hv.1) (hx.symm ▸ hv.2)]
  exact congrArg some (Subtype.ext hx.symm)

theorem contractRG_vertexDegree_none (M : RibbonGraph.{0}) (e : M.D)
    (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e))
    (hnd1 : M.rot e ≠ e) :
    (contractRG M e).vertexDegree
      ((contractVertEquiv M e hv_ne hnd1).symm none) =
      M.vertexDegree (M.vertexOf e) + M.vertexDegree (M.vertexOf (M.edgeRev e)) - 2 := by
  let eV := contractVertEquiv M e hv_ne hnd1
  let S₁ := (univ.filter fun z : M.D ↦ M.vertexOf z = M.vertexOf e).erase e
  let S₂ := (univ.filter fun z : M.D ↦ M.vertexOf z = M.vertexOf (M.edgeRev e)).erase (M.edgeRev e)
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun z h1 h2 ↦
    hv_ne ((mem_filter.mp (mem_erase.mp h1).2).2.symm.trans (mem_filter.mp (mem_erase.mp h2).2).2)
  rw [(contractRG M e).vertexDegree_def]
  have hbij : (univ.filter fun x : (contractRG M e).D ↦
      (contractRG M e).vertexOf x = eV.symm none).card = (S₁ ∪ S₂).card := by
    refine card_bij (fun x _ ↦ M.edgeRev x.1) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext (M.edgeRev.injective h)) fun z hz ↦ ?_
    · have hxn : eV ((contractRG M e).vertexOf x) = none := by
        rw [(mem_filter.mp hx).2, eV.apply_symm_apply]
      have hor : M.vertexOf (M.edgeRev x.1) = M.vertexOf e ∨
          M.vertexOf (M.edgeRev x.1) = M.vertexOf (M.edgeRev e) := by
        by_contra hnot; obtain ⟨h1, h2⟩ := not_or.mp hnot
        rw [contractVertEquiv_vertexOf_of_ne M e hv_ne hnd1 x h1 h2] at hxn
        exact Option.some_ne_none _ hxn
      rcases hor with h | h
      · exact mem_union_left S₂ (mem_erase.mpr
          ⟨fun hc ↦ x.2.2 ((M.edgeRev_apply_apply x.1).symm.trans
             ((congrArg M.edgeRev hc).trans
               (congrArg (fun p : Perm M.D ↦ p e) M.edgeRev_dual.symm))),
           mem_filter.mpr ⟨mem_univ _, h⟩⟩)
      · exact mem_union_right S₁ (mem_erase.mpr
          ⟨fun hc ↦ x.2.1 (M.edgeRev.injective hc),
           mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    · have hzne : M.edgeRev z ≠ e ∧ M.edgeRev z ≠ M.edgeRev e := by
        rcases mem_union.mp hz with hz1 | hz2
        · refine ⟨fun h ↦ hv_ne ?_, fun h ↦ (mem_erase.mp hz1).1 (M.edgeRev.injective h)⟩
          have hz1' := (mem_filter.mp (mem_erase.mp hz1).2).2
          rw [← hz1', show z = M.edgeRev e by rw [← h, M.edgeRev_apply_apply]]
        · refine ⟨fun h ↦ (mem_erase.mp hz2).1 (by rw [← h, M.edgeRev_apply_apply]),
            fun h ↦ hv_ne ?_⟩
          have hz2' := (mem_filter.mp (mem_erase.mp hz2).2).2
          rw [← hz2', M.edgeRev.injective h]
      let x : (contractRG M e).D := ⟨M.edgeRev z, hzne⟩
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, M.edgeRev_apply_apply z⟩
      apply eV.injective; rw [eV.apply_symm_apply]
      apply contractVertEquiv_vertexOf_of_mem
      rw [show x.1 = M.edgeRev z from rfl, M.edgeRev_apply_apply]
      rcases mem_union.mp hz with hz1 | hz2
      · exact Or.inl (mem_filter.mp (mem_erase.mp hz1).2).2
      · exact Or.inr (mem_filter.mp (mem_erase.mp hz2).2).2
  rw [hbij, card_union_of_disjoint hdisj]
  have he₁ : e ∈ univ.filter fun z : M.D ↦ M.vertexOf z = M.vertexOf e :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  have he₂ : M.edgeRev e ∈ univ.filter fun z : M.D ↦ M.vertexOf z = M.vertexOf (M.edgeRev e) :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hc1 : S₁.card = M.vertexDegree (M.vertexOf e) - 1 := by
    dsimp only [S₁]; rw [M.vertexDegree_def, card_erase_of_mem he₁]
  have hc2 : S₂.card = M.vertexDegree (M.vertexOf (M.edgeRev e)) - 1 := by
    dsimp only [S₂]; rw [M.vertexDegree_def, card_erase_of_mem he₂]
  have hp1 := M.one_le_vertexDegree (M.vertexOf e)
  have hp2 := M.one_le_vertexDegree (M.vertexOf (M.edgeRev e))
  omega

theorem contractRG_vertexDegree_some (M : RibbonGraph.{0}) (e : M.D)
    (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e))
    (hnd1 : M.rot e ≠ e)
    (v : {v : M.Vertex // v ≠ M.vertexOf e ∧ v ≠ M.vertexOf (M.edgeRev e)}) :
    (contractRG M e).vertexDegree
      ((contractVertEquiv M e hv_ne hnd1).symm (some v)) = M.vertexDegree v.1 := by
  let eV := contractVertEquiv M e hv_ne hnd1
  rw [(contractRG M e).vertexDegree_def, M.vertexDegree_def]
  refine card_bij (fun x _ ↦ M.edgeRev x.1) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext (M.edgeRev.injective h)) fun z hz ↦ ?_
  · have hxv : eV ((contractRG M e).vertexOf x) = some v := by
      rw [(mem_filter.mp hx).2, eV.apply_symm_apply]
    by_cases hor : M.vertexOf (M.edgeRev x.1) = M.vertexOf e ∨
        M.vertexOf (M.edgeRev x.1) = M.vertexOf (M.edgeRev e)
    · rw [contractVertEquiv_vertexOf_of_mem M e hv_ne hnd1 x hor] at hxv
      exact False.elim (Option.some_ne_none _ hxv.symm)
    · obtain ⟨h1, h2⟩ := not_or.mp hor
      rw [contractVertEquiv_vertexOf_of_ne M e hv_ne hnd1 x h1 h2] at hxv
      exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val (Option.some.inj hxv)⟩
  · have hzv : M.vertexOf z = v.1 := (mem_filter.mp hz).2
    have hzne : M.edgeRev z ≠ e ∧ M.edgeRev z ≠ M.edgeRev e :=
      ⟨fun h ↦ v.2.2 (by rw [← hzv, show z = M.edgeRev e by rw [← h, M.edgeRev_apply_apply]]),
       fun h ↦ v.2.1 (by rw [← hzv, M.edgeRev.injective h])⟩
    let x : (contractRG M e).D := ⟨M.edgeRev z, hzne⟩
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, M.edgeRev_apply_apply z⟩
    exact (contractVertEquiv_symm_some M e hv_ne hnd1 v.2
      (by change M.vertexOf (M.edgeRev (M.edgeRev z)) = v.1
          rw [M.edgeRev_apply_apply]; exact hzv)).symm

/-! ### 3. Outer Face and Boundary Chain Preservation -/

section ContractBoundary

theorem contract_w₀_ne (M : RibbonGraph.{0}) (outerFace : M.Face) (e : M.D)
    (he_nf : M.faceOf e ≠ outerFace) (herev_nf : M.faceOf (M.edgeRev e) ≠ outerFace)
    (w : M.D) (hw : M.faceOf w = outerFace) :
    M.edgeRev w ≠ e ∧ M.edgeRev w ≠ M.edgeRev e :=
  ⟨fun h ↦ herev_nf (by rw [← h, M.edgeRev_apply_apply]; exact hw),
   fun h ↦ he_nf (by rw [← M.edgeRev.injective h]; exact hw)⟩

theorem contractRG_faceOf_eq_outerFace'_iff (M : RibbonGraph.{0}) (outerFace : M.Face) (e : M.D)
    (he_nf : M.faceOf e ≠ outerFace) (herev_nf : M.faceOf (M.edgeRev e) ≠ outerFace)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) (x : (contractRG M e).D) :
    (contractRG M e).faceOf x =
      (contractRG M e).faceOf ⟨M.edgeRev w₀, contract_w₀_ne M outerFace e he_nf herev_nf w₀ hw₀⟩ ↔
      M.faceOf (M.edgeRev x.1) = outerFace :=
  (contractRG_faceOf_eq_iff M e x _).trans (by
    change M.faceOf (M.edgeRev x.1) = M.faceOf (M.edgeRev (M.edgeRev w₀)) ↔ _
    rw [M.edgeRev_apply_apply, hw₀])

theorem contractRG_outerFace_edgeRev_ne (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hrev : ∀ d : M.D, M.faceOf d = outerFace → M.faceOf (M.edgeRev d) ≠ outerFace) (e : M.D)
    (he_nf : M.faceOf e ≠ outerFace) (herev_nf : M.faceOf (M.edgeRev e) ≠ outerFace)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) (x : (contractRG M e).D)
    (hx : (contractRG M e).faceOf x =
      (contractRG M e).faceOf
        ⟨M.edgeRev w₀, contract_w₀_ne M outerFace e he_nf herev_nf w₀ hw₀⟩) :
    (contractRG M e).faceOf ((contractRG M e).edgeRev x) ≠
      (contractRG M e).faceOf
        ⟨M.edgeRev w₀, contract_w₀_ne M outerFace e he_nf herev_nf w₀ hw₀⟩ := by
  have hx' := (contractRG_faceOf_eq_outerFace'_iff M outerFace e he_nf herev_nf hw₀ x).mp hx
  intro hfc
  have hfc' := (contractRG_faceOf_eq_outerFace'_iff M outerFace e he_nf herev_nf hw₀ _).mp hfc
  have hfc'' : M.faceOf x.1 = outerFace :=
    (congrArg M.faceOf (M.edgeRev_apply_apply x.1)).symm.trans hfc'
  exact hrev x.1 hfc'' hx'

theorem contractRG_outerFace_simple (M : RibbonGraph.{0}) (outerFace : M.Face)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    (e : M.D) (hσ : IsBoundaryVertex M outerFace (M.vertexOf e))
    (hα : ¬ IsBoundaryVertex M outerFace (M.vertexOf (M.edgeRev e)))
    (he_nf : M.faceOf e ≠ outerFace) (herev_nf : M.faceOf (M.edgeRev e) ≠ outerFace)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) (x₁ x₂ : (contractRG M e).D)
    (h1 : (contractRG M e).faceOf x₁ =
      (contractRG M e).faceOf ⟨M.edgeRev w₀, contract_w₀_ne M outerFace e he_nf herev_nf w₀ hw₀⟩)
    (h2 : (contractRG M e).faceOf x₂ =
      (contractRG M e).faceOf ⟨M.edgeRev w₀, contract_w₀_ne M outerFace e he_nf herev_nf w₀ hw₀⟩)
    (hv : (contractRG M e).vertexOf x₁ = (contractRG M e).vertexOf x₂) : x₁ = x₂ := by
  have h1' := (contractRG_faceOf_eq_outerFace'_iff M outerFace e he_nf herev_nf hw₀ x₁).mp h1
  have h2' := (contractRG_faceOf_eq_outerFace'_iff M outerFace e he_nf herev_nf hw₀ x₂).mp h2
  have hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e) := fun h ↦ hα (h ▸ hσ)
  have hv' := (contractRG_vertexOf_eq_iff M e x₁ x₂).mp hv
  rw [sameCycle_mul_swap_iff M.rot (fun h ↦ hv_ne (M.vertexOf_eq_vertexOf_iff.mpr h))] at hv'
  have hv_eq : M.vertexOf (M.edgeRev x₁.1) = M.vertexOf (M.edgeRev x₂.1) := by
    rcases hv' with hsc | ⟨hx1, hx2⟩
    · exact M.vertexOf_eq_vertexOf_iff.mpr hsc
    · have ha : M.vertexOf (M.edgeRev x₁.1) = M.vertexOf e :=
        hx1.elim (fun h ↦ M.vertexOf_eq_vertexOf_iff.mpr h)
          (fun h ↦ absurd ⟨_, h1', M.vertexOf_eq_vertexOf_iff.mpr h⟩ hα)
      have hb : M.vertexOf (M.edgeRev x₂.1) = M.vertexOf e :=
        hx2.elim (fun h ↦ M.vertexOf_eq_vertexOf_iff.mpr h)
          (fun h ↦ absurd ⟨_, h2', M.vertexOf_eq_vertexOf_iff.mpr h⟩ hα)
      exact ha.trans hb.symm
  exact Subtype.ext (M.edgeRev.injective (hsimple _ _ h1' h2' hv_eq))

theorem contractRG_isBoundaryVertex_none (M : RibbonGraph.{0}) (outerFace : M.Face) (e : M.D)
    (hσ : IsBoundaryVertex M outerFace (M.vertexOf e))
    (he_nf : M.faceOf e ≠ outerFace) (herev_nf : M.faceOf (M.edgeRev e) ≠ outerFace)
    (hnd1 : M.rot e ≠ e)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace)
    (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e)) :
    IsBoundaryVertex (contractRG M e)
      ((contractRG M e).faceOf ⟨M.edgeRev w₀, contract_w₀_ne M outerFace e he_nf herev_nf w₀ hw₀⟩)
      ((contractVertEquiv M e hv_ne hnd1).symm none) := by
  obtain ⟨wσ, hwσf, hwσv⟩ := hσ
  let xσ : (contractRG M e).D :=
    ⟨M.edgeRev wσ, contract_w₀_ne M outerFace e he_nf herev_nf wσ hwσf⟩
  refine ⟨xσ,
    (contractRG_faceOf_eq_outerFace'_iff M outerFace e he_nf herev_nf hw₀ xσ).mpr
      (by change M.faceOf (M.edgeRev (M.edgeRev wσ)) = outerFace
          rw [M.edgeRev_apply_apply]; exact hwσf), ?_⟩
  apply (contractVertEquiv M e hv_ne hnd1).injective
  rw [(contractVertEquiv M e hv_ne hnd1).apply_symm_apply]
  exact contractVertEquiv_vertexOf_of_mem M e hv_ne hnd1 xσ
    (Or.inl (by
      change M.vertexOf (M.edgeRev (M.edgeRev wσ)) = M.vertexOf e
      rw [M.edgeRev_apply_apply]; exact hwσv))

theorem contractRG_isBoundaryVertex_some_iff (M : RibbonGraph.{0}) (outerFace : M.Face) (e : M.D)
    (he_nf : M.faceOf e ≠ outerFace) (herev_nf : M.faceOf (M.edgeRev e) ≠ outerFace)
    (hnd1 : M.rot e ≠ e)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace)
    (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e))
    (v : {v : M.Vertex // v ≠ M.vertexOf e ∧ v ≠ M.vertexOf (M.edgeRev e)}) :
    IsBoundaryVertex (contractRG M e)
      ((contractRG M e).faceOf ⟨M.edgeRev w₀, contract_w₀_ne M outerFace e he_nf herev_nf w₀ hw₀⟩)
      ((contractVertEquiv M e hv_ne hnd1).symm (some v)) ↔
      IsBoundaryVertex M outerFace v.1 := by
  constructor
  · rintro ⟨x, hxf, hxv⟩
    have hxf' := (contractRG_faceOf_eq_outerFace'_iff M outerFace e he_nf herev_nf hw₀ x).mp hxf
    have h3 := congrArg (contractVertEquiv M e hv_ne hnd1) hxv
    rw [(contractVertEquiv M e hv_ne hnd1).apply_symm_apply] at h3
    by_cases hor : M.vertexOf (M.edgeRev x.1) = M.vertexOf e ∨
        M.vertexOf (M.edgeRev x.1) = M.vertexOf (M.edgeRev e)
    · rw [contractVertEquiv_vertexOf_of_mem M e hv_ne hnd1 x hor] at h3
      exact False.elim (Option.some_ne_none _ h3.symm)
    · obtain ⟨h1, h2⟩ := not_or.mp hor
      rw [contractVertEquiv_vertexOf_of_ne M e hv_ne hnd1 x h1 h2] at h3
      exact ⟨M.edgeRev x.1, hxf', congrArg Subtype.val (Option.some.inj h3)⟩
  · rintro ⟨w, hwf, hwv⟩
    let x : (contractRG M e).D := ⟨M.edgeRev w, contract_w₀_ne M outerFace e he_nf herev_nf w hwf⟩
    refine ⟨x, (contractRG_faceOf_eq_outerFace'_iff M outerFace e he_nf herev_nf hw₀ x).mpr
      (by change M.faceOf (M.edgeRev (M.edgeRev w)) = outerFace
          rw [M.edgeRev_apply_apply]; exact hwf), ?_⟩
    exact (contractVertEquiv_symm_some M e hv_ne hnd1 v.2
      (by change M.vertexOf (M.edgeRev (M.edgeRev w)) = v.1
          rw [M.edgeRev_apply_apply]; exact hwv)).symm

theorem contractRG_nextBoundary (M : RibbonGraph.{0}) (outerFace : M.Face) (e : M.D)
    (he_nf : M.faceOf e ≠ outerFace) (herev_nf : M.faceOf (M.edgeRev e) ≠ outerFace)
    (hnd1 : M.rot e ≠ e)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace)
    (hv_ne : M.vertexOf e ≠ M.vertexOf (M.edgeRev e))
    {u z : M.Vertex} (hnb : NextBoundaryRG M outerFace u z) :
    let eV := contractVertEquiv M e hv_ne hnd1
    let mapV (v : M.Vertex) : (contractRG M e).Vertex :=
      if h : v ≠ M.vertexOf e ∧ v ≠ M.vertexOf (M.edgeRev e) then eV.symm (some ⟨v, h⟩)
      else eV.symm none
    NextBoundaryRG (contractRG M e)
      ((contractRG M e).faceOf ⟨M.edgeRev w₀, contract_w₀_ne M outerFace e he_nf herev_nf w₀ hw₀⟩)
      (mapV u) (mapV z) := by
  intro eV mapV
  rcases hnb with ⟨w, hwf, hwu, hwv⟩
  let x : (contractRG M e).D := ⟨M.edgeRev w, contract_w₀_ne M outerFace e he_nf herev_nf w hwf⟩
  refine ⟨x, (contractRG_faceOf_eq_outerFace'_iff M outerFace e he_nf herev_nf hw₀ x).mpr
    (by change M.faceOf (M.edgeRev (M.edgeRev w)) = outerFace
        rw [M.edgeRev_apply_apply]; exact hwf), ?_, ?_⟩
  · have hxu : M.vertexOf (M.edgeRev ((contractRG M e).edgeRev x).1) = u := by
      rw [contractRG_edgeRev_apply, M.edgeRev_apply_apply]
      exact hwu
    dsimp only [mapV]; split_ifs with hu
    · exact (contractVertEquiv_symm_some M e hv_ne hnd1 hu hxu).symm
    · have hor : M.vertexOf (M.edgeRev ((contractRG M e).edgeRev x).1) = M.vertexOf e ∨
          M.vertexOf (M.edgeRev ((contractRG M e).edgeRev x).1) = M.vertexOf (M.edgeRev e) := by
        rw [hxu]; tauto
      apply eV.injective; rw [eV.apply_symm_apply]
      exact contractVertEquiv_vertexOf_of_mem M e hv_ne hnd1 _ hor
  · have hxz : M.vertexOf (M.edgeRev x.1) = z := by
      change M.vertexOf (M.edgeRev (M.edgeRev w)) = z
      rw [M.edgeRev_apply_apply, hwv]
    dsimp only [mapV]; split_ifs with hz
    · exact (contractVertEquiv_symm_some M e hv_ne hnd1 hz hxz).symm
    · have hor : M.vertexOf (M.edgeRev x.1) = M.vertexOf e ∨
          M.vertexOf (M.edgeRev x.1) = M.vertexOf (M.edgeRev e) := by
        rw [hxz]; tauto
      apply eV.injective; rw [eV.apply_symm_apply]
      exact contractVertEquiv_vertexOf_of_mem M e hv_ne hnd1 _ hor

end ContractBoundary

end Papers.arxiv_2409_01651
