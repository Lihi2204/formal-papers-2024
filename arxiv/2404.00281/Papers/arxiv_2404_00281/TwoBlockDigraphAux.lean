/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.TwoBlockPathCore

/-!
# Two-Block Parity Bridges, Isolated-Vertex Digraph, and Border Generating Functions

Bridge and isolated-vertex augmentation infrastructure for Section 4.1 (`\label{thm4.3}`,
`stembridge_Mar29.tex`, lines 665–715) and Section 3.2 (`\label{stem2}`, lines 536–542) of
Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and
applications into skew-orthogonal polynomials* (`arXiv:2404.00281v1`):

1. **`.ee` bridge to Section 5 (`MultiBlockPathFamily`)**:
   `equivMultiBlockPathFamily`, `weight_equivMultiBlockPathFamily`,
   `twoBlockParityGF_ee_eq_multiBlockPathGF`, and `pfaffian_blockPfaffianMatrix_twoBlock_eq_ee`.
2. **Isolated-vertex digraph extension `auxDigraph`**:
   acyclic lift `auxDigraph_isAcyclic`, walk equivalence `auxWalkEquiv`, vertex-disjointness and
   `totalPathWeight` transport lemmas.
3. **Augmentation boundary maps (`uAugU`, `uAugI`, `vAugV`, `vAugJ`) and border identities**:
   `intervalPathGF2_uAug_*` and `revIntervalPathGF2_vAug_*`.

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. Equivalence Between `.ee` Two-Block Path Families and `m = 1, n = 1` Multi-Block -/

section TwoBlockToMultiBlock

variable {V : Type*} {r s p q : ℕ} {D : _root_.Digraph V}
  {u : Fin r → V} {v : Fin s → V} {I : Fin p → V} {J : Fin q → V}

private def liftEndU (x : Fin p ⊕ Fin s) :
    Fin ((fun _ : Fin 1 ↦ p) 0) ⊕ TgtIdx (fun _ : Fin 1 ↦ s) :=
  Sum.map id (fun j ↦ ⟨0, j⟩) x

private def liftStartV (y : Fin q ⊕ Fin r) :
    Fin ((fun _ : Fin 1 ↦ q) 0) ⊕ SrcIdx (fun _ : Fin 1 ↦ r) :=
  Sum.map id (fun i ↦ ⟨0, i⟩) y

private def dropEndU (x : Fin p ⊕ TgtIdx (fun _ : Fin 1 ↦ s)) : Fin p ⊕ Fin s :=
  Sum.map id Sigma.snd x

private def dropStartV (y : Fin q ⊕ SrcIdx (fun _ : Fin 1 ↦ r)) : Fin q ⊕ Fin r :=
  Sum.map id Sigma.snd y

private lemma elim_liftEndU (x : Fin p ⊕ Fin s) :
    (liftEndU x).elim I (fun c : TgtIdx (fun _ : Fin 1 ↦ s) ↦ v c.2) = x.elim I v := by
  rcases x with a | j <;> rfl

private lemma elim_liftStartV (y : Fin q ⊕ Fin r) :
    (liftStartV y).elim J (fun a : SrcIdx (fun _ : Fin 1 ↦ r) ↦ u a.2) = y.elim J u := by
  rcases y with b | i <;> rfl

private lemma elim_dropEndU (x : Fin p ⊕ TgtIdx (fun _ : Fin 1 ↦ s)) :
    (dropEndU x).elim I v = x.elim I (fun c : TgtIdx (fun _ : Fin 1 ↦ s) ↦ v c.2) := by
  rcases x with a | ⟨_, j⟩ <;> rfl

private lemma elim_dropStartV (y : Fin q ⊕ SrcIdx (fun _ : Fin 1 ↦ r)) :
    (dropStartV y).elim J u = y.elim J (fun a : SrcIdx (fun _ : Fin 1 ↦ r) ↦ u a.2) := by
  rcases y with b | ⟨_, i⟩ <;> rfl

private def toMultiBlockPathFamily (P : TwoBlockPathFamily D u v I J) (hP : P.hasParity .ee) :
    MultiBlockPathFamily D (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
      (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ J) where
  endU a := liftEndU (P.endU a.2)
  startV c := liftStartV (P.startV c.2)
  match_iff := fun ⟨k, i⟩ ⟨l, j⟩ ↦ by
    have hk : k = 0 := Subsingleton.elim k 0; have hl : l = 0 := Subsingleton.elim l 0
    subst hk hl; constructor
    · intro h; rcases hU : P.endU i with a | j'
      · simp [liftEndU, hU] at h
      · rw [hU] at h; simp only [liftEndU, Sum.map_inr, Sum.inr.injEq] at h
        have hj : j' = j := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        subst hj; simp [liftStartV, (P.match_iff i j').mp hU]
    · intro h; rcases hV : P.startV j with b | i'
      · simp [liftStartV, hV] at h
      · rw [hV] at h; simp only [liftStartV, Sum.map_inr, Sum.inr.injEq] at h
        have hi : i' = i := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        subst hi; simp [liftEndU, (P.match_iff i' j).mpr hV]
  walkU a := castWalk rfl (elim_liftEndU (P.endU a.2)).symm (P.walkU a.2)
  walkV c := castWalk (elim_liftStartV (P.startV c.2)).symm rfl (P.walkV c.2)
  walk_match := fun ⟨k, i⟩ ⟨l, j⟩ h ↦ by
    have hk : k = 0 := Subsingleton.elim k 0; have hl : l = 0 := Subsingleton.elim l 0
    subst hk hl
    have hU : P.endU i = .inr j := by
      rcases h' : P.endU i with a | j'
      · simp [liftEndU, h'] at h
      · rw [h'] at h; simp only [liftEndU, Sum.map_inr, Sum.inr.injEq] at h
        have hj : j' = j := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        subst hj; rfl
    exact (heq_castWalk _ _ _).trans ((P.walk_match i j hU).trans (heq_castWalk _ _ _).symm)
  disjoint_walkU := fun ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne ↦ by
    have hi : i₁ ≠ i₂ := fun h ↦ hne (Sigma.ext (Subsingleton.elim k₁ k₂) (heq_of_eq h))
    dsimp only
    rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
    exact P.disjoint_walkU hi
  disjoint_walkV := fun ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ hne ↦ by
    have hj : j₁ ≠ j₂ := fun h ↦ hne (Sigma.ext (Subsingleton.elim l₁ l₂) (heq_of_eq h))
    dsimp only
    rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
    exact P.disjoint_walkV hj
  disjoint_walkU_walkV := fun ⟨k, i⟩ ⟨l, j⟩ hne ↦ by
    have hne' : P.endU i ≠ .inr j := fun h ↦
      hne (by simp [liftEndU, h, Subsingleton.elim l 0])
    dsimp only
    rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
    exact P.disjoint_walkU_walkV i j hne'
  even_unmatchedU k := by
    have hE := ((TwoBlockParity.matches_ee _ _).mp
      ((TwoBlockPathFamily.hasParity_iff P .ee).mp hP)).1
    rw [TwoBlockPathFamily.unmatchedUCount_def] at hE
    convert hE using 2; ext i; rcases P.endU i with a | j <;> simp [liftEndU]
  even_unmatchedV l := by
    have hE := ((TwoBlockParity.matches_ee _ _).mp
      ((TwoBlockPathFamily.hasParity_iff P .ee).mp hP)).2
    rw [TwoBlockPathFamily.unmatchedVCount_def] at hE
    convert hE using 2; ext j; rcases P.startV j with b | i <;> simp [liftStartV]

private def ofMultiBlockPathFamily
    (M : MultiBlockPathFamily D (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
      (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ J)) :
    {P : TwoBlockPathFamily D u v I J // P.hasParity .ee} :=
  ⟨{ endU := fun i ↦ dropEndU (M.endU ⟨0, i⟩)
     startV := fun j ↦ dropStartV (M.startV ⟨0, j⟩)
     match_iff := fun i j ↦ by
       constructor
       · intro h; rcases hU : M.endU ⟨0, i⟩ with a | ⟨l, j'⟩
         · simp [dropEndU, hU] at h
         · rw [hU] at h; simp only [dropEndU, Sum.map_inr, Sum.inr.injEq] at h
           have hl : l = 0 := Subsingleton.elim l 0
           subst hl; have hj : j' = j := h; subst hj
           simp [dropStartV, (M.match_iff ⟨0, i⟩ ⟨0, j'⟩).mp hU]
       · intro h; rcases hV : M.startV ⟨0, j⟩ with b | ⟨k, i'⟩
         · simp [dropStartV, hV] at h
         · rw [hV] at h; simp only [dropStartV, Sum.map_inr, Sum.inr.injEq] at h
           have hk : k = 0 := Subsingleton.elim k 0
           subst hk; have hi : i' = i := h; subst hi
           simp [dropEndU, (M.match_iff ⟨0, i'⟩ ⟨0, j⟩).mpr hV]
     walkU := fun i ↦ castWalk rfl (elim_dropEndU (M.endU ⟨0, i⟩)).symm (M.walkU ⟨0, i⟩)
     walkV := fun j ↦ castWalk (elim_dropStartV (M.startV ⟨0, j⟩)).symm rfl (M.walkV ⟨0, j⟩)
     walk_match := fun i j h ↦ by
       have hU : M.endU ⟨0, i⟩ = .inr ⟨0, j⟩ := by
         rcases h' : M.endU ⟨0, i⟩ with a | ⟨l, j'⟩
         · simp [dropEndU, h'] at h
         · rw [h'] at h; simp only [dropEndU, Sum.map_inr, Sum.inr.injEq] at h
           have hl : l = 0 := Subsingleton.elim l 0
           subst hl; have hj : j' = j := h; subst hj; rfl
       exact (heq_castWalk _ _ _).trans
         ((M.walk_match ⟨0, i⟩ ⟨0, j⟩ hU).trans (heq_castWalk _ _ _).symm)
     disjoint_walkU := fun i₁ i₂ hne ↦ by
       dsimp only
       rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
       exact M.disjoint_walkU fun h ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
     disjoint_walkV := fun j₁ j₂ hne ↦ by
       dsimp only
       rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
       exact M.disjoint_walkV fun h ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
     disjoint_walkU_walkV := fun i j hne ↦ by
       have hne' : M.endU ⟨0, i⟩ ≠ .inr ⟨0, j⟩ := fun h ↦ hne (by simp [dropEndU, h])
       dsimp only
       rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
       exact M.disjoint_walkU_walkV ⟨0, i⟩ ⟨0, j⟩ hne' },
   (TwoBlockPathFamily.hasParity_iff _ .ee).mpr ((TwoBlockParity.matches_ee _ _).mpr
     ⟨by
       rw [TwoBlockPathFamily.unmatchedUCount_def]
       convert M.even_unmatchedU 0 using 2
       ext i; rcases M.endU ⟨0, i⟩ with a | c <;> simp [dropEndU],
      by
       rw [TwoBlockPathFamily.unmatchedVCount_def]
       convert M.even_unmatchedV 0 using 2
       ext j; rcases M.startV ⟨0, j⟩ with b | a <;> simp [dropStartV]⟩)⟩

/-- Canonical weight-preserving bijection between `.ee` two-block path families and `m = 1, n = 1`
multi-block path families. -/
def equivMultiBlockPathFamily (D : _root_.Digraph V) (u : Fin r → V) (v : Fin s → V)
    (I : Fin p → V) (J : Fin q → V) :
    {P : TwoBlockPathFamily D u v I J // P.hasParity .ee} ≃
      MultiBlockPathFamily D (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
        (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ J) where
  toFun P := toMultiBlockPathFamily P.1 P.2
  invFun M := ofMultiBlockPathFamily M
  left_inv P := by
    apply Subtype.ext; apply TwoBlockPathFamily.ext
    · ext i; dsimp only [toMultiBlockPathFamily, ofMultiBlockPathFamily]
      rcases P.1.endU i with a | j <;> rfl
    · ext j; dsimp only [toMultiBlockPathFamily, ofMultiBlockPathFamily]
      rcases P.1.startV j with b | i <;> rfl
    · refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_; cases eq_of_heq hi
      dsimp only [toMultiBlockPathFamily, ofMultiBlockPathFamily]
      exact (heq_castWalk _ _ _).trans (heq_castWalk _ _ _)
    · refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_; cases eq_of_heq hj
      dsimp only [toMultiBlockPathFamily, ofMultiBlockPathFamily]
      exact (heq_castWalk _ _ _).trans (heq_castWalk _ _ _)
  right_inv M := by
    apply MultiBlockPathFamily.ext
    · ext ⟨k, i⟩; have hk : k = 0 := Subsingleton.elim k 0; subst hk
      dsimp only [toMultiBlockPathFamily, ofMultiBlockPathFamily]
      rcases h : M.endU ⟨0, i⟩ with a | ⟨l, j⟩
      · rfl
      · have hl : l = 0 := Subsingleton.elim l 0; subst hl; rfl
    · ext ⟨l, j⟩; have hl : l = 0 := Subsingleton.elim l 0; subst hl
      dsimp only [toMultiBlockPathFamily, ofMultiBlockPathFamily]
      rcases h : M.startV ⟨0, j⟩ with b | ⟨k, i⟩
      · rfl
      · have hk : k = 0 := Subsingleton.elim k 0; subst hk; rfl
    · refine Function.hfunext rfl fun ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h ↦ ?_
      have hk₁ : k₁ = 0 := Subsingleton.elim k₁ 0; subst hk₁
      have hk₂ : k₂ = 0 := Subsingleton.elim k₂ 0; subst hk₂
      cases eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h)).2
      dsimp only [toMultiBlockPathFamily, ofMultiBlockPathFamily]
      exact (heq_castWalk _ _ _).trans (heq_castWalk _ _ _)
    · refine Function.hfunext rfl fun ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ h ↦ ?_
      have hl₁ : l₁ = 0 := Subsingleton.elim l₁ 0; subst hl₁
      have hl₂ : l₂ = 0 := Subsingleton.elim l₂ 0; subst hl₂
      cases eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h)).2
      dsimp only [toMultiBlockPathFamily, ofMultiBlockPathFamily]
      exact (heq_castWalk _ _ _).trans (heq_castWalk _ _ _)

@[simp] theorem weight_equivMultiBlockPathFamily {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R) (P : {P : TwoBlockPathFamily D u v I J // P.hasParity .ee}) :
    (equivMultiBlockPathFamily D u v I J P).weight w = P.1.weight w := by
  rw [MultiBlockPathFamily.weight_def, TwoBlockPathFamily.weight_def]
  congr 1
  · rw [Fintype.prod_sigma, Fin.prod_univ_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact pathWeight_castWalk w rfl (elim_liftEndU (P.1.endU i)).symm (P.1.walkU i)
  · rw [Fintype.prod_sigma, Fin.prod_univ_one]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hL : ((equivMultiBlockPathFamily D u v I J P).startV ⟨0, j⟩).isLeft =
        (P.1.startV j).isLeft := by
      rcases hV : P.1.startV j with b | i <;>
        simp [equivMultiBlockPathFamily, toMultiBlockPathFamily, liftStartV, hV]
    rw [hL]
    split_ifs
    · exact pathWeight_castWalk w (elim_liftStartV (P.1.startV j)).symm rfl (P.1.walkV j)
    · rfl

/-- Under `IsTwoBlockDCompatible`, `twoBlockParityGF` in class `.ee` equals the `m = 1, n = 1`
multi-block path generating function `multiBlockPathGF`. -/
theorem twoBlockParityGF_ee_eq_multiBlockPathGF [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    {u : Fin r → V} {v : Fin s → V} {I : Fin p → V} {J : Fin q → V}
    (hcomp : IsTwoBlockDCompatible D u v I J) :
    twoBlockParityGF hD w u v I J .ee =
      multiBlockPathGF hD w (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
        (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ J) := by
  classical
  let _ : Fintype (TwoBlockPathFamily D u v I J) :=
    @Fintype.ofFinite _ (finite_twoBlockPathFamily hD u v I J)
  let _ : Fintype (MultiBlockPathFamily D (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
      (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ J)) :=
    @Fintype.ofFinite _ (finite_multiBlockPathFamily hD _ _ _ _)
  rw [twoBlockParityGF_eq_sum_of_isTwoBlockDCompatible hD w hcomp .ee, multiBlockPathGF_eq_sum,
    Finset.sum_subtype (Finset.univ.filter fun P : TwoBlockPathFamily D u v I J ↦
        P.hasParity .ee)
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl),
    ← Equiv.sum_comp (equivMultiBlockPathFamily D u v I J).symm]
  exact Finset.sum_congr rfl fun M _ ↦ by
    have hw := weight_equivMultiBlockPathFamily w ((equivMultiBlockPathFamily D u v I J).symm M)
    simpa only [Equiv.apply_symm_apply] using hw.symm

/-- Direct `.ee` specialization of Theorem `\label{pf2}` (`MultiBlockPfaffian`) to two blocks. -/
theorem pfaffian_blockPfaffianMatrix_twoBlock_eq_ee [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    {u : Fin r → V} {v : Fin s → V} {I : Fin p → V} {J : Fin q → V}
    (hcomp : IsTwoBlockDCompatible D u v I J) (hsep : IsTwoBlockDSeparated D u v I J)
    {M : ℕ} (heven : ∑ _ : Fin 1, r + ∑ _ : Fin 1, s = 2 * M) :
    (blockPfaffianMatrix hD w (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
        (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ J) heven).pfaffian =
      twoBlockParityGF hD w u v I J .ee := by
  rw [blockPfaffianMatrix_pfaffian_eq_multiBlockPathGF hD w BlockOrder.twoBlock
      ((isTwoBlockDCompatible_iff_isBlockDCompatible D u v I J).mp hcomp)
      ((isTwoBlockDSeparated_iff_isBlockDSeparated D u v I J).mp hsep) heven,
    twoBlockParityGF_ee_eq_multiBlockPathGF hD w hcomp]

end TwoBlockToMultiBlock

/-! ### 2. Isolated-Vertex Digraph Augmentation `auxDigraph` -/

section AuxDigraph

variable {V : Type*}

/-- Digraph extension adding one isolated vertex `none : Option V` to `D : _root_.Digraph V`. -/
@[expose] def auxDigraph (D : _root_.Digraph V) : _root_.Digraph (Option V) where
  Adj a b := match a, b with
    | .some x, .some y => D.Adj x y
    | _, _ => False

theorem auxDigraph_def (D : _root_.Digraph V) :
    auxDigraph D = ⟨fun a b ↦ match a, b with | .some x, .some y => D.Adj x y | _, _ => False⟩ :=
  rfl

@[simp, grind =] theorem auxDigraph_adj_some_some (D : _root_.Digraph V) (x y : V) :
    (auxDigraph D).Adj (.some x) (.some y) ↔ D.Adj x y := Iff.rfl

@[simp] theorem auxDigraph_adj_none_left (D : _root_.Digraph V) (b : Option V) :
    ¬ (auxDigraph D).Adj none b := by cases b <;> simp [auxDigraph_def]

@[simp] theorem auxDigraph_adj_none_right (D : _root_.Digraph V) (a : Option V) :
    ¬ (auxDigraph D).Adj a none := by cases a <;> simp [auxDigraph_def]

private lemma transGen_auxDigraph {D : _root_.Digraph V} {a b : Option V}
    (h : Relation.TransGen (auxDigraph D).Adj a b) :
    ∃ x y : V, a = .some x ∧ b = .some y ∧ Relation.TransGen D.Adj x y := by
  induction h with
  | @single b' hadj =>
    rcases a with _ | x <;> rcases b' with _ | y
    · exact absurd hadj (auxDigraph_adj_none_left D none)
    · exact absurd hadj (auxDigraph_adj_none_left D (.some y))
    · exact absurd hadj (auxDigraph_adj_none_right D (.some x))
    · exact ⟨x, y, rfl, rfl, Relation.TransGen.single ((auxDigraph_adj_some_some D x y).mp hadj)⟩
  | @tail b' c _ hbc ih =>
    rcases ih with ⟨x, y, rfl, rfl, hxy⟩
    rcases c with _ | z
    · exact absurd hbc (auxDigraph_adj_none_right D (.some y))
    · exact ⟨x, z, rfl, rfl, hxy.tail ((auxDigraph_adj_some_some D y z).mp hbc)⟩

/-- `auxDigraph D` preserves directed acyclicity. -/
theorem auxDigraph_isAcyclic {D : _root_.Digraph V} (hD : D.IsAcyclic) :
    (auxDigraph D).IsAcyclic := fun _ h ↦ by
  obtain ⟨x, y, hx, hy, hxy⟩ := transGen_auxDigraph h
  cases Option.some.inj (hx.symm.trans hy); exact hD x hxy

/-- Lift an edge weight function from `D` to `auxDigraph D`. -/
@[expose] def auxEdgeWeight {D : _root_.Digraph V} {R : Type*} (w : ∀ x y : V, D.AdjHom x y → R) :
    ∀ a b : Option V, (auxDigraph D).AdjHom a b → R
  | .some x, .some y, e => w x y ⟨(auxDigraph_adj_some_some D x y).mp e.down⟩
  | none, _, e => False.elim ((auxDigraph_adj_none_left D _) e.down)
  | .some _, none, e => False.elim ((auxDigraph_adj_none_right D _) e.down)

@[simp, grind =] theorem auxEdgeWeight_some_some {D : _root_.Digraph V} {R : Type*}
    (w : ∀ x y : V, D.AdjHom x y → R) (x y : V)
    (e : (auxDigraph D).AdjHom (.some x) (.some y)) :
    auxEdgeWeight w (.some x) (.some y) e = w x y ⟨e.down⟩ := rfl

section WalksAndWeights

variable {D : _root_.Digraph V}

/-- Every `auxDigraph D`-walk starting at `none` ends at `none`. -/
theorem eq_none_of_arrowWalk_none_left {b : Option V}
    (p : ArrowWalk (auxDigraph D).AdjHom none b) : b = none := by
  induction p with
  | nil => rfl
  | @cons m b' q e ih => subst ih; exact (auxDigraph_adj_none_left D b' e.down).elim

/-- Every `auxDigraph D`-walk ending at `none` starts at `none`. -/
theorem eq_none_of_arrowWalk_none_right {a : Option V}
    (p : ArrowWalk (auxDigraph D).AdjHom a none) : a = none := by
  cases p with
  | nil => rfl
  | @cons m _ q e => exact (auxDigraph_adj_none_right D m e.down).elim

/-- Any `auxDigraph D`-walk from `none` to `none` is the empty walk. -/
theorem arrowWalk_none_eq_nil (p : ArrowWalk (auxDigraph D).AdjHom none none) :
    p = ArrowWalk.nil none := by
  cases p with
  | nil => rfl
  | @cons m _ q e => exact (auxDigraph_adj_none_right D m e.down).elim

private lemma vertices_arrowWalk_none {a b : Option V}
    (p : ArrowWalk (auxDigraph D).AdjHom a b) (ha : a = none ∨ b = none) :
    a = none ∧ b = none ∧ ∀ z ∈ p.vertices, z = none := by
  have hab : a = none ∧ b = none := by
    rcases ha with rfl | rfl
    · exact ⟨rfl, eq_none_of_arrowWalk_none_left p⟩
    · exact ⟨eq_none_of_arrowWalk_none_right p, rfl⟩
  rcases hab with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, fun z hz ↦ ?_⟩
  rw [arrowWalk_none_eq_nil p, TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz; exact hz

private def liftAuxWalk {x : V} :
    ∀ {y : V}, ArrowWalk D.AdjHom x y → ArrowWalk (auxDigraph D).AdjHom (.some x) (.some y)
  | _, @_root_.Quiver.Path.nil _ .(_) _ => ArrowWalk.nil (Option.some x)
  | _, @_root_.Quiver.Path.cons _ .(_) _ b c p e =>
    ((liftAuxWalk p).cons (⟨e.down⟩ : (auxDigraph D).AdjHom (Option.some b) (Option.some c)))

private def dropAuxWalkAux {x : V} :
    ∀ {b : Option V}, ArrowWalk (auxDigraph D).AdjHom (.some x) b →
      ∀ {y : V}, b = .some y → ArrowWalk D.AdjHom x y
  | _, @_root_.Quiver.Path.nil _ .(_) _, _, h => Option.some.inj h ▸ ArrowWalk.nil x
  | _, @_root_.Quiver.Path.cons _ .(_) _ mid c q e, _, h =>
    match mid, c, q, e, h with
    | none, _, q, _, _ => False.elim (by cases eq_none_of_arrowWalk_none_right q)
    | .some _, .some _, q, e, h =>
      ArrowWalk.cons (dropAuxWalkAux q rfl) ⟨Option.some.inj h ▸ e.down⟩
    | .some _, none, _, _, h => nomatch h

private def dropAuxWalk {x y : V} (p : ArrowWalk (auxDigraph D).AdjHom (.some x) (.some y)) :
    ArrowWalk D.AdjHom x y :=
  dropAuxWalkAux p rfl

private lemma dropAuxWalk_liftAuxWalk {x y : V} (p : ArrowWalk D.AdjHom x y) :
    dropAuxWalk (liftAuxWalk p) = p := by
  rw [dropAuxWalk]
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change ArrowWalk.cons (dropAuxWalkAux (liftAuxWalk p) rfl) ⟨e.down⟩ = ArrowWalk.cons p e
    exact congrArg (fun r ↦ ArrowWalk.cons r _) ih

private lemma liftAuxWalk_dropAuxWalkAux {x : V} {b : Option V}
    (p : ArrowWalk (auxDigraph D).AdjHom (.some x) b) :
    ∀ {y : V} (h : b = .some y), liftAuxWalk (dropAuxWalkAux p h) = castWalk rfl h p := by
  induction p with
  | nil => intro y h; cases Option.some.inj h; rfl
  | @cons mid c q e ih =>
    intro y h
    rcases mid with _ | z
    · cases eq_none_of_arrowWalk_none_right q
    · rcases c with _ | w
      · cases h
      · cases Option.some.inj h
        exact congrArg (fun r ↦ ArrowWalk.cons r _) (ih rfl)

private lemma liftAuxWalk_dropAuxWalk {x y : V}
    (p : ArrowWalk (auxDigraph D).AdjHom (.some x) (.some y)) :
    liftAuxWalk (dropAuxWalk p) = p :=
  liftAuxWalk_dropAuxWalkAux p rfl

/-- Bijection between `D`-walks `x → y` and `auxDigraph D`-walks `some x → some y`. -/
def auxWalkEquiv (D : _root_.Digraph V) (x y : V) :
    ArrowWalk D.AdjHom x y ≃ ArrowWalk (auxDigraph D).AdjHom (.some x) (.some y) where
  toFun := liftAuxWalk
  invFun := dropAuxWalk
  left_inv := dropAuxWalk_liftAuxWalk
  right_inv := liftAuxWalk_dropAuxWalk

@[simp] theorem vertices_auxWalkEquiv {x y : V} (p : ArrowWalk D.AdjHom x y) :
    (auxWalkEquiv D x y p).vertices = p.vertices.map Option.some := by
  change (liftAuxWalk p).vertices = p.vertices.map Option.some
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change (ArrowWalk.cons (liftAuxWalk p)
      (⟨e.down⟩ : (auxDigraph D).AdjHom (.some b) (.some c))).vertices =
        (ArrowWalk.cons p e).vertices.map Option.some
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, List.map_concat, ih]

@[simp] theorem pathWeight_auxWalkEquiv {R : Type*} [Monoid R] (w : ∀ x y, D.AdjHom x y → R)
    {x y : V} (p : ArrowWalk D.AdjHom x y) :
    pathWeight (auxEdgeWeight w) (auxWalkEquiv D x y p) = pathWeight w p := by
  change pathWeight (auxEdgeWeight w) (liftAuxWalk p) = pathWeight w p
  induction p with
  | nil => simp [liftAuxWalk]
  | @cons b c p e ih =>
    change pathWeight (auxEdgeWeight w)
      ((liftAuxWalk p).cons (⟨e.down⟩ : (auxDigraph D).AdjHom (.some b) (.some c))) =
        pathWeight w (ArrowWalk.cons p e)
    rw [pathWeight_cons, pathWeight_cons, ih, auxEdgeWeight_some_some]; rfl

/-- Lifting walks to `auxDigraph D` preserves vertex-disjointness. -/
theorem areVertexDisjoint_auxWalkEquiv {x₁ y₁ x₂ y₂ : V}
    (p : ArrowWalk D.AdjHom x₁ y₁) (q : ArrowWalk D.AdjHom x₂ y₂) :
    AreVertexDisjoint (auxWalkEquiv D x₁ y₁ p) (auxWalkEquiv D x₂ y₂ q) ↔
      AreVertexDisjoint p q := by
  simp only [areVertexDisjoint_def, vertices_auxWalkEquiv, List.Disjoint]
  constructor
  · intro h z hzp hzq; exact h (List.mem_map_of_mem hzp) (List.mem_map_of_mem hzq)
  · intro h _ h1 h2
    obtain ⟨z₁, hz₁, rfl⟩ := List.mem_map.mp h1
    obtain ⟨z₂, hz₂, heq⟩ := List.mem_map.mp h2
    cases Option.some.inj heq; exact h hz₁ hz₂

/-- Heterogeneous congruence for `(auxWalkEquiv D _ _).symm`. -/
theorem heq_auxWalkEquiv_symm {x₁ y₁ x₂ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : ArrowWalk (auxDigraph D).AdjHom (.some x₁) (.some y₁))
    (q : ArrowWalk (auxDigraph D).AdjHom (.some x₂) (.some y₂)) (hpq : HEq p q) :
    HEq ((auxWalkEquiv D x₁ y₁).symm p) ((auxWalkEquiv D x₂ y₂).symm q) := by
  subst hx hy; cases eq_of_heq hpq; rfl

/-- Heterogeneous congruence for `auxWalkEquiv D`. -/
theorem heq_auxWalkEquiv {x₁ y₁ x₂ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : ArrowWalk D.AdjHom x₁ y₁) (q : ArrowWalk D.AdjHom x₂ y₂) (hpq : HEq p q) :
    HEq (auxWalkEquiv D x₁ y₁ p) (auxWalkEquiv D x₂ y₂ q) := by
  subst hx hy; cases eq_of_heq hpq; rfl

/-- Heterogeneous left-inverse cancellation across `castWalk` for `auxWalkEquiv`. -/
theorem heq_auxWalkEquiv_apply_symm {x y : V} {sx ty : Option V}
    (hs : sx = .some x) (ht : ty = .some y)
    (q : ArrowWalk (auxDigraph D).AdjHom sx ty) :
    HEq (auxWalkEquiv D x y ((auxWalkEquiv D x y).symm (castWalk hs ht q))) q := by
  subst hs ht; exact heq_of_eq ((auxWalkEquiv D x y).apply_symm_apply q)

/-- Heterogeneous right-inverse cancellation across `castWalk` for `auxWalkEquiv`. -/
theorem heq_auxWalkEquiv_symm_cast {x y : V} {sx ty : Option V}
    (hs : sx = .some x) (ht : ty = .some y)
    (q : ArrowWalk (auxDigraph D).AdjHom sx ty) (p : ArrowWalk D.AdjHom x y)
    (hq : HEq q (auxWalkEquiv D x y p)) :
    HEq ((auxWalkEquiv D x y).symm (castWalk hs ht q)) p := by
  subst hs ht; cases eq_of_heq hq; exact heq_of_eq ((auxWalkEquiv D x y).symm_apply_apply p)

/-- Any `none`-endpoint walk in `auxDigraph D` is vertex-disjoint from any `some`-endpoint walk. -/
theorem areVertexDisjoint_of_none_some {a b : Option V} {x y : V}
    (p : ArrowWalk (auxDigraph D).AdjHom a b) (ha : a = none ∨ b = none)
    (q : ArrowWalk (auxDigraph D).AdjHom (.some x) (.some y)) : AreVertexDisjoint p q := by
  rw [areVertexDisjoint_def]
  intro z hzp hzq
  have hzn := (vertices_arrowWalk_none p ha).2.2 z hzp
  rw [← (auxWalkEquiv D x y).apply_symm_apply q, vertices_auxWalkEquiv, List.mem_map] at hzq
  obtain ⟨_, _, hzs⟩ := hzq; exact absurd (hzs.trans hzn) (by simp)

/-- Vertex-disjointness transport between lifted and dropped `auxDigraph` walks. -/
theorem areVertexDisjoint_drop_lift {x₁ y₁ x₂ y₂ : V} {sx₁ ty₁ sx₂ ty₂ : Option V}
    (hs₁ : sx₁ = .some x₁) (ht₁ : ty₁ = .some y₁)
    (hs₂ : sx₂ = .some x₂) (ht₂ : ty₂ = .some y₂)
    (P : ArrowWalk (auxDigraph D).AdjHom sx₁ ty₁)
    (Q : ArrowWalk (auxDigraph D).AdjHom sx₂ ty₂) :
    AreVertexDisjoint ((auxWalkEquiv D x₁ y₁).symm (castWalk hs₁ ht₁ P))
      ((auxWalkEquiv D x₂ y₂).symm (castWalk hs₂ ht₂ Q)) ↔ AreVertexDisjoint P Q := by
  rw [← areVertexDisjoint_auxWalkEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]

/-- Acyclicity of `auxDigraph D` implies acyclicity of `D`. -/
theorem isAcyclic_of_auxDigraph_isAcyclic {D : _root_.Digraph V} (h : (auxDigraph D).IsAcyclic) :
    D.IsAcyclic := fun x hx ↦
  h (.some x) (hx.lift Option.some fun _ _ h' ↦ (auxDigraph_adj_some_some D _ _).mpr h')

@[simp] theorem totalPathWeight_auxDigraph_some_some [Finite V]
    (hacyc : @TauCeti.Quiver.IsAcyclic (Option V) ⟨(auxDigraph D).AdjHom⟩)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R) (x y : V) :
    totalPathWeight hacyc (auxEdgeWeight w) (.some x) (.some y) =
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp
        (isAcyclic_of_auxDigraph_isAcyclic
          (_root_.Digraph.isAcyclic_iff_quiverIsAcyclic.mpr hacyc))) w x y := by
  symm; rw [totalPathWeight_def, totalPathWeight_def]
  refine Finset.sum_bij (fun p _ ↦ auxWalkEquiv D x y p) (fun _ _ ↦ mem_arrowWalkFinset _ _)
    (fun _ _ _ _ h ↦ (auxWalkEquiv D x y).injective h)
    (fun q _ ↦ ⟨(auxWalkEquiv D x y).symm q, mem_arrowWalkFinset _ _,
      (auxWalkEquiv D x y).apply_symm_apply q⟩)
    (fun p _ ↦ (pathWeight_auxWalkEquiv w p).symm)

@[simp] theorem totalPathWeight_auxDigraph_none_some [Finite V]
    (hacyc : @TauCeti.Quiver.IsAcyclic (Option V) ⟨(auxDigraph D).AdjHom⟩)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R) (y : V) :
    totalPathWeight hacyc (auxEdgeWeight w) none (.some y) = 0 :=
  totalPathWeight_eq_zero_of_isEmpty _ _ ⟨fun p ↦ by cases eq_none_of_arrowWalk_none_left p⟩

@[simp] theorem totalPathWeight_auxDigraph_some_none [Finite V]
    (hacyc : @TauCeti.Quiver.IsAcyclic (Option V) ⟨(auxDigraph D).AdjHom⟩)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R) (x : V) :
    totalPathWeight hacyc (auxEdgeWeight w) (.some x) none = 0 :=
  totalPathWeight_eq_zero_of_isEmpty _ _ ⟨fun p ↦ by cases eq_none_of_arrowWalk_none_right p⟩

/-- The total path weight in `auxDigraph D` from `none` to `none` is `1`. -/
theorem totalPathWeight_auxDigraph_none_none [Finite V]
    (hacyc : @TauCeti.Quiver.IsAcyclic (Option V) ⟨(auxDigraph D).AdjHom⟩)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R) :
    totalPathWeight hacyc (auxEdgeWeight w) none none = 1 :=
  totalPathWeight_self _ _ none

end WalksAndWeights

end AuxDigraph

/-! ### 3. `u`-Side `snoc` and `v`-Side `cons` Augmentation Maps and Border Identities -/

section AugmentationMaps

variable {V : Type*} {r s p q : ℕ}

/-- Augmented source tuple `Fin.snoc (Option.some ∘ u) none` appending `u* = none`. -/
@[expose] def uAugU (u : Fin r → V) : Fin (r + 1) → Option V := Fin.snoc (Option.some ∘ u) none

theorem uAugU_def (u : Fin r → V) : uAugU u = Fin.snoc (Option.some ∘ u) none := rfl

/-- Augmented target interval `Fin.snoc (Option.some ∘ I) none` appending `none`. -/
@[expose] def uAugI (I : Fin p → V) : Fin (p + 1) → Option V := Fin.snoc (Option.some ∘ I) none

theorem uAugI_def (I : Fin p → V) : uAugI I = Fin.snoc (Option.some ∘ I) none := rfl

/-- Augmented target tuple `Fin.cons none (Option.some ∘ v)` prepending `v* = none`. -/
@[expose] def vAugV (v : Fin s → V) : Fin (s + 1) → Option V := Fin.cons none (Option.some ∘ v)

theorem vAugV_def (v : Fin s → V) : vAugV v = Fin.cons none (Option.some ∘ v) := rfl

/-- Augmented source interval `Fin.cons none (Option.some ∘ J)` prepending `none`. -/
@[expose] def vAugJ (J : Fin q → V) : Fin (q + 1) → Option V := Fin.cons none (Option.some ∘ J)

theorem vAugJ_def (J : Fin q → V) : vAugJ J = Fin.cons none (Option.some ∘ J) := rfl

@[simp] theorem uAugU_castSucc (u : Fin r → V) (i : Fin r) :
    uAugU u i.castSucc = .some (u i) := Fin.snoc_castSucc ..

@[simp] theorem uAugU_last (u : Fin r → V) : uAugU u (Fin.last r) = none := Fin.snoc_last ..

@[simp] theorem uAugI_castSucc (I : Fin p → V) (a : Fin p) :
    uAugI I a.castSucc = .some (I a) := Fin.snoc_castSucc ..

@[simp] theorem uAugI_last (I : Fin p → V) : uAugI I (Fin.last p) = none := Fin.snoc_last ..

@[simp] theorem vAugV_zero (v : Fin s → V) : vAugV v 0 = none := Fin.cons_zero ..

@[simp] theorem vAugV_succ (v : Fin s → V) (j : Fin s) :
    vAugV v j.succ = .some (v j) := Fin.cons_succ ..

@[simp] theorem vAugJ_zero (J : Fin q → V) : vAugJ J 0 = none := Fin.cons_zero ..

@[simp] theorem vAugJ_succ (J : Fin q → V) (b : Fin q) :
    vAugJ J b.succ = .some (J b) := Fin.cons_succ ..

section BorderGFs

variable [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
  {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)

@[simp] theorem intervalPathGF2_uAug_some_some (I : Fin p → V) (x₁ x₂ : V) :
    intervalPathGF2 (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (uAugI I) (.some x₁) (.some x₂) =
      intervalPathGF2 hD w I x₁ x₂ := by
  rw [intervalPathGF2_def, intervalPathGF2_def, Fin.sum_univ_castSucc]
  simp only [uAugI_last, totalPathWeight_auxDigraph_some_none, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.sum_univ_castSucc]; simp [ordSign_def]

@[simp] theorem intervalPathGF2_uAug_some_none (I : Fin p → V) (x : V) :
    intervalPathGF2 (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (uAugI I) (.some x) none =
      intervalPathGF1 hD w I x := by
  rw [intervalPathGF2_def, intervalPathGF1_def, Fin.sum_univ_castSucc]
  simp only [uAugI_castSucc, totalPathWeight_auxDigraph_some_some, uAugI_last,
    totalPathWeight_auxDigraph_some_none, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp [ordSign_of_lt (Fin.castSucc_lt_last a)]

@[simp] theorem intervalPathGF2_uAug_none_some (I : Fin p → V) (x : V) :
    intervalPathGF2 (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (uAugI I) none (.some x) =
      -intervalPathGF1 hD w I x := by
  rw [intervalPathGF2_swap, intervalPathGF2_uAug_some_none]

@[simp] theorem revIntervalPathGF2_some (J : Fin q → V) (y₁ y₂ : V) :
    revIntervalPathGF2 (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (Option.some ∘ J)
        (.some y₁) (.some y₂) =
      revIntervalPathGF2 hD w J y₁ y₂ := by
  rw [revIntervalPathGF2_def, revIntervalPathGF2_def]; simp

@[simp] theorem intervalPathGF2_some (I : Fin p → V) (x₁ x₂ : V) :
    intervalPathGF2 (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (Option.some ∘ I)
        (.some x₁) (.some x₂) =
      intervalPathGF2 hD w I x₁ x₂ := by
  rw [intervalPathGF2_def, intervalPathGF2_def]; simp

@[simp] theorem revIntervalPathGF2_vAug_some_some (J : Fin q → V) (y₁ y₂ : V) :
    revIntervalPathGF2 (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (vAugJ J)
        (.some y₁) (.some y₂) =
      revIntervalPathGF2 hD w J y₁ y₂ := by
  rw [revIntervalPathGF2_def, revIntervalPathGF2_def, Fin.sum_univ_succ]
  simp only [vAugJ_zero, totalPathWeight_auxDigraph_none_some, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.sum_univ_succ]; simp [ordSign_def]

@[simp] theorem revIntervalPathGF2_vAug_some_none (J : Fin q → V) (y : V) :
    revIntervalPathGF2 (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (vAugJ J) (.some y) none =
      revIntervalPathGF1 hD w J y := by
  rw [revIntervalPathGF2_def, revIntervalPathGF1_def, Fin.sum_univ_succ]
  simp only [vAugJ_zero, totalPathWeight_auxDigraph_none_none, mul_one]
  rw [Fin.sum_univ_succ]
  simp only [vAugJ_zero, totalPathWeight_auxDigraph_none_some, mul_zero, ordSign_self,
    Int.cast_zero, zero_add]
  simp [ordSign_of_lt (Fin.succ_pos _)]

@[simp] theorem revIntervalPathGF2_vAug_none_some (J : Fin q → V) (y : V) :
    revIntervalPathGF2 (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (vAugJ J) none (.some y) =
      -revIntervalPathGF1 hD w J y := by
  rw [revIntervalPathGF2_swap, revIntervalPathGF2_vAug_some_none]

end BorderGFs

end AugmentationMaps

end PathPfaffians
end Papers.arxiv_2404_00281
