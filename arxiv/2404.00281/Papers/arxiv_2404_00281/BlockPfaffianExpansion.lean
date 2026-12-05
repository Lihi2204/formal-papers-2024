/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.BlockPathInvolution

/-!
# Pfaffian Expansion of the Multi-Block Matrix over Paired Path Families

Formalizes Step 1 of the proof of Theorem `\label{pf2}` (Section 5,
`stembridge_Mar29.tex`, lines 1035–1056) of Zong-Jun Yao and
Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and applications into
skew-orthogonal polynomials* (`arXiv:2404.00281`):

* `pfaffian_blockPfaffianMatrix_eq_sum_pairedPathFamily`: expresses
  `(isAlternating_blockPfaffianMatrix hD w u v I J heven).pfaffian` as the signed weight sum
  `∑ cfg : PairedPathFamily D u v I J heven, (cfg.sign : R) * cfg.weight w`.

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

section BlockPfaffianExpansion

variable {V : Type*} {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}
  {D : _root_.Digraph V} {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
  {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}
  {M : ℕ} {heven : ∑ k, r k + ∑ l, s l = 2 * M}

private def ArcChoice (r p : Fin m → ℕ) (s q : Fin n → ℕ) :
    SrcIdx r ⊕ TgtIdx s → SrcIdx r ⊕ TgtIdx s → Type
  | .inl a₁, .inl a₂ => Fin (p a₁.1) × Fin (p a₂.1)
  | .inr c₁, .inr c₂ => Fin (q c₁.1) × Fin (q c₂.1)
  | _, _ => Unit

private instance instFintypeArcChoice (x y : SrcIdx r ⊕ TgtIdx s) :
    Fintype (ArcChoice r p s q x y) := by
  cases x <;> cases y <;> dsimp only [ArcChoice] <;> infer_instance

private def pairOfArcInl (r p : Fin m → ℕ) (s q : Fin n → ℕ) {a₁ a₂ : SrcIdx r}
    {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inl a₁) (hy : y = .inl a₂)
    (ch : ArcChoice r p s q x y) : Fin (p a₁.1) × Fin (p a₂.1) := by
  subst hx; subst hy; exact ch

private def arcOfPairInl (r p : Fin m → ℕ) (s q : Fin n → ℕ) {a₁ a₂ : SrcIdx r}
    {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inl a₁) (hy : y = .inl a₂)
    (c : Fin (p a₁.1) × Fin (p a₂.1)) : ArcChoice r p s q x y := by
  subst hx; subst hy; exact c

private lemma pairOfArcInl_arcOfPairInl (r p : Fin m → ℕ) (s q : Fin n → ℕ) {a₁ a₂ : SrcIdx r}
    {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inl a₁) (hy : y = .inl a₂)
    (c : Fin (p a₁.1) × Fin (p a₂.1)) :
    pairOfArcInl r p s q hx hy (arcOfPairInl r p s q hx hy c) = c := by
  subst hx; subst hy; rfl

private lemma arcOfPairInl_pairOfArcInl (r p : Fin m → ℕ) (s q : Fin n → ℕ) {a₁ a₂ : SrcIdx r}
    {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inl a₁) (hy : y = .inl a₂)
    (ch : ArcChoice r p s q x y) :
    arcOfPairInl r p s q hx hy (pairOfArcInl r p s q hx hy ch) = ch := by
  subst hx; subst hy; rfl

private def pairOfArcInr (r p : Fin m → ℕ) (s q : Fin n → ℕ) {c₁ c₂ : TgtIdx s}
    {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inr c₁) (hy : y = .inr c₂)
    (ch : ArcChoice r p s q x y) : Fin (q c₁.1) × Fin (q c₂.1) := by
  subst hx; subst hy; exact ch

private def arcOfPairInr (r p : Fin m → ℕ) (s q : Fin n → ℕ) {c₁ c₂ : TgtIdx s}
    {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inr c₁) (hy : y = .inr c₂)
    (c : Fin (q c₁.1) × Fin (q c₂.1)) : ArcChoice r p s q x y := by
  subst hx; subst hy; exact c

private lemma pairOfArcInr_arcOfPairInr (r p : Fin m → ℕ) (s q : Fin n → ℕ) {c₁ c₂ : TgtIdx s}
    {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inr c₁) (hy : y = .inr c₂)
    (c : Fin (q c₁.1) × Fin (q c₂.1)) :
    pairOfArcInr r p s q hx hy (arcOfPairInr r p s q hx hy c) = c := by
  subst hx; subst hy; rfl

private lemma arcOfPairInr_pairOfArcInr (r p : Fin m → ℕ) (s q : Fin n → ℕ) {c₁ c₂ : TgtIdx s}
    {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inr c₁) (hy : y = .inr c₂)
    (ch : ArcChoice r p s q x y) :
    arcOfPairInr r p s q hx hy (pairOfArcInr r p s q hx hy ch) = ch := by
  subst hx; subst hy; rfl

private noncomputable def arcEntryTerm [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
    (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V) :
    (x y : SrcIdx r ⊕ TgtIdx s) → ArcChoice r p s q x y → R
  | .inl a₁, .inl a₂, (α₁, α₂) =>
    if h : a₁.1 = a₂.1 then
      (ordSign α₁ (h ▸ α₂) : R) *
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u a₁.1 a₁.2) (I a₁.1 α₁) *
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u a₂.1 a₂.2) (I a₂.1 α₂)
    else 0
  | .inl a, .inr c, _ =>
    totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u a.1 a.2) (v c.1 c.2)
  | .inr c, .inl a, _ =>
    -totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u a.1 a.2) (v c.1 c.2)
  | .inr c₁, .inr c₂, (β₁, β₂) =>
    if h : c₁.1 = c₂.1 then
      (ordSign (h ▸ β₂) β₁ : R) *
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J c₁.1 β₁) (v c₁.1 c₁.2) *
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J c₂.1 β₂) (v c₂.1 c₂.2)
    else 0

private lemma arcEntryTerm_congr [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {x₁ x₂ y₁ y₂ : SrcIdx r ⊕ TgtIdx s}
    (hx : x₁ = x₂) (hy : y₁ = y₂) {c₁ : ArcChoice r p s q x₁ y₁}
    {c₂ : ArcChoice r p s q x₂ y₂} (hc : HEq c₁ c₂) :
    arcEntryTerm hD w u v I J x₁ y₁ c₁ = arcEntryTerm hD w u v I J x₂ y₂ c₂ := by
  subst hx; subst hy; cases eq_of_heq hc; rfl

private lemma arcEntryTerm_arcOfPairInl [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
    (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V)
    {a₁ a₂ : SrcIdx r} {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inl a₁) (hy : y = .inl a₂)
    (c : Fin (p a₁.1) × Fin (p a₂.1)) :
    arcEntryTerm hD w u v I J x y (arcOfPairInl r p s q hx hy c) =
      if h : a₁.1 = a₂.1 then
        (ordSign c.1 (h ▸ c.2) : R) *
          totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u a₁.1 a₁.2) (I a₁.1 c.1) *
          totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u a₂.1 a₂.2) (I a₂.1 c.2)
      else 0 := by
  subst hx; subst hy; rfl

private lemma arcEntryTerm_arcOfPairInr [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
    (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V)
    {c₁ c₂ : TgtIdx s} {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inr c₁) (hy : y = .inr c₂)
    (c : Fin (q c₁.1) × Fin (q c₂.1)) :
    arcEntryTerm hD w u v I J x y (arcOfPairInr r p s q hx hy c) =
      if h : c₁.1 = c₂.1 then
        (ordSign (h ▸ c.2) c.1 : R) *
          totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J c₁.1 c.1) (v c₁.1 c₁.2) *
          totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J c₂.1 c.2) (v c₂.1 c₂.2)
      else 0 := by
  subst hx; subst hy; rfl

private lemma sum_arcChoice_eq_blockPfaffian [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (x y : SrcIdx r ⊕ TgtIdx s) :
    (∑ ch : ArcChoice r p s q x y, arcEntryTerm hD w u v I J x y ch) =
      blockPfaffianMatrix hD w u v I J heven
        (pfaffianIdxEquiv r s heven x) (pfaffianIdxEquiv r s heven y) := by
  rcases x with ⟨k₁, i₁⟩ | ⟨l₁, j₁⟩ <;> rcases y with ⟨k₂, i₂⟩ | ⟨l₂, j₂⟩
  · by_cases h : k₁ = k₂
    · subst h
      let eqv : Fin (p k₁) × Fin (p k₁) ≃
          ArcChoice r p s q (.inl ⟨k₁, i₁⟩) (.inl ⟨k₁, i₂⟩) :=
        { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, blockPfaffianMatrix_inl_inl,
        dite_eq_left rfl, intervalPathGF2_def]
      exact Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ by
        change arcEntryTerm hD w u v I J (.inl ⟨k₁, i₁⟩) (.inl ⟨k₁, i₂⟩) (α₁, α₂) = _
        dsimp only [arcEntryTerm]; exact dite_eq_left rfl
    · rw [blockPfaffianMatrix_inl_inl, dite_eq_right h]
      refine Finset.sum_eq_zero fun ch _ ↦ ?_
      rcases ch with ⟨α₁, α₂⟩
      dsimp only [arcEntryTerm]
      exact dite_eq_right h
  · simp [ArcChoice, arcEntryTerm]
  · simp [ArcChoice, arcEntryTerm]
  · by_cases h : l₁ = l₂
    · subst h
      let eqv : Fin (q l₁) × Fin (q l₁) ≃
          ArcChoice r p s q (.inr ⟨l₁, j₁⟩) (.inr ⟨l₁, j₂⟩) :=
        { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_comm,
        blockPfaffianMatrix_inr_inr, dite_eq_left rfl, revIntervalPathGF2_def]
      exact Finset.sum_congr rfl fun β₂ _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ by
        change arcEntryTerm hD w u v I J (.inr ⟨l₁, j₁⟩) (.inr ⟨l₁, j₂⟩) (β₁, β₂) = _
        dsimp only [arcEntryTerm]; rw [dite_eq_left rfl]; ring
    · rw [blockPfaffianMatrix_inr_inr, dite_eq_right h]
      refine Finset.sum_eq_zero fun ch _ ↦ ?_
      rcases ch with ⟨β₁, β₂⟩
      dsimp only [arcEntryTerm]
      exact dite_eq_right h

private def LabelFiber (r p : Fin m → ℕ) (s q : Fin n → ℕ)
    (heven : ∑ k, r k + ∑ l, s l = 2 * M) (π : Matrix.OneFactor M) : Type :=
  { lbl : (∀ a : SrcIdx r, Fin (p a.1) ⊕ TgtIdx s) × (∀ c : TgtIdx s, Fin (q c.1) ⊕ SrcIdx r) //
    (∀ a c, lbl.1 a = .inr c ↔ uvPaired r s heven π a c) ∧
    (∀ c a, lbl.2 c = .inr a ↔ uvPaired r s heven π a c) }

private noncomputable instance instFintypeLabelFiber (π : Matrix.OneFactor M) :
    Fintype (LabelFiber r p s q heven π) := by
  classical exact Subtype.fintype _

private def getULabelAux (π : Matrix.OneFactor M)
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    (a : SrcIdx r) :
    (z : SrcIdx r ⊕ TgtIdx s) →
    (pfaffianIdxEquiv r s heven).symm (π (pfaffianIdxEquiv r s heven (.inl a))) = z →
    Fin (p a.1) ⊕ TgtIdx s
  | .inr c, _ => .inr c
  | .inl a', hz =>
    let e := pfaffianIdxEquiv r s heven
    have hπe : π (e (.inl a)) = e (.inl a') := e.symm_apply_eq.mp hz
    if hlt : e (.inl a) < e (.inl a') then
      let arc : π.arcSet := ⟨(e (.inl a), e (.inl a')),
        Matrix.OneFactor.mem_arcSet.mpr ⟨hlt, hπe⟩⟩
      .inl (pairOfArcInl r p s q (e.symm_apply_apply (.inl a)) (e.symm_apply_apply (.inl a'))
        (ch arc)).1
    else
      let hgt : e (.inl a') < e (.inl a) := lt_of_le_of_ne (not_lt.mp hlt)
        (fun heq ↦ π.apply_ne (e (.inl a)) (hπe.trans heq))
      let arc : π.arcSet := ⟨(e (.inl a'), e (.inl a)),
        Matrix.OneFactor.mem_arcSet.mpr ⟨hgt, π.apply_eq_iff.mp hπe⟩⟩
      .inl (pairOfArcInl r p s q (e.symm_apply_apply (.inl a')) (e.symm_apply_apply (.inl a))
        (ch arc)).2

private lemma getULabelAux_congr (π : Matrix.OneFactor M)
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    (a : SrcIdx r) {z z' : SrcIdx r ⊕ TgtIdx s} (hzz : z = z')
    (hz : (pfaffianIdxEquiv r s heven).symm (π (pfaffianIdxEquiv r s heven (.inl a))) = z)
    (hz' : (pfaffianIdxEquiv r s heven).symm (π (pfaffianIdxEquiv r s heven (.inl a))) = z') :
    getULabelAux π ch a z hz = getULabelAux π ch a z' hz' := by
  subst hzz; rfl

private def getULabel (π : Matrix.OneFactor M)
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    (a : SrcIdx r) : Fin (p a.1) ⊕ TgtIdx s :=
  getULabelAux π ch a
    ((pfaffianIdxEquiv r s heven).symm (π (pfaffianIdxEquiv r s heven (.inl a)))) rfl

private lemma getULabel_eq_inr {π : Matrix.OneFactor M}
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    {a : SrcIdx r} {c : TgtIdx s} (h : uvPaired r s heven π a c) :
    getULabel π ch a = .inr c := by
  let e := pfaffianIdxEquiv r s heven
  have hz : e.symm (π (e (.inl a))) = .inr c := by rw [uvPaired_iff.mp h, e.symm_apply_apply]
  exact getULabelAux_congr π ch a hz rfl hz

private lemma getULabel_eq_inl_of_lt {π : Matrix.OneFactor M}
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    {a a' : SrcIdx r} (h : π (pfaffianIdxEquiv r s heven (.inl a)) =
      pfaffianIdxEquiv r s heven (.inl a'))
    (hlt : pfaffianIdxEquiv r s heven (.inl a) < pfaffianIdxEquiv r s heven (.inl a')) :
    getULabel π ch a =
      .inl (pairOfArcInl r p s q ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inl a))
        ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inl a'))
        (ch ⟨(pfaffianIdxEquiv r s heven (.inl a), pfaffianIdxEquiv r s heven (.inl a')),
          Matrix.OneFactor.mem_arcSet.mpr ⟨hlt, h⟩⟩)).1 := by
  let e := pfaffianIdxEquiv r s heven
  have hz : e.symm (π (e (.inl a))) = .inl a' := by rw [h, e.symm_apply_apply]
  rw [getULabel, getULabelAux_congr π ch a hz rfl hz, getULabelAux, dite_eq_left hlt]

private lemma getULabel_eq_inl_of_gt {π : Matrix.OneFactor M}
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    {a a' : SrcIdx r} (h : π (pfaffianIdxEquiv r s heven (.inl a)) =
      pfaffianIdxEquiv r s heven (.inl a'))
    (hgt : pfaffianIdxEquiv r s heven (.inl a') < pfaffianIdxEquiv r s heven (.inl a)) :
    getULabel π ch a =
      .inl (pairOfArcInl r p s q ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inl a'))
        ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inl a))
        (ch ⟨(pfaffianIdxEquiv r s heven (.inl a'), pfaffianIdxEquiv r s heven (.inl a)),
          Matrix.OneFactor.mem_arcSet.mpr ⟨hgt, π.apply_eq_iff.mp h⟩⟩)).2 := by
  let e := pfaffianIdxEquiv r s heven
  have hz : e.symm (π (e (.inl a))) = .inl a' := by rw [h, e.symm_apply_apply]
  rw [getULabel, getULabelAux_congr π ch a hz rfl hz, getULabelAux,
    dite_eq_right (not_lt_of_gt hgt)]

private def getVLabelAux (π : Matrix.OneFactor M)
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    (c : TgtIdx s) :
    (z : SrcIdx r ⊕ TgtIdx s) →
    (pfaffianIdxEquiv r s heven).symm (π (pfaffianIdxEquiv r s heven (.inr c))) = z →
    Fin (q c.1) ⊕ SrcIdx r
  | .inl a, _ => .inr a
  | .inr c', hz =>
    let e := pfaffianIdxEquiv r s heven
    have hπe : π (e (.inr c)) = e (.inr c') := e.symm_apply_eq.mp hz
    if hlt : e (.inr c) < e (.inr c') then
      let arc : π.arcSet := ⟨(e (.inr c), e (.inr c')),
        Matrix.OneFactor.mem_arcSet.mpr ⟨hlt, hπe⟩⟩
      .inl (pairOfArcInr r p s q (e.symm_apply_apply (.inr c)) (e.symm_apply_apply (.inr c'))
        (ch arc)).1
    else
      let hgt : e (.inr c') < e (.inr c) := lt_of_le_of_ne (not_lt.mp hlt)
        (fun heq ↦ π.apply_ne (e (.inr c)) (hπe.trans heq))
      let arc : π.arcSet := ⟨(e (.inr c'), e (.inr c)),
        Matrix.OneFactor.mem_arcSet.mpr ⟨hgt, π.apply_eq_iff.mp hπe⟩⟩
      .inl (pairOfArcInr r p s q (e.symm_apply_apply (.inr c')) (e.symm_apply_apply (.inr c))
        (ch arc)).2

private lemma getVLabelAux_congr (π : Matrix.OneFactor M)
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    (c : TgtIdx s) {z z' : SrcIdx r ⊕ TgtIdx s} (hzz : z = z')
    (hz : (pfaffianIdxEquiv r s heven).symm (π (pfaffianIdxEquiv r s heven (.inr c))) = z)
    (hz' : (pfaffianIdxEquiv r s heven).symm (π (pfaffianIdxEquiv r s heven (.inr c))) = z') :
    getVLabelAux π ch c z hz = getVLabelAux π ch c z' hz' := by
  subst hzz; rfl

private def getVLabel (π : Matrix.OneFactor M)
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    (c : TgtIdx s) : Fin (q c.1) ⊕ SrcIdx r :=
  getVLabelAux π ch c
    ((pfaffianIdxEquiv r s heven).symm (π (pfaffianIdxEquiv r s heven (.inr c)))) rfl

private lemma getVLabel_eq_inr {π : Matrix.OneFactor M}
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    {c : TgtIdx s} {a : SrcIdx r} (h : uvPaired r s heven π a c) :
    getVLabel π ch c = .inr a := by
  let e := pfaffianIdxEquiv r s heven
  have hz : e.symm (π (e (.inr c))) = .inl a := by
    rw [π.apply_eq_iff.mp (uvPaired_iff.mp h), e.symm_apply_apply]
  exact getVLabelAux_congr π ch c hz rfl hz

private lemma getVLabel_eq_inl_of_lt {π : Matrix.OneFactor M}
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    {c c' : TgtIdx s} (h : π (pfaffianIdxEquiv r s heven (.inr c)) =
      pfaffianIdxEquiv r s heven (.inr c'))
    (hlt : pfaffianIdxEquiv r s heven (.inr c) < pfaffianIdxEquiv r s heven (.inr c')) :
    getVLabel π ch c =
      .inl (pairOfArcInr r p s q ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inr c))
        ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inr c'))
        (ch ⟨(pfaffianIdxEquiv r s heven (.inr c), pfaffianIdxEquiv r s heven (.inr c')),
          Matrix.OneFactor.mem_arcSet.mpr ⟨hlt, h⟩⟩)).1 := by
  let e := pfaffianIdxEquiv r s heven
  have hz : e.symm (π (e (.inr c))) = .inr c' := by rw [h, e.symm_apply_apply]
  rw [getVLabel, getVLabelAux_congr π ch c hz rfl hz, getVLabelAux, dite_eq_left hlt]

private lemma getVLabel_eq_inl_of_gt {π : Matrix.OneFactor M}
    (ch : ∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2))
    {c c' : TgtIdx s} (h : π (pfaffianIdxEquiv r s heven (.inr c)) =
      pfaffianIdxEquiv r s heven (.inr c'))
    (hgt : pfaffianIdxEquiv r s heven (.inr c') < pfaffianIdxEquiv r s heven (.inr c)) :
    getVLabel π ch c =
      .inl (pairOfArcInr r p s q ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inr c'))
        ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inr c))
        (ch ⟨(pfaffianIdxEquiv r s heven (.inr c'), pfaffianIdxEquiv r s heven (.inr c)),
          Matrix.OneFactor.mem_arcSet.mpr ⟨hgt, π.apply_eq_iff.mp h⟩⟩)).2 := by
  let e := pfaffianIdxEquiv r s heven
  have hz : e.symm (π (e (.inr c))) = .inr c' := by rw [h, e.symm_apply_apply]
  rw [getVLabel, getVLabelAux_congr π ch c hz rfl hz, getVLabelAux,
    dite_eq_right (not_lt_of_gt hgt)]

private def extractInl {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π)
    (a : SrcIdx r) (h : ¬ (lbl.1.1 a).isRight) : Fin (p a.1) :=
  match hu : lbl.1.1 a with
  | .inl α => α
  | .inr _ => False.elim (h (by simp [hu]))

private lemma extractInl_eq_of_inl {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π)
    {a : SrcIdx r} {α : Fin (p a.1)} (ha : lbl.1.1 a = .inl α)
    (h : ¬ (lbl.1.1 a).isRight) : extractInl lbl a h = α := by
  unfold extractInl
  split
  · rename_i α' h'; rw [ha] at h'; exact (Sum.inl.inj h').symm
  · rename_i h'; rw [ha] at h'; cases h'

private def extractInr {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π)
    (c : TgtIdx s) (h : ¬ (lbl.1.2 c).isRight) : Fin (q c.1) :=
  match hv : lbl.1.2 c with
  | .inl β => β
  | .inr _ => False.elim (h (by simp [hv]))

private lemma extractInr_eq_of_inl {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π)
    {c : TgtIdx s} {β : Fin (q c.1)} (hc : lbl.1.2 c = .inl β)
    (h : ¬ (lbl.1.2 c).isRight) : extractInr lbl c h = β := by
  unfold extractInr
  split
  · rename_i β' h'; rw [hc] at h'; exact (Sum.inl.inj h').symm
  · rename_i h'; rw [hc] at h'; cases h'

private def putArcLabelAt (π : Matrix.OneFactor M) (lbl : LabelFiber r p s q heven π) :
    (x y : SrcIdx r ⊕ TgtIdx s) →
    (pfaffianIdxEquiv r s heven x, pfaffianIdxEquiv r s heven y) ∈ π.arcSet →
    ArcChoice r p s q x y
  | .inl a₁, .inl a₂, harc =>
    let e := pfaffianIdxEquiv r s heven
    have hπ1 : π (e (.inl a₁)) = e (.inl a₂) := (Matrix.OneFactor.mem_arcSet.mp harc).2
    have hne1 : ¬ (lbl.1.1 a₁).isRight := fun hr ↦ by
      rcases hU : lbl.1.1 a₁ with _ | c
      · simp [hU] at hr
      · exact Sum.inl_ne_inr
          (e.injective (hπ1.symm.trans (uvPaired_iff.mp ((lbl.2.1 a₁ c).mp hU))))
    have hne2 : ¬ (lbl.1.1 a₂).isRight := fun hr ↦ by
      rcases hU : lbl.1.1 a₂ with _ | c
      · simp [hU] at hr
      · exact Sum.inl_ne_inr (e.injective
          ((π.apply_eq_iff.mp hπ1).symm.trans (uvPaired_iff.mp ((lbl.2.1 a₂ c).mp hU))))
    (extractInl lbl a₁ hne1, extractInl lbl a₂ hne2)
  | .inl _, .inr _, _ => ()
  | .inr c, .inl a, harc =>
    False.elim (not_pfaffianIdxEquiv_inr_lt_inl r s heven c a
      (Matrix.OneFactor.mem_arcSet.mp harc).1)
  | .inr c₁, .inr c₂, harc =>
    let e := pfaffianIdxEquiv r s heven
    have hπ1 : π (e (.inr c₁)) = e (.inr c₂) := (Matrix.OneFactor.mem_arcSet.mp harc).2
    have hne1 : ¬ (lbl.1.2 c₁).isRight := fun hr ↦ by
      rcases hV : lbl.1.2 c₁ with _ | a
      · simp [hV] at hr
      · exact Sum.inr_ne_inl (e.injective
          (hπ1.symm.trans (π.apply_eq_iff.mp (uvPaired_iff.mp ((lbl.2.2 c₁ a).mp hV)))))
    have hne2 : ¬ (lbl.1.2 c₂).isRight := fun hr ↦ by
      rcases hV : lbl.1.2 c₂ with _ | a
      · simp [hV] at hr
      · exact Sum.inr_ne_inl (e.injective ((π.apply_eq_iff.mp hπ1).symm.trans
          (π.apply_eq_iff.mp (uvPaired_iff.mp ((lbl.2.2 c₂ a).mp hV)))))
    (extractInr lbl c₁ hne1, extractInr lbl c₂ hne2)

private lemma putArcLabelAt_heq (π : Matrix.OneFactor M) (lbl : LabelFiber r p s q heven π)
    {x x' y y' : SrcIdx r ⊕ TgtIdx s} (hx : x = x') (hy : y = y')
    (harc : (pfaffianIdxEquiv r s heven x, pfaffianIdxEquiv r s heven y) ∈ π.arcSet)
    (harc' : (pfaffianIdxEquiv r s heven x', pfaffianIdxEquiv r s heven y') ∈ π.arcSet) :
    HEq (putArcLabelAt π lbl x y harc) (putArcLabelAt π lbl x' y' harc') := by
  subst hx; subst hy; rfl

private def putArcLabel (π : Matrix.OneFactor M) (lbl : LabelFiber r p s q heven π)
    (arc : π.arcSet) :
    ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
      ((pfaffianIdxEquiv r s heven).symm arc.1.2) :=
  putArcLabelAt π lbl ((pfaffianIdxEquiv r s heven).symm arc.1.1)
    ((pfaffianIdxEquiv r s heven).symm arc.1.2) (by
      rw [(pfaffianIdxEquiv r s heven).apply_symm_apply,
        (pfaffianIdxEquiv r s heven).apply_symm_apply]
      exact arc.2)

private lemma heq_arcOfPairInl {a₁ a₂ : SrcIdx r} {x y : SrcIdx r ⊕ TgtIdx s}
    (hx : x = .inl a₁) (hy : y = .inl a₂) (c : Fin (p a₁.1) × Fin (p a₂.1)) :
    HEq c (arcOfPairInl r p s q hx hy c) := by
  subst hx; subst hy; rfl

private lemma heq_arcOfPairInr {c₁ c₂ : TgtIdx s} {x y : SrcIdx r ⊕ TgtIdx s}
    (hx : x = .inr c₁) (hy : y = .inr c₂) (c : Fin (q c₁.1) × Fin (q c₂.1)) :
    HEq c (arcOfPairInr r p s q hx hy c) := by
  subst hx; subst hy; rfl

private lemma subsingleton_arcChoice_inl_inr {a : SrcIdx r} {c : TgtIdx s}
    {x y : SrcIdx r ⊕ TgtIdx s} (hx : x = .inl a) (hy : y = .inr c) :
    Subsingleton (ArcChoice r p s q x y) := by
  subst hx; subst hy; dsimp only [ArcChoice]; infer_instance

private lemma putArcLabel_inl_inl {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π)
    {a₁ a₂ : SrcIdx r} (harc : (pfaffianIdxEquiv r s heven (.inl a₁),
      pfaffianIdxEquiv r s heven (.inl a₂)) ∈ π.arcSet)
    {α₁ : Fin (p a₁.1)} {α₂ : Fin (p a₂.1)} (h1 : lbl.1.1 a₁ = .inl α₁)
    (h2 : lbl.1.1 a₂ = .inl α₂) :
    putArcLabel π lbl ⟨_, harc⟩ =
      arcOfPairInl r p s q ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inl a₁))
        ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inl a₂)) (α₁, α₂) := by
  let e := pfaffianIdxEquiv r s heven
  have h1' : ∀ h, extractInl lbl a₁ h = α₁ := fun h ↦ extractInl_eq_of_inl lbl h1 h
  have h2' : ∀ h, extractInl lbl a₂ h = α₂ := fun h ↦ extractInl_eq_of_inl lbl h2 h
  dsimp only [putArcLabel]
  refine eq_of_heq ((putArcLabelAt_heq π lbl (e.symm_apply_apply (.inl a₁))
    (e.symm_apply_apply (.inl a₂)) _ harc).trans ?_)
  dsimp only [putArcLabelAt]; rw [h1', h2']
  exact heq_arcOfPairInl _ _ _

private lemma putArcLabel_inr_inr {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π)
    {c₁ c₂ : TgtIdx s} (harc : (pfaffianIdxEquiv r s heven (.inr c₁),
      pfaffianIdxEquiv r s heven (.inr c₂)) ∈ π.arcSet)
    {β₁ : Fin (q c₁.1)} {β₂ : Fin (q c₂.1)} (h1 : lbl.1.2 c₁ = .inl β₁)
    (h2 : lbl.1.2 c₂ = .inl β₂) :
    putArcLabel π lbl ⟨_, harc⟩ =
      arcOfPairInr r p s q ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inr c₁))
        ((pfaffianIdxEquiv r s heven).symm_apply_apply (.inr c₂)) (β₁, β₂) := by
  let e := pfaffianIdxEquiv r s heven
  have h1' : ∀ h, extractInr lbl c₁ h = β₁ := fun h ↦ extractInr_eq_of_inl lbl h1 h
  have h2' : ∀ h, extractInr lbl c₂ h = β₂ := fun h ↦ extractInr_eq_of_inl lbl h2 h
  dsimp only [putArcLabel]
  refine eq_of_heq ((putArcLabelAt_heq π lbl (e.symm_apply_apply (.inr c₁))
    (e.symm_apply_apply (.inr c₂)) _ harc).trans ?_)
  dsimp only [putArcLabelAt]; rw [h1', h2']
  exact heq_arcOfPairInr _ _ _

private noncomputable def arcChoicesEquivLabelFiber (π : Matrix.OneFactor M) :
    (∀ arc : π.arcSet,
      ArcChoice r p s q ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2)) ≃ LabelFiber r p s q heven π := by
  classical
  let e := pfaffianIdxEquiv r s heven
  have hU_spec (ch : ∀ arc : π.arcSet, ArcChoice r p s q (e.symm arc.1.1) (e.symm arc.1.2))
      (a : SrcIdx r) (c : TgtIdx s) :
      getULabel π ch a = .inr c ↔ uvPaired r s heven π a c := by
    obtain ⟨u', hu'⟩ := e.surjective (π (e (.inl a)))
    rcases u' with a' | c'
    · by_cases hlt : e (.inl a) < e (.inl a')
      · rw [getULabel_eq_inl_of_lt ch hu'.symm hlt, uvPaired_iff]
        exact Iff.intro (fun h ↦ nomatch h)
          (fun h ↦ absurd (Sum.inl_ne_inr (e.injective (hu'.trans h))) id)
      · have hgt : e (.inl a') < e (.inl a) := lt_of_le_of_ne (not_lt.mp hlt)
          (fun heq ↦ π.apply_ne (e (.inl a)) (hu'.symm.trans heq))
        rw [getULabel_eq_inl_of_gt ch hu'.symm hgt, uvPaired_iff]
        exact Iff.intro (fun h ↦ nomatch h)
          (fun h ↦ absurd (Sum.inl_ne_inr (e.injective (hu'.trans h))) id)
    · rw [getULabel_eq_inr ch (uvPaired_iff.mpr hu'.symm), uvPaired_iff, ← hu']
      exact ⟨fun h ↦ congrArg (fun z ↦ e (.inr z)) (Sum.inr.inj h),
        fun h ↦ congrArg Sum.inr (Sum.inr.inj (e.injective h))⟩
  have hV_spec (ch : ∀ arc : π.arcSet, ArcChoice r p s q (e.symm arc.1.1) (e.symm arc.1.2))
      (c : TgtIdx s) (a : SrcIdx r) :
      getVLabel π ch c = .inr a ↔ uvPaired r s heven π a c := by
    obtain ⟨u', hu'⟩ := e.surjective (π (e (.inr c)))
    rcases u' with a' | c'
    · rw [getVLabel_eq_inr ch (uvPaired_iff.mpr (π.apply_eq_iff.mp hu'.symm)),
        uvPaired_iff, π.apply_eq_iff, ← hu']
      exact ⟨fun h ↦ congrArg (fun z ↦ e (.inl z)) (Sum.inr.inj h),
        fun h ↦ congrArg Sum.inr (Sum.inl.inj (e.injective h))⟩
    · by_cases hlt : e (.inr c) < e (.inr c')
      · rw [getVLabel_eq_inl_of_lt ch hu'.symm hlt, uvPaired_iff]
        exact Iff.intro (fun h ↦ nomatch h)
          (fun h ↦ absurd (Sum.inr_ne_inl (e.injective (hu'.trans (π.apply_eq_iff.mp h)))) id)
      · have hgt : e (.inr c') < e (.inr c) := lt_of_le_of_ne (not_lt.mp hlt)
          (fun heq ↦ π.apply_ne (e (.inr c)) (hu'.symm.trans heq))
        rw [getVLabel_eq_inl_of_gt ch hu'.symm hgt, uvPaired_iff]
        exact Iff.intro (fun h ↦ nomatch h)
          (fun h ↦ absurd (Sum.inr_ne_inl (e.injective (hu'.trans (π.apply_eq_iff.mp h)))) id)
  refine ⟨fun ch ↦ ⟨(getULabel π ch, getVLabel π ch), hU_spec ch, hV_spec ch⟩, putArcLabel π,
    ?_, ?_⟩
  · intro ch; funext ⟨⟨x₁, x₂⟩, harc⟩
    dsimp only
    let lbl₀ : LabelFiber r p s q heven π :=
      ⟨(getULabel π ch, getVLabel π ch), hU_spec ch, hV_spec ch⟩
    change putArcLabel π lbl₀ ⟨(x₁, x₂), harc⟩ = ch ⟨(x₁, x₂), harc⟩
    obtain ⟨hlt, hπx⟩ := Matrix.OneFactor.mem_arcSet.mp harc
    obtain ⟨u₁, hu₁⟩ := e.surjective x₁; obtain ⟨u₂, hu₂⟩ := e.surjective x₂
    subst hu₁; subst hu₂
    rcases u₁ with a₁ | c₁ <;> rcases u₂ with a₂ | c₂
    · have h1 : lbl₀.1.1 a₁ = _ := getULabel_eq_inl_of_lt ch hπx hlt
      have h2 : lbl₀.1.1 a₂ = _ := getULabel_eq_inl_of_gt ch (π.apply_eq_iff.mp hπx) hlt
      rw [putArcLabel_inl_inl lbl₀ harc h1 h2]
      exact arcOfPairInl_pairOfArcInl r p s q _ _
        (ch ⟨(e (.inl a₁), e (.inl a₂)), harc⟩)
    · exact @Subsingleton.elim _
        (subsingleton_arcChoice_inl_inr (e.symm_apply_apply (.inl a₁))
          (e.symm_apply_apply (.inr c₂)))
        _ _
    · exact (not_pfaffianIdxEquiv_inr_lt_inl r s heven c₁ a₂ hlt).elim
    · have h1 : lbl₀.1.2 c₁ = _ := getVLabel_eq_inl_of_lt ch hπx hlt
      have h2 : lbl₀.1.2 c₂ = _ := getVLabel_eq_inl_of_gt ch (π.apply_eq_iff.mp hπx) hlt
      rw [putArcLabel_inr_inr lbl₀ harc h1 h2]
      exact arcOfPairInr_pairOfArcInr r p s q _ _
        (ch ⟨(e (.inr c₁), e (.inr c₂)), harc⟩)
  · intro lbl; apply Subtype.ext; apply Prod.ext <;> funext x
    · dsimp only
      obtain ⟨u', hu'⟩ := e.surjective (π (e (.inl x)))
      rcases u' with a' | c'
      · have hx : ∃ α, lbl.1.1 x = .inl α := by
          rcases hL : lbl.1.1 x with α | c; · exact ⟨α, rfl⟩
          exact (Sum.inl_ne_inr (e.injective
            (hu'.trans (uvPaired_iff.mp ((lbl.2.1 x c).mp hL))))).elim
        have ha' : ∃ α', lbl.1.1 a' = .inl α' := by
          rcases hL : lbl.1.1 a' with α' | c; · exact ⟨α', rfl⟩
          exact (Sum.inl_ne_inr (e.injective ((π.apply_eq_iff.mp hu'.symm).symm.trans
            (uvPaired_iff.mp ((lbl.2.1 a' c).mp hL))))).elim
        obtain ⟨α, hα⟩ := hx; obtain ⟨α', hα'⟩ := ha'
        by_cases hlt : e (.inl x) < e (.inl a')
        · have harc : (e (.inl x), e (.inl a')) ∈ π.arcSet :=
            Matrix.OneFactor.mem_arcSet.mpr ⟨hlt, hu'.symm⟩
          rw [getULabel_eq_inl_of_lt _ hu'.symm hlt, putArcLabel_inl_inl lbl harc hα hα',
            pairOfArcInl_arcOfPairInl, hα]
        · have hgt : e (.inl a') < e (.inl x) := lt_of_le_of_ne (not_lt.mp hlt)
            (fun heq ↦ π.apply_ne (e (.inl x)) (hu'.symm.trans heq))
          have harc : (e (.inl a'), e (.inl x)) ∈ π.arcSet :=
            Matrix.OneFactor.mem_arcSet.mpr ⟨hgt, π.apply_eq_iff.mp hu'.symm⟩
          rw [getULabel_eq_inl_of_gt _ hu'.symm hgt, putArcLabel_inl_inl lbl harc hα' hα,
            pairOfArcInl_arcOfPairInl, hα]
      · rw [getULabel_eq_inr _ (uvPaired_iff.mpr hu'.symm),
          (lbl.2.1 x c').mpr (uvPaired_iff.mpr hu'.symm)]
    · dsimp only
      obtain ⟨u', hu'⟩ := e.surjective (π (e (.inr x)))
      rcases u' with a' | c'
      · rw [getVLabel_eq_inr _ (uvPaired_iff.mpr (π.apply_eq_iff.mp hu'.symm)),
          (lbl.2.2 x a').mpr (uvPaired_iff.mpr (π.apply_eq_iff.mp hu'.symm))]
      · have hx : ∃ β, lbl.1.2 x = .inl β := by
          rcases hL : lbl.1.2 x with β | a; · exact ⟨β, rfl⟩
          exact (Sum.inr_ne_inl (e.injective (hu'.trans (π.apply_eq_iff.mp
            (uvPaired_iff.mp ((lbl.2.2 x a).mp hL)))))).elim
        have hc' : ∃ β', lbl.1.2 c' = .inl β' := by
          rcases hL : lbl.1.2 c' with β' | a; · exact ⟨β', rfl⟩
          exact (Sum.inr_ne_inl (e.injective ((π.apply_eq_iff.mp hu'.symm).symm.trans
            (π.apply_eq_iff.mp (uvPaired_iff.mp ((lbl.2.2 c' a).mp hL)))))).elim
        obtain ⟨β, hβ⟩ := hx; obtain ⟨β', hβ'⟩ := hc'
        by_cases hlt : e (.inr x) < e (.inr c')
        · have harc : (e (.inr x), e (.inr c')) ∈ π.arcSet :=
            Matrix.OneFactor.mem_arcSet.mpr ⟨hlt, hu'.symm⟩
          rw [getVLabel_eq_inl_of_lt _ hu'.symm hlt, putArcLabel_inr_inr lbl harc hβ hβ',
            pairOfArcInr_arcOfPairInr, hβ]
        · have hgt : e (.inr c') < e (.inr x) := lt_of_le_of_ne (not_lt.mp hlt)
            (fun heq ↦ π.apply_ne (e (.inr x)) (hu'.symm.trans heq))
          have harc : (e (.inr c'), e (.inr x)) ∈ π.arcSet :=
            Matrix.OneFactor.mem_arcSet.mpr ⟨hgt, π.apply_eq_iff.mp hu'.symm⟩
          rw [getVLabel_eq_inl_of_gt _ hu'.symm hgt, putArcLabel_inr_inr lbl harc hβ' hβ,
            pairOfArcInr_arcOfPairInr, hβ]

private def arcSignLbl (π : Matrix.OneFactor M) (lbl : LabelFiber r p s q heven π)
    (arc : Fin (2 * M) × Fin (2 * M)) : ℤ :=
  match (pfaffianIdxEquiv r s heven).symm arc.1, (pfaffianIdxEquiv r s heven).symm arc.2 with
  | .inl a₁, .inl a₂ =>
    if h : a₁.1 = a₂.1 then
      match lbl.1.1 a₁, lbl.1.1 a₂ with
      | .inl α₁, .inl α₂ => ordSign α₁ (h ▸ α₂)
      | _, _ => 1
    else 1
  | .inr c₁, .inr c₂ =>
    if h : c₁.1 = c₂.1 then
      match lbl.1.2 c₁, lbl.1.2 c₂ with
      | .inl β₁, .inl β₂ => ordSign (h ▸ β₂) β₁
      | _, _ => 1
    else 1
  | _, _ => 1

private noncomputable def vertexWeightLbl [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
    (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V)
    {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π) (x : Fin (2 * M)) : R :=
  match (pfaffianIdxEquiv r s heven).symm x with
  | .inl a => totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u a.1 a.2)
      ((lbl.1.1 a).elim (I a.1) fun c ↦ v c.1 c.2)
  | .inr c => if (lbl.1.2 c).isLeft then
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w
        ((lbl.1.2 c).elim (J c.1) fun a ↦ u a.1 a.2) (v c.1 c.2)
    else 1

private lemma arcEntryTerm_putArcLabel [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {π : Matrix.OneFactor M}
    (hadm : IsAdmissibleOneFactor r s heven π) (lbl : LabelFiber r p s q heven π)
    (arc : π.arcSet) :
    arcEntryTerm hD w u v I J ((pfaffianIdxEquiv r s heven).symm arc.1.1)
        ((pfaffianIdxEquiv r s heven).symm arc.1.2) (putArcLabel π lbl arc) =
      (arcSignLbl π lbl arc.1 : R) *
        (vertexWeightLbl hD w u v I J lbl arc.1.1 * vertexWeightLbl hD w u v I J lbl arc.1.2) := by
  let e := pfaffianIdxEquiv r s heven
  rcases arc with ⟨⟨x₁, x₂⟩, harc⟩
  obtain ⟨hlt, hπx⟩ := Matrix.OneFactor.mem_arcSet.mp harc
  obtain ⟨u₁, rfl⟩ := e.surjective x₁; obtain ⟨u₂, rfl⟩ := e.surjective x₂
  rcases u₁ with a₁ | c₁ <;> rcases u₂ with a₂ | c₂
  · have hblk : a₁.1 = a₂.1 := (isAdmissibleOneFactor_iff.mp hadm).1 a₁ a₂ hπx
    have ha1 : ∃ α₁, lbl.1.1 a₁ = .inl α₁ := by
      rcases hL : lbl.1.1 a₁ with α₁ | c; · exact ⟨α₁, rfl⟩
      exact (Sum.inl_ne_inr (e.injective
        (hπx.symm.trans (uvPaired_iff.mp ((lbl.2.1 a₁ c).mp hL))))).elim
    have ha2 : ∃ α₂, lbl.1.1 a₂ = .inl α₂ := by
      rcases hL : lbl.1.1 a₂ with α₂ | c; · exact ⟨α₂, rfl⟩
      exact (Sum.inl_ne_inr (e.injective
        ((π.apply_eq_iff.mp hπx).symm.trans (uvPaired_iff.mp ((lbl.2.1 a₂ c).mp hL))))).elim
    obtain ⟨α₁, hα₁⟩ := ha1; obtain ⟨α₂, hα₂⟩ := ha2
    rw [putArcLabel_inl_inl lbl harc hα₁ hα₂, arcEntryTerm_arcOfPairInl]
    dsimp only [arcSignLbl, vertexWeightLbl, e]
    rw [(pfaffianIdxEquiv r s heven).symm_apply_apply,
      (pfaffianIdxEquiv r s heven).symm_apply_apply]
    simp only [hblk, dite_eq_left, hα₁, hα₂, Sum.elim_inl]
    ring
  · have h1 : lbl.1.1 a₁ = .inr c₂ := (lbl.2.1 a₁ c₂).mpr (uvPaired_iff.mpr hπx)
    have h2 : lbl.1.2 c₂ = .inr a₁ := (lbl.2.2 c₂ a₁).mpr (uvPaired_iff.mpr hπx)
    dsimp only [putArcLabel]
    rw [arcEntryTerm_congr hD w (e.symm_apply_apply (.inl a₁)) (e.symm_apply_apply (.inr c₂))
      (putArcLabelAt_heq π lbl (e.symm_apply_apply (.inl a₁)) (e.symm_apply_apply (.inr c₂))
        _ harc)]
    dsimp only [putArcLabelAt, arcEntryTerm, arcSignLbl, vertexWeightLbl, e]
    rw [(pfaffianIdxEquiv r s heven).symm_apply_apply,
      (pfaffianIdxEquiv r s heven).symm_apply_apply]
    simp [h1, h2]
  · exact (not_pfaffianIdxEquiv_inr_lt_inl r s heven c₁ a₂ hlt).elim
  · have hblk : c₁.1 = c₂.1 := (isAdmissibleOneFactor_iff.mp hadm).2 c₁ c₂ hπx
    have hc1 : ∃ β₁, lbl.1.2 c₁ = .inl β₁ := by
      rcases hL : lbl.1.2 c₁ with β₁ | a; · exact ⟨β₁, rfl⟩
      exact (Sum.inr_ne_inl (e.injective (hπx.symm.trans
        (π.apply_eq_iff.mp (uvPaired_iff.mp ((lbl.2.2 c₁ a).mp hL)))))).elim
    have hc2 : ∃ β₂, lbl.1.2 c₂ = .inl β₂ := by
      rcases hL : lbl.1.2 c₂ with β₂ | a; · exact ⟨β₂, rfl⟩
      exact (Sum.inr_ne_inl (e.injective ((π.apply_eq_iff.mp hπx).symm.trans
        (π.apply_eq_iff.mp (uvPaired_iff.mp ((lbl.2.2 c₂ a).mp hL)))))).elim
    obtain ⟨β₁, hβ₁⟩ := hc1; obtain ⟨β₂, hβ₂⟩ := hc2
    rw [putArcLabel_inr_inr lbl harc hβ₁ hβ₂, arcEntryTerm_arcOfPairInr]
    dsimp only [arcSignLbl, vertexWeightLbl, e]
    rw [(pfaffianIdxEquiv r s heven).symm_apply_apply,
      (pfaffianIdxEquiv r s heven).symm_apply_apply]
    simp only [hblk, dite_eq_left, hβ₁, hβ₂, Sum.elim_inl, Sum.isLeft_inl, ite_true]
    ring

private lemma prod_arcSet_mul_eq_prod_univ {R : Type*} [CommMonoid R] (π : Matrix.OneFactor M)
    (f : Fin (2 * M) → R) :
    (∏ arc ∈ π.arcSet, f arc.1 * f arc.2) = ∏ i : Fin (2 * M), f i := by
  let L := Finset.univ.filter fun i : Fin (2 * M) ↦ i < π i
  let Rset := Finset.univ.filter fun i : Fin (2 * M) ↦ π i < i
  have hdisj : Disjoint L Rset := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : L ∪ Rset = Finset.univ := by
    ext i; simp only [L, Rset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (π.apply_ne i).symm
  have hL : (∏ arc ∈ π.arcSet, f arc.1) = ∏ i ∈ L, f i := by
    refine Finset.prod_bij (fun arc _ ↦ arc.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro arc harc; obtain ⟨hlt, hπ⟩ := Matrix.OneFactor.mem_arcSet.mp harc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ ▸ hlt⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Matrix.OneFactor.mem_arcSet.mp ha₁).2
      have h2 := (Matrix.OneFactor.mem_arcSet.mp ha₂).2
      exact Prod.ext heq (h1.symm.trans (heq ▸ h2))
    · intro i hi; refine ⟨(i, π i), Matrix.OneFactor.mem_arcSet.mpr
        ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
  have hR : (∏ arc ∈ π.arcSet, f arc.2) = ∏ i ∈ Rset, f i := by
    refine Finset.prod_bij (fun arc _ ↦ arc.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro arc harc; obtain ⟨hlt, hπ⟩ := Matrix.OneFactor.mem_arcSet.mp harc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (π.apply_eq_iff.mp hπ) ▸ hlt⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := π.apply_eq_iff.mp (Matrix.OneFactor.mem_arcSet.mp ha₁).2
      have h2 := π.apply_eq_iff.mp (Matrix.OneFactor.mem_arcSet.mp ha₂).2
      exact Prod.ext (h1.symm.trans (heq ▸ h2)) heq
    · intro i hi; refine ⟨(π i, i), Matrix.OneFactor.mem_arcSet.mpr
        ⟨(Finset.mem_filter.mp hi).2, π.apply_apply i⟩, rfl⟩
  rw [Finset.prod_mul_distrib, hL, hR, ← Finset.prod_union hdisj, hunion]

private def walkVFromLabel {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π)
    (wU : ∀ a : SrcIdx r, ArrowWalk D.AdjHom (u a.1 a.2)
      ((lbl.1.1 a).elim (I a.1) fun c ↦ v c.1 c.2))
    (wV : ∀ c : {c : TgtIdx s // (lbl.1.2 c).isLeft},
      ArrowWalk D.AdjHom ((lbl.1.2 c.1).elim (J c.1.1) fun a ↦ u a.1 a.2) (v c.1.1 c.1.2))
    (c : TgtIdx s) :
    (t : Fin (q c.1) ⊕ SrcIdx r) → lbl.1.2 c = t →
    ArrowWalk D.AdjHom (t.elim (J c.1) fun a ↦ u a.1 a.2) (v c.1 c.2)
  | .inl _, ht => castWalk (by rw [ht]) rfl (wV ⟨c, by simp [ht]⟩)
  | .inr a, ht =>
    have huv : uvPaired r s heven π a c := (lbl.2.2 c a).mp ht
    have heU : lbl.1.1 a = .inr c := (lbl.2.1 a c).mpr huv
    castWalk rfl (by simp [heU]) (wU a)

private lemma walkVFromLabel_inl {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π)
    (wU : ∀ a : SrcIdx r, ArrowWalk D.AdjHom (u a.1 a.2)
      ((lbl.1.1 a).elim (I a.1) fun c ↦ v c.1 c.2))
    (wV : ∀ c : {c : TgtIdx s // (lbl.1.2 c).isLeft},
      ArrowWalk D.AdjHom ((lbl.1.2 c.1).elim (J c.1.1) fun a ↦ u a.1 a.2) (v c.1.1 c.1.2))
    (c : TgtIdx s) (hc : (lbl.1.2 c).isLeft) :
    HEq (walkVFromLabel lbl wU wV c (lbl.1.2 c) rfl) (wV ⟨c, hc⟩) := by
  have aux : ∀ (t : Fin (q c.1) ⊕ SrcIdx r) (ht : lbl.1.2 c = t) (htL : t.isLeft),
      HEq (walkVFromLabel lbl wU wV c t ht) (wV ⟨c, ht ▸ htL⟩) := by
    rintro (β | a) ht htL
    · dsimp only [walkVFromLabel]; exact heq_castWalk _ _ _
    · exact absurd htL (by simp)
  exact aux (lbl.1.2 c) rfl hc

private lemma walkVFromLabel_inr {π : Matrix.OneFactor M} (lbl : LabelFiber r p s q heven π)
    (wU : ∀ a : SrcIdx r, ArrowWalk D.AdjHom (u a.1 a.2)
      ((lbl.1.1 a).elim (I a.1) fun c ↦ v c.1 c.2))
    (wV : ∀ c : {c : TgtIdx s // (lbl.1.2 c).isLeft},
      ArrowWalk D.AdjHom ((lbl.1.2 c.1).elim (J c.1.1) fun a ↦ u a.1 a.2) (v c.1.1 c.1.2))
    (a : SrcIdx r) (c : TgtIdx s) (huv : uvPaired r s heven π a c) :
    HEq (wU a) (walkVFromLabel lbl wU wV c (lbl.1.2 c) rfl) := by
  have ht : lbl.1.2 c = .inr a := (lbl.2.2 c a).mpr huv
  have aux : ∀ (t : Fin (q c.1) ⊕ SrcIdx r) (h : lbl.1.2 c = t), t = .inr a →
      HEq (wU a) (walkVFromLabel lbl wU wV c t h) := by
    rintro (β | a') h hEq
    · cases hEq
    · cases Sum.inr.inj hEq; dsimp only [walkVFromLabel]; exact (heq_castWalk _ _ _).symm
  exact aux (lbl.1.2 c) rfl ht

private lemma sum_vertexWeight_eq_sum_walks [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {π : Matrix.OneFactor M}
    (hadm : IsAdmissibleOneFactor r s heven π) (lbl : LabelFiber r p s q heven π)
    [instF : Fintype {cfg : PairedPathFamily D u v I J heven //
      cfg.π = π ∧ cfg.endU = lbl.1.1 ∧ cfg.startV = lbl.1.2}] :
    (∏ i : Fin (2 * M), vertexWeightLbl hD w u v I J lbl i) =
      ∑ cfg : {cfg : PairedPathFamily D u v I J heven //
          cfg.π = π ∧ cfg.endU = lbl.1.1 ∧ cfg.startV = lbl.1.2},
        cfg.1.weight w := by
  classical
  let e := pfaffianIdxEquiv r s heven
  let hQ := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let LU := {c : TgtIdx s // (lbl.1.2 c).isLeft}
  let WU := ∀ a : SrcIdx r,
    ArrowWalk D.AdjHom (u a.1 a.2) ((lbl.1.1 a).elim (I a.1) fun c ↦ v c.1 c.2)
  let WV := ∀ c : LU,
    ArrowWalk D.AdjHom ((lbl.1.2 c.1).elim (J c.1.1) fun a ↦ u a.1 a.2) (v c.1.1 c.1.2)
  let instU : ∀ a : SrcIdx r, Fintype (ArrowWalk D.AdjHom (u a.1 a.2)
      ((lbl.1.1 a).elim (I a.1) fun c ↦ v c.1 c.2)) :=
    fun _ ↦ @Fintype.ofFinite _ (finite_arrowWalk_of_isAcyclic hQ _ _)
  let instV : ∀ c : LU, Fintype (ArrowWalk D.AdjHom
      ((lbl.1.2 c.1).elim (J c.1.1) fun a ↦ u a.1 a.2) (v c.1.1 c.1.2)) :=
    fun _ ↦ @Fintype.ofFinite _ (finite_arrowWalk_of_isAcyclic hQ _ _)
  have hprod_split : (∏ i : Fin (2 * M), vertexWeightLbl hD w u v I J lbl i) =
      (∏ a : SrcIdx r, totalPathWeight hQ w (u a.1 a.2)
        ((lbl.1.1 a).elim (I a.1) fun c ↦ v c.1 c.2)) *
      ∏ c : LU, totalPathWeight hQ w
        ((lbl.1.2 c.1).elim (J c.1.1) fun a ↦ u a.1 a.2) (v c.1.1 c.1.2) := by
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      dsimp only [vertexWeightLbl, e]; rw [(pfaffianIdxEquiv r s heven).symm_apply_apply]
    · have hV : ∀ c : TgtIdx s, vertexWeightLbl hD w u v I J lbl (e (.inr c)) =
          if (lbl.1.2 c).isLeft then
            totalPathWeight hQ w ((lbl.1.2 c).elim (J c.1) fun a ↦ u a.1 a.2) (v c.1 c.2)
          else 1 := fun c ↦ by
        dsimp only [vertexWeightLbl, e]; rw [(pfaffianIdxEquiv r s heven).symm_apply_apply]
      simp_rw [hV, Finset.prod_ite, Finset.prod_const_one, mul_one]
      exact Finset.prod_subtype (p := fun c : TgtIdx s ↦ (lbl.1.2 c).isLeft = true)
        (Finset.univ.filter fun c : TgtIdx s ↦ (lbl.1.2 c).isLeft)
        (fun c ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun c ↦ totalPathWeight hQ w
          ((lbl.1.2 c).elim (J c.1) fun a ↦ u a.1 a.2) (v c.1 c.2))
  have hU_sum : (∏ a : SrcIdx r, totalPathWeight hQ w (u a.1 a.2)
        ((lbl.1.1 a).elim (I a.1) fun c ↦ v c.1 c.2)) =
      @Finset.sum WU R _ (@Finset.univ WU (@Pi.instFintype _ _ _ _ instU))
        (fun wU ↦ ∏ a : SrcIdx r, pathWeight w (wU a)) := by
    have hpt (a : SrcIdx r) : totalPathWeight hQ w (u a.1 a.2)
        ((lbl.1.1 a).elim (I a.1) fun c ↦ v c.1 c.2) =
        @Finset.sum _ R _ (@Finset.univ _ (instU a)) fun wU ↦ pathWeight w wU := by
      rw [totalPathWeight_def, arrowWalkFinset_def]
    simp_rw [hpt]; exact @Fintype.prod_sum _ R _ _ _ _ instU _
  have hV_sum : (∏ c : LU, totalPathWeight hQ w
        ((lbl.1.2 c.1).elim (J c.1.1) fun a ↦ u a.1 a.2) (v c.1.1 c.1.2)) =
      @Finset.sum WV R _ (@Finset.univ WV (@Pi.instFintype _ _ _ _ instV))
        (fun wV ↦ ∏ c : LU, pathWeight w (wV c)) := by
    have hpt (c : LU) : totalPathWeight hQ w
        ((lbl.1.2 c.1).elim (J c.1.1) fun a ↦ u a.1 a.2) (v c.1.1 c.1.2) =
        @Finset.sum _ R _ (@Finset.univ _ (instV c)) fun wV ↦ pathWeight w wV := by
      rw [totalPathWeight_def, arrowWalkFinset_def]
    simp_rw [hpt]; exact @Fintype.prod_sum _ R _ _ _ _ instV _
  let instWU : Fintype WU := @Pi.instFintype _ _ _ _ instU
  let instWV : Fintype WV := @Pi.instFintype _ _ _ _ instV
  let eqv : WU × WV ≃ {cfg : PairedPathFamily D u v I J heven //
      cfg.π = π ∧ cfg.endU = lbl.1.1 ∧ cfg.startV = lbl.1.2} :=
    { toFun := fun (wU, wV) ↦
        ⟨{ π := π, adm := hadm, endU := lbl.1.1, startV := lbl.1.2,
           endU_inr_iff := lbl.2.1, startV_inr_iff := lbl.2.2,
           walkU := wU, walkV := fun c ↦ walkVFromLabel lbl wU wV c (lbl.1.2 c) rfl,
           walk_match := fun a c huv ↦ walkVFromLabel_inr lbl wU wV a c huv }, rfl, rfl, rfl⟩
      invFun := fun ⟨cfg, _, heU, hsV⟩ ↦
        (fun a ↦ castWalk rfl (by rw [heU]) (cfg.walkU a),
         fun c ↦ castWalk (by rw [hsV]) rfl (cfg.walkV c.1))
      left_inv := fun (wU, wV) ↦ Prod.ext
        (funext fun a ↦ by dsimp only; exact eq_of_heq (heq_castWalk _ _ _))
        (funext fun c ↦ by
          dsimp only
          exact eq_of_heq ((heq_castWalk _ _ _).trans (walkVFromLabel_inl lbl wU wV c.1 c.2)))
      right_inv := fun ⟨cfg, hπ, heU, hsV⟩ ↦
        Subtype.ext (PairedPathFamily.ext_of_unmatchedV hπ.symm heU.symm hsV.symm
          (fun a ↦ by dsimp only; exact heq_castWalk _ _ _)
          (fun c hc ↦ by
            dsimp only
            exact (walkVFromLabel_inl lbl _ _ c hc).trans (heq_castWalk _ _ _))) }
  rw [hprod_split, hU_sum, hV_sum, Finset.sum_mul_sum,
    ← @Fintype.sum_prod_type' R WU WV instWU instWV _ _]
  refine Finset.sum_bij (fun p _ ↦ eqv p)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ eqv.injective h)
    (fun b _ ↦ ⟨eqv.symm b, Finset.mem_univ _, eqv.apply_symm_apply b⟩) fun (wU, wV) _ ↦ ?_
  dsimp only; rw [PairedPathFamily.weight_def]; simp only [eqv, Equiv.coe_fn_mk]
  congr 1; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine (Finset.prod_congr rfl fun ⟨c, hc⟩ _ ↦ ?_).trans
    (Finset.prod_subtype (p := fun c : TgtIdx s ↦ (lbl.1.2 c).isLeft = true)
      (Finset.univ.filter fun c : TgtIdx s ↦ (lbl.1.2 c).isLeft)
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun c ↦ pathWeight w (walkVFromLabel lbl wU wV c (lbl.1.2 c) rfl))).symm
  dsimp only; have hw := walkVFromLabel_inl lbl wU wV c hc
  have hfn : ∀ (w₁ w₂ : ArrowWalk D.AdjHom ((lbl.1.2 c).elim (J c.1) fun a ↦ u a.1 a.2)
      (v c.1 c.2)), HEq w₁ w₂ → pathWeight w w₁ = pathWeight w w₂ := fun _ _ h ↦ by
    cases eq_of_heq h; rfl
  exact (hfn _ _ hw).symm

/-- **Pfaffian expansion of `blockPfaffianMatrix` (`\label{pf2}`, lines 1035–1056).** -/
theorem pfaffian_blockPfaffianMatrix_eq_sum_pairedPathFamily [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
    (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V)
    {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M)
    [Fintype (PairedPathFamily D u v I J heven)] :
    (isAlternating_blockPfaffianMatrix hD w u v I J heven).pfaffian =
      ∑ cfg : PairedPathFamily D u v I J heven, (cfg.sign : R) * cfg.weight w := by
  classical
  let e := pfaffianIdxEquiv r s heven
  rw [← Matrix.IsAlternating.oneFactorPfaffian_eq_pfaffian, Matrix.oneFactorPfaffian_def]
  have hsplit : (∑ π : Matrix.OneFactor M, (Matrix.oneFactorSign π : R) *
        ∏ arc ∈ π.arcSet, blockPfaffianMatrix hD w u v I J heven arc.1 arc.2) =
      ∑ π : {π : Matrix.OneFactor M // IsAdmissibleOneFactor r s heven π},
        (Matrix.oneFactorSign π.1 : R) *
          ∏ arc ∈ π.1.arcSet, blockPfaffianMatrix hD w u v I J heven arc.1 arc.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun π : Matrix.OneFactor M ↦ IsAdmissibleOneFactor r s heven π)]
    have hzero : (∑ π : Matrix.OneFactor M with ¬ IsAdmissibleOneFactor r s heven π,
        (Matrix.oneFactorSign π : R) *
          ∏ arc ∈ π.arcSet, blockPfaffianMatrix hD w u v I J heven arc.1 arc.2) = 0 :=
      Finset.sum_eq_zero fun π hπ ↦ by
        rw [prod_arcSet_blockPfaffianMatrix_eq_zero_of_not_isAdmissible hD w u v I J heven
          (Finset.mem_filter.mp hπ).2, mul_zero]
    rw [hzero, add_zero]
    exact Finset.sum_subtype (Finset.univ.filter _)
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
  have hexpand (π : {π : Matrix.OneFactor M // IsAdmissibleOneFactor r s heven π}) :
      (Matrix.oneFactorSign π.1 : R) *
          ∏ arc ∈ π.1.arcSet, blockPfaffianMatrix hD w u v I J heven arc.1 arc.2 =
        ∑ lbl : LabelFiber r p s q heven π.1,
          ∑ cfg : {cfg : PairedPathFamily D u v I J heven //
              cfg.π = π.1 ∧ cfg.endU = lbl.1.1 ∧ cfg.startV = lbl.1.2},
            (cfg.1.sign : R) * cfg.1.weight w := by
    have hprod_arc :
        (∏ arc ∈ π.1.arcSet, blockPfaffianMatrix hD w u v I J heven arc.1 arc.2) =
          ∏ arc : π.1.arcSet, ∑ ch : ArcChoice r p s q (e.symm arc.1.1) (e.symm arc.1.2),
            arcEntryTerm hD w u v I J (e.symm arc.1.1) (e.symm arc.1.2) ch := by
      rw [← Finset.prod_coe_sort π.1.arcSet]
      refine Finset.prod_congr rfl fun arc _ ↦ ?_
      have hs := (sum_arcChoice_eq_blockPfaffian hD w (u := u) (v := v) (I := I) (J := J)
        (heven := heven) (e.symm arc.1.1) (e.symm arc.1.2)).symm
      dsimp only [e] at hs ⊢; rwa [e.apply_symm_apply, e.apply_symm_apply] at hs
    rw [hprod_arc, Fintype.prod_sum, ← Equiv.sum_comp (arcChoicesEquivLabelFiber π.1).symm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun lbl _ ↦ ?_
    have hterm : (∏ arc : π.1.arcSet,
        arcEntryTerm hD w u v I J (e.symm arc.1.1) (e.symm arc.1.2)
          ((arcChoicesEquivLabelFiber π.1).symm lbl arc)) =
        (∏ arc ∈ π.1.arcSet, (arcSignLbl π.1 lbl arc : R)) *
          ∏ i : Fin (2 * M), vertexWeightLbl hD w u v I J lbl i := by
      have hsub : ∀ arc : π.1.arcSet,
          arcEntryTerm hD w u v I J (e.symm arc.1.1) (e.symm arc.1.2)
            ((arcChoicesEquivLabelFiber π.1).symm lbl arc) =
          (arcSignLbl π.1 lbl arc.1 : R) *
            (vertexWeightLbl hD w u v I J lbl arc.1.1 *
              vertexWeightLbl hD w u v I J lbl arc.1.2) := fun arc ↦
        arcEntryTerm_putArcLabel hD w π.2 lbl arc
      rw [Finset.prod_congr rfl fun arc _ ↦ hsub arc, Finset.prod_mul_distrib,
        Finset.prod_coe_sort (s := π.1.arcSet) (f := fun arc ↦ (arcSignLbl π.1 lbl arc : R)),
        Finset.prod_coe_sort (s := π.1.arcSet) (f := fun arc ↦
          vertexWeightLbl hD w u v I J lbl arc.1 * vertexWeightLbl hD w u v I J lbl arc.2),
        prod_arcSet_mul_eq_prod_univ]
    rw [hterm, sum_vertexWeight_eq_sum_walks hD w π.2 lbl, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨cfg, hπ, heU, hsV⟩ _ ↦ ?_
    have harc : (∏ arc ∈ π.1.arcSet, (arcSignLbl π.1 lbl arc : R)) =
        ∏ arc ∈ cfg.π.arcSet, (cfg.arcSign arc : R) := by
      rw [hπ]; refine Finset.prod_congr rfl fun arc _ ↦ ?_
      rcases arc with ⟨x₁, x₂⟩
      obtain ⟨u₁, hu₁⟩ := e.surjective x₁; obtain ⟨u₂, hu₂⟩ := e.surjective x₂
      rw [← hu₁, ← hu₂]
      rcases u₁ with a₁ | c₁ <;> rcases u₂ with a₂ | c₂
      · simp [arcSignLbl, PairedPathFamily.arcSign_inl_inl, e, heU]; split_ifs <;> rfl
      · simp [arcSignLbl, PairedPathFamily.arcSign_inl_inr, e]
      · simp [arcSignLbl, PairedPathFamily.arcSign_inr_inl, e]
      · simp [arcSignLbl, PairedPathFamily.arcSign_inr_inr, e, hsV]; split_ifs <;> rfl
    rw [← mul_assoc, harc]
    have hsig : ((Matrix.oneFactorSign π.1 : R) * ∏ arc ∈ cfg.π.arcSet, (cfg.arcSign arc : R)) =
        (cfg.sign : R) := by
      rw [← hπ, PairedPathFamily.sign_def, Int.cast_mul, Int.cast_prod]
    rw [hsig]
  rw [hsplit]
  simp_rw [hexpand]
  let totalEquiv : (Σ π : {π : Matrix.OneFactor M // IsAdmissibleOneFactor r s heven π},
      Σ lbl : LabelFiber r p s q heven π.1,
      {cfg : PairedPathFamily D u v I J heven //
        cfg.π = π.1 ∧ cfg.endU = lbl.1.1 ∧ cfg.startV = lbl.1.2}) ≃
      PairedPathFamily D u v I J heven :=
    { toFun := fun ⟨_, _, cfg, _⟩ ↦ cfg
      invFun := fun cfg ↦
        ⟨⟨cfg.π, cfg.adm⟩, ⟨(cfg.endU, cfg.startV), cfg.endU_inr_iff, cfg.startV_inr_iff⟩,
          ⟨cfg, rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨⟨π, hadm⟩, ⟨lbl, hprop⟩, ⟨cfg, hπ, heU, hsV⟩⟩ ↦ by
        dsimp only
        refine Sigma.ext (Subtype.ext hπ) ?_
        have aux : ∀ {π' : Matrix.OneFactor M} (_ : IsAdmissibleOneFactor r s heven π')
            (hπ' : cfg.π = π') (lbl' : LabelFiber r p s q heven π')
            (heU' : cfg.endU = lbl'.1.1) (hsV' : cfg.startV = lbl'.1.2),
            HEq (⟨⟨(cfg.endU, cfg.startV), cfg.endU_inr_iff, cfg.startV_inr_iff⟩,
                ⟨cfg, rfl, rfl, rfl⟩⟩ :
                Σ l : LabelFiber r p s q heven cfg.π,
                  {cfg' : PairedPathFamily D u v I J heven //
                    cfg'.π = cfg.π ∧ cfg'.endU = l.1.1 ∧ cfg'.startV = l.1.2})
              (⟨lbl', ⟨cfg, hπ', heU', hsV'⟩⟩ :
                Σ l : LabelFiber r p s q heven π',
                  {cfg' : PairedPathFamily D u v I J heven //
                    cfg'.π = π' ∧ cfg'.endU = l.1.1 ∧ cfg'.startV = l.1.2}) := by
          rintro π' _ rfl ⟨⟨l1, l2⟩, hl⟩ heU' hsV'
          dsimp only at heU' hsV'
          subst heU'; subst hsV'; rfl
        exact aux hadm hπ ⟨lbl, hprop⟩ heU hsV
      right_inv := fun _ ↦ rfl }
  symm
  rw [← Equiv.sum_comp totalEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Fintype.sum_sigma]; rfl

end BlockPfaffianExpansion

end PathPfaffians
end Papers.arxiv_2404_00281
