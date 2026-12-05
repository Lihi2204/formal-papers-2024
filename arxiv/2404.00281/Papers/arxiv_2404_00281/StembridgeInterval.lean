/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.StembridgeVOI

/-!
# Stembridge's First Theorem and Dual Remark: `u → I` and `J → v` (Section 3.1)

Formalization of Section 3.1 (`\label{qi}`, and the dual Remark on
lines 414–424) of Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path explanation for block
Pfaffians and applications into skew-orthogonal polynomials* (`arXiv:2404.00281`,
`stembridge_Mar29.tex`), specialized from `StembridgeVOI` (at
`s = 0`) and `TwoBlockPfaffians` (at `r = 0, p = 0`):

## Main declarations

* `IsStembridgeDCompatible`, `StembridgePathFamily`, `stembridgePathGF`,
  `stembridgePathEquivVOI`, `stembridgePathGF_even`, `stembridgePathGF_odd`,
  `stembridgePathGF_single`, `stembridgePathGF_two`.
* `IsRevStembridgeDCompatible`, `RevStembridgePathFamily`, `revStembridgePathGF`,
  `revStembridgePathEquivTwoBlock`, `revStembridgePathGF_even`, `revStembridgePathGF_odd`,
  `revStembridgePathGF_single`, `revStembridgePathGF_two` (Dual Remark, lines 414–424).

## Source correspondence

From `stembridge_Mar29.tex` Section 3.1:
* Lines 314–335: `StembridgePathFamily`, `stembridgePathGF`,
  `stembridgePathGF_single`, `stembridgePathGF_two`.
* Lines 397–413: `stembridgePathGF_even`, `stembridgePathGF_odd`.
* Lines 414–424 (Dual Remark `J → v`): `IsRevStembridgeDCompatible`,
  `RevStembridgePathFamily`, `revStembridgePathGF`, `revStembridgePathGF_even`,
  `revStembridgePathGF_odd`, `revStembridgePathGF_single`, `revStembridgePathGF_two`.

## Formalization Notes

None for `\label{qi}`, and the Dual Remark (see
`StembridgeWitnessesAndErrata` for the line 353 and line 355 Remark `\label{sin}` errata).
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. Section 3.1: Non-Intersecting Paths `u → I` -/

section StembridgeInterval

variable {V : Type*} {r p : ℕ}

/-- `D`-compatibility of `u` with a totally ordered target interval `I` (Section 3.1). -/
def IsStembridgeDCompatible (D : _root_.Digraph V) (u : Fin r → V) (I : Fin p → V) : Prop :=
  ∀ ⦃i i' : Fin r⦄ ⦃a a' : Fin p⦄,
    i < i' → a' < a →
      ∀ (P : ArrowWalk D.AdjHom (u i) (I a)) (Q : ArrowWalk D.AdjHom (u i') (I a')),
        ¬ AreVertexDisjoint P Q

theorem isStembridgeDCompatible_def (D : _root_.Digraph V) (u : Fin r → V) (I : Fin p → V) :
    IsStembridgeDCompatible D u I =
      (∀ ⦃i i' : Fin r⦄ ⦃a a' : Fin p⦄,
        i < i' → a' < a →
          ∀ (P : ArrowWalk D.AdjHom (u i) (I a)) (Q : ArrowWalk D.AdjHom (u i') (I a')),
            ¬ AreVertexDisjoint P Q) := by rfl

theorem isStembridgeDCompatible_iff (D : _root_.Digraph V) (u : Fin r → V) (I : Fin p → V) :
    IsStembridgeDCompatible D u I ↔
      ∀ ⦃i i' : Fin r⦄ ⦃a a' : Fin p⦄,
        i < i' → a' < a →
          ∀ (P : ArrowWalk D.AdjHom (u i) (I a)) (Q : ArrowWalk D.AdjHom (u i') (I a')),
            ¬ AreVertexDisjoint P Q := by rfl

/-- `IsStembridgeDCompatible` coincides with `IsStembridgeVOIDCompatible` at `s = 0`. -/
theorem isStembridgeDCompatible_iff_voi (D : _root_.Digraph V) (u : Fin r → V) (I : Fin p → V) :
    IsStembridgeDCompatible D u I ↔
      IsStembridgeVOIDCompatible D u (Fin.elim0 : Fin 0 → V) I := by
  rw [isStembridgeDCompatible_iff, isStembridgeVOIDCompatible_iff]
  constructor
  · intro h i i' y y' hii' hy P Q
    rcases y with j | a; · exact j.elim0
    rcases y' with j' | a'; · exact j'.elim0
    exact h hii' (twoBlockOrderLt_inr_inr (a := 0) a' a |>.mp hy) P Q
  · intro h i i' a a' hii' ha P Q
    exact h hii' (twoBlockOrderLt_inr_inr (a := 0) a' a |>.mpr ha) P Q

/-- Non-intersecting path family in `𝒫₀(u; I)` (Section 3.1, line 316). -/
structure StembridgePathFamily (D : _root_.Digraph V) (u : Fin r → V) (I : Fin p → V) where
  /-- Assigned target index `dest i : Fin p` in `I`. -/
  dest : Fin r → Fin p
  /-- Directed walk from `u i` to `I (dest i)`. -/
  walk : ∀ i : Fin r, ArrowWalk D.AdjHom (u i) (I (dest i))
  /-- Pairwise vertex-disjointness of all `r` walks. -/
  disjoint : Pairwise fun i₁ i₂ ↦ AreVertexDisjoint (walk i₁) (walk i₂)

variable {D : _root_.Digraph V} {u : Fin r → V} {I : Fin p → V}

@[ext] theorem StembridgePathFamily.ext {F₁ F₂ : StembridgePathFamily D u I}
    (hd : F₁.dest = F₂.dest) (hw : HEq F₁.walk F₂.walk) : F₁ = F₂ := by
  cases F₁; cases F₂; cases hd; cases hw; rfl

/-- Multiplicative weight of a `StembridgePathFamily`. -/
def StembridgePathFamily.weight {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (F : StembridgePathFamily D u I) : R :=
  ∏ i : Fin r, pathWeight w (F.walk i)

theorem StembridgePathFamily.weight_def {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (F : StembridgePathFamily D u I) :
    F.weight w = ∏ i : Fin r, pathWeight w (F.walk i) := by rfl

/-- Finiteness of `StembridgePathFamily` on a finite acyclic digraph. -/
theorem finite_stembridgePathFamily [Finite V] (hD : D.IsAcyclic)
    (u : Fin r → V) (I : Fin p → V) : Finite (StembridgePathFamily D u I) := by
  have hQ := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let W (d : Fin r → Fin p) := ∀ i : Fin r, ArrowWalk D.AdjHom (u i) (I (d i))
  have hW (d) : Finite (W d) := @Pi.finite _ _ _ fun _ ↦ finite_arrowWalk_of_isAcyclic hQ _ _
  have hRaw : Finite (Σ d, W d) := @Finite.instSigma _ _ inferInstance hW
  refine @Finite.of_injective _ _ hRaw (fun F ↦ ⟨F.dest, F.walk⟩) ?_
  rintro ⟨d₁, w₁, _⟩ ⟨d₂, w₂, _⟩ h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
  cases eq_of_heq h2; rfl

/-- Generating function `Q_I(u) = GF[𝒫₀(u; I)]` (Definition, line 319). -/
noncomputable def stembridgePathGF [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (u : Fin r → V) (I : Fin p → V) : R :=
  have := finite_stembridgePathFamily hD u I
  @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (StembridgePathFamily D u I)))
    fun F ↦ F.weight w

theorem stembridgePathGF_def [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (u : Fin r → V) (I : Fin p → V) :
    stembridgePathGF hD w u I =
      (have := finite_stembridgePathFamily hD u I;
        @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (StembridgePathFamily D u I)))
          fun F ↦ F.weight w) := by rfl

/-- Evaluation of `stembridgePathGF` as a `Finset.univ` sum under any `Fintype` instance. -/
theorem stembridgePathGF_eq_sum [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (u : Fin r → V) (I : Fin p → V)
    [Fintype (StembridgePathFamily D u I)] :
    stembridgePathGF hD w u I = ∑ F : StembridgePathFamily D u I, F.weight w := by
  rw [stembridgePathGF_def]; congr!

private lemma elim0_ite_eq {r p : ℕ} (d : Fin (r - 0) → Fin p) (I : Fin p → V) (i : Fin r) :
    (if h : i.1 < 0 then (Fin.elim0 : Fin 0 → V) ⟨i.1, h⟩
      else I (d ⟨i.1 - 0, by omega⟩)) = I (d i) := by
  rw [dite_eq_right (Nat.not_lt_zero i.1)]; simp

/-- Bijection between `StembridgePathFamily D u I` and `s = 0` `StembridgeVOIFamily`. -/
def stembridgePathEquivVOI (D : _root_.Digraph V) (u : Fin r → V) (I : Fin p → V) :
    StembridgePathFamily D u I ≃
      StembridgeVOIFamily D (Nat.zero_le r) u (Fin.elim0 : Fin 0 → V) I where
  toFun F :=
    { dest := F.dest
      walk := fun i ↦ castWalk rfl (elim0_ite_eq F.dest I i).symm (F.walk i)
      disjoint := fun i₁ i₂ hne ↦ by
        dsimp only
        rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
        exact F.disjoint hne }
  invFun F :=
    { dest := F.dest
      walk := fun i ↦ castWalk rfl (elim0_ite_eq F.dest I i) (F.walk i)
      disjoint := fun i₁ i₂ hne ↦ by
        dsimp only
        rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
        exact F.disjoint hne }
  left_inv F := by
    apply StembridgePathFamily.ext rfl
    refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_; cases eq_of_heq hi
    dsimp only; exact (heq_castWalk _ _ _).trans (heq_castWalk _ _ _)
  right_inv F := by
    apply StembridgeVOIFamily.ext rfl
    refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_; cases eq_of_heq hi
    dsimp only; exact (heq_castWalk _ _ _).trans (heq_castWalk _ _ _)

private theorem stembridgePathGF_eq_voi [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (u : Fin r → V) (I : Fin p → V) :
    stembridgePathGF hD w u I =
      stembridgeVOIGF hD w (Nat.zero_le r) u (Fin.elim0 : Fin 0 → V) I := by
  classical
  let _ : Fintype (StembridgePathFamily D u I) :=
    @Fintype.ofFinite _ (finite_stembridgePathFamily hD u I)
  let _ : Fintype (StembridgeVOIFamily D (Nat.zero_le r) u (Fin.elim0 : Fin 0 → V) I) :=
    @Fintype.ofFinite _ (finite_stembridgeVOIFamily hD (Nat.zero_le r) u Fin.elim0 I)
  rw [stembridgePathGF_eq_sum, stembridgeVOIGF_eq_sum]
  refine Finset.sum_bij (fun F _ ↦ stembridgePathEquivVOI D u I F)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (stembridgePathEquivVOI D u I).injective h)
    (fun G _ ↦ ⟨(stembridgePathEquivVOI D u I).symm G, Finset.mem_univ _,
      (stembridgePathEquivVOI D u I).apply_symm_apply G⟩)
    (fun F _ ↦ ?_)
  rw [StembridgePathFamily.weight_def, StembridgeVOIFamily.weight_def]
  exact Finset.prod_congr rfl fun i _ ↦
    (pathWeight_castWalk w rfl (elim0_ite_eq F.dest I i).symm (F.walk i)).symm

/-- **Theorem `\label{stem1}`, even case (`r = 2 * n`):**
`Q_I(u^{(1)}, …, u^{(2n)}) = Pf [Q_I(u^{(i)}, u^{(j)})]`. -/
theorem stembridgePathGF_even [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {n : ℕ} {u : Fin r → V} {I : Fin p → V}
    (hcomp : IsStembridgeDCompatible D u I) (heven : r = 2 * n) :
    stembridgePathGF hD w u I =
      ((twoBlockQ hD w u I).submatrix (finCongr heven.symm) (finCongr heven.symm)).pfaffian := by
  rw [stembridgePathGF_eq_voi, stembridgeVOIGF_even hD w
      ((isStembridgeDCompatible_iff_voi D u I).mp hcomp) (by omega : r + 0 = 2 * n)]
  congr 1; ext a b
  change Matrix.skewBlock (twoBlockQ hD w u I) _ _
      (Fin.castAdd 0 (finCongr heven.symm a)) (Fin.castAdd 0 (finCongr heven.symm b)) = _
  rw [Matrix.skewBlock_castAdd_castAdd]; rfl

/-- **Theorem `\label{stem1}`, odd case (`r = 2 * n + 1`):**
`Q_I(u^{(1)}, …, u^{(2n+1)}) = Pf [[Q_I(u^{(i)}, u^{(j)}), Q_I(u^{(i)})], [-Q_I(u^{(j)})ᵀ, 0]]`. -/
theorem stembridgePathGF_odd [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {n : ℕ} {u : Fin r → V} {I : Fin p → V}
    (hcomp : IsStembridgeDCompatible D u I) (hodd : (r + 1) = 2 * (n + 1)) :
    stembridgePathGF hD w u I =
      ((Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0).submatrix
        (finCongr hodd.symm) (finCongr hodd.symm)).pfaffian := by
  rw [stembridgePathGF_eq_voi, stembridgeVOIGF_odd hD w
      ((isStembridgeDCompatible_iff_voi D u I).mp hcomp) (by omega : (r + 1) + 0 = 2 * (n + 1))]
  congr 1; ext a b
  change Matrix.skewBlock _ _ _
      (Fin.castAdd 0 (finCongr hodd.symm a)) (Fin.castAdd 0 (finCongr hodd.symm b)) = _
  rw [Matrix.skewBlock_castAdd_castAdd]; rfl

/-- **Equation `\label{qi}` (line 323):** for a single vertex `u : Fin 1 → V`,
`Q_I(u) = ∑ v ∈ I, h(u 0, v) = intervalPathGF1 hD w I (u 0)`. -/
theorem stembridgePathGF_single [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (u : Fin 1 → V) (I : Fin p → V) :
    stembridgePathGF hD w u I = intervalPathGF1 hD w I (u 0) := by
  have hcomp : IsStembridgeDCompatible D u I := fun i i' _ _ hii' ↦
    (hii'.ne (Subsingleton.elim i i')).elim
  rw [stembridgePathGF_odd hD w hcomp (n := 0) (by decide : 1 + 1 = 2 * (0 + 1)),
    _root_.Matrix.pfaffian_fin_two]
  dsimp only [_root_.Matrix.submatrix_apply]
  rw [show finCongr (by decide : 1 + 1 = 2 * 1).symm 0 = Fin.castAdd 1 0 from Fin.ext rfl,
    show finCongr (by decide : 1 + 1 = 2 * 1).symm 1 = Fin.natAdd 1 0 from Fin.ext rfl,
    Matrix.skewBlock_castAdd_natAdd, twoBlockQCol_apply]

/-- **Equation `\label{qij}` (lines 326–335):** under `D`-compatibility of `u : Fin 2 → V` and
`I`, `Q_I(u 0, u 1) = intervalPathGF2 hD w I (u 0) (u 1)`. -/
theorem stembridgePathGF_two [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {u : Fin 2 → V} {I : Fin p → V}
    (hcomp : IsStembridgeDCompatible D u I) :
    stembridgePathGF hD w u I = intervalPathGF2 hD w I (u 0) (u 1) := by
  rw [stembridgePathGF_even hD w hcomp (n := 1) (by decide : 2 = 2 * 1),
    _root_.Matrix.pfaffian_fin_two]
  dsimp only [_root_.Matrix.submatrix_apply]
  rw [show finCongr (by decide : 2 = 2 * 1).symm 0 = 0 from Fin.ext rfl,
    show finCongr (by decide : 2 = 2 * 1).symm 1 = 1 from Fin.ext rfl,
    twoBlockQ_apply]

end StembridgeInterval

/-! ### 2. Section 3.1 Dual Remark (Lines 414–424): Non-Intersecting Paths `J → v` -/

section DualRemark

variable {V : Type*} {s q : ℕ}

/-- Dual `D`-compatibility of a totally ordered source interval `J` with `v` (lines 414–424). -/
def IsRevStembridgeDCompatible (D : _root_.Digraph V) (J : Fin q → V) (v : Fin s → V) : Prop :=
  ∀ ⦃b b' : Fin q⦄ ⦃j j' : Fin s⦄,
    b < b' → j' < j →
      ∀ (P : ArrowWalk D.AdjHom (J b) (v j)) (Q : ArrowWalk D.AdjHom (J b') (v j')),
        ¬ AreVertexDisjoint P Q

theorem isRevStembridgeDCompatible_def (D : _root_.Digraph V) (J : Fin q → V) (v : Fin s → V) :
    IsRevStembridgeDCompatible D J v =
      (∀ ⦃b b' : Fin q⦄ ⦃j j' : Fin s⦄,
        b < b' → j' < j →
          ∀ (P : ArrowWalk D.AdjHom (J b) (v j)) (Q : ArrowWalk D.AdjHom (J b') (v j')),
            ¬ AreVertexDisjoint P Q) := by rfl

theorem isRevStembridgeDCompatible_iff (D : _root_.Digraph V) (J : Fin q → V) (v : Fin s → V) :
    IsRevStembridgeDCompatible D J v ↔
      ∀ ⦃b b' : Fin q⦄ ⦃j j' : Fin s⦄,
        b < b' → j' < j →
          ∀ (P : ArrowWalk D.AdjHom (J b) (v j)) (Q : ArrowWalk D.AdjHom (J b') (v j')),
            ¬ AreVertexDisjoint P Q := by rfl

/-- `IsRevStembridgeDCompatible` coincides with `IsTwoBlockDCompatible` at `r = 0, p = 0`. -/
theorem isRevStembridgeDCompatible_iff_isTwoBlock (D : _root_.Digraph V)
    (J : Fin q → V) (v : Fin s → V) :
    IsRevStembridgeDCompatible D J v ↔
      IsTwoBlockDCompatible D (Fin.elim0 : Fin 0 → V) v (Fin.elim0 : Fin 0 → V) J := by
  rw [isRevStembridgeDCompatible_iff, isTwoBlockDCompatible_iff]
  constructor
  · intro h x x' y y' hx hy P Q
    rcases x with b | i; swap; · exact i.elim0
    rcases x' with b' | i'; swap; · exact i'.elim0
    rcases y with j | a; swap; · exact a.elim0
    rcases y' with j' | a'; swap; · exact a'.elim0
    exact h (twoBlockOrderLt_inl_inl (b := 0) b b' |>.mp hx)
      (twoBlockOrderLt_inl_inl (b := 0) j' j |>.mp hy) P Q
  · intro h b b' j j' hb hj P Q
    exact h (x := .inl b) (x' := .inl b') (y := .inl j) (y' := .inl j')
      (twoBlockOrderLt_inl_inl (b := 0) b b' |>.mpr hb)
      (twoBlockOrderLt_inl_inl (b := 0) j' j |>.mpr hj) P Q

/-- Non-intersecting path family in `𝒫₀(J; v)` (Dual Remark, lines 414–424). -/
structure RevStembridgePathFamily (D : _root_.Digraph V) (J : Fin q → V) (v : Fin s → V) where
  /-- Assigned source index `src j : Fin q` in `J`. -/
  src : Fin s → Fin q
  /-- Directed walk from `J (src j)` to `v j`. -/
  walk : ∀ j : Fin s, ArrowWalk D.AdjHom (J (src j)) (v j)
  /-- Pairwise vertex-disjointness of all `s` walks. -/
  disjoint : Pairwise fun j₁ j₂ ↦ AreVertexDisjoint (walk j₁) (walk j₂)

variable {D : _root_.Digraph V} {J : Fin q → V} {v : Fin s → V}

@[ext] theorem RevStembridgePathFamily.ext {F₁ F₂ : RevStembridgePathFamily D J v}
    (hs : F₁.src = F₂.src) (hw : HEq F₁.walk F₂.walk) : F₁ = F₂ := by
  cases F₁; cases F₂; cases hs; cases hw; rfl

/-- Multiplicative weight of a `RevStembridgePathFamily`. -/
def RevStembridgePathFamily.weight {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (F : RevStembridgePathFamily D J v) : R :=
  ∏ j : Fin s, pathWeight w (F.walk j)

theorem RevStembridgePathFamily.weight_def {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (F : RevStembridgePathFamily D J v) :
    F.weight w = ∏ j : Fin s, pathWeight w (F.walk j) := by rfl

/-- Finiteness of `RevStembridgePathFamily` on a finite acyclic digraph. -/
theorem finite_revStembridgePathFamily [Finite V] (hD : D.IsAcyclic)
    (J : Fin q → V) (v : Fin s → V) : Finite (RevStembridgePathFamily D J v) := by
  have hQ := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let W (c : Fin s → Fin q) := ∀ j : Fin s, ArrowWalk D.AdjHom (J (c j)) (v j)
  have hW (c) : Finite (W c) := @Pi.finite _ _ _ fun _ ↦ finite_arrowWalk_of_isAcyclic hQ _ _
  have hRaw : Finite (Σ c, W c) := @Finite.instSigma _ _ inferInstance hW
  refine @Finite.of_injective _ _ hRaw (fun F ↦ ⟨F.src, F.walk⟩) ?_
  rintro ⟨c₁, w₁, _⟩ ⟨c₂, w₂, _⟩ h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
  cases eq_of_heq h2; rfl

/-- Generating function `GF[𝒫₀(J; v)]` (Dual Remark, line 417). -/
noncomputable def revStembridgePathGF [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (J : Fin q → V) (v : Fin s → V) : R :=
  have := finite_revStembridgePathFamily hD J v
  @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (RevStembridgePathFamily D J v)))
    fun F ↦ F.weight w

theorem revStembridgePathGF_def [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (J : Fin q → V) (v : Fin s → V) :
    revStembridgePathGF hD w J v =
      (have := finite_revStembridgePathFamily hD J v;
        @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (RevStembridgePathFamily D J v)))
          fun F ↦ F.weight w) := by rfl

/-- Evaluation of `revStembridgePathGF` as a `Finset.univ` sum under any `Fintype` instance. -/
theorem revStembridgePathGF_eq_sum [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (J : Fin q → V) (v : Fin s → V)
    [Fintype (RevStembridgePathFamily D J v)] :
    revStembridgePathGF hD w J v = ∑ F : RevStembridgePathFamily D J v, F.weight w := by
  rw [revStembridgePathGF_def]; congr!

private lemma sumElim_elim0_inl {q : ℕ} (J : Fin q → V) (x : Fin q ⊕ Fin 0) :
    J (Sum.elim id Fin.elim0 x) = x.elim J Fin.elim0 := by
  cases x with
  | inl b => rfl
  | inr i => exact i.elim0

private lemma sumInl_sumElim_elim0 {q : ℕ} (x : Fin q ⊕ Fin 0) :
    Sum.inl (Sum.elim id Fin.elim0 x) = x := by
  cases x with
  | inl b => rfl
  | inr i => exact i.elim0

/-- Bijection between `RevStembridgePathFamily D J v` and `r = 0, p = 0` `TwoBlockPathFamily`. -/
def revStembridgePathEquivTwoBlock (D : _root_.Digraph V) (J : Fin q → V) (v : Fin s → V) :
    RevStembridgePathFamily D J v ≃
      TwoBlockPathFamily D (Fin.elim0 : Fin 0 → V) v (Fin.elim0 : Fin 0 → V) J where
  toFun F :=
    { endU := fun i ↦ Fin.elim0 i
      startV := Sum.inl ∘ F.src
      match_iff := fun i _ ↦ Fin.elim0 i
      walkU := fun i ↦ Fin.elim0 i
      walkV := F.walk
      walk_match := fun i _ ↦ Fin.elim0 i
      disjoint_walkU := fun i _ ↦ Fin.elim0 i
      disjoint_walkV := F.disjoint
      disjoint_walkU_walkV := fun i _ ↦ Fin.elim0 i }
  invFun P :=
    { src := fun j ↦ Sum.elim id Fin.elim0 (P.startV j)
      walk := fun j ↦ castWalk (sumElim_elim0_inl J (P.startV j)).symm rfl (P.walkV j)
      disjoint := fun j₁ j₂ hne ↦ by
        dsimp only
        rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
        exact P.disjoint_walkV hne }
  left_inv F := RevStembridgePathFamily.ext rfl (Function.hfunext rfl fun j₁ j₂ hj ↦ by
    obtain rfl : j₁ = j₂ := eq_of_heq hj
    dsimp only; exact heq_castWalk _ _ _)
  right_inv P := TwoBlockPathFamily.ext (funext fun i ↦ Fin.elim0 i)
    (funext fun j ↦ sumInl_sumElim_elim0 (P.startV j))
    (Function.hfunext rfl fun i _ _ ↦ Fin.elim0 i)
    (Function.hfunext rfl fun j₁ j₂ hj ↦ by
      obtain rfl : j₁ = j₂ := eq_of_heq hj
      dsimp only; exact heq_castWalk _ _ _)

private theorem revStembridgePathGF_eq_twoBlock [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (J : Fin q → V) (v : Fin s → V) (κ : TwoBlockParity)
    (hκ : ∀ F : RevStembridgePathFamily D J v,
      (revStembridgePathEquivTwoBlock D J v F).hasParity κ) :
    revStembridgePathGF hD w J v =
      twoBlockParityGF hD w (Fin.elim0 : Fin 0 → V) v (Fin.elim0 : Fin 0 → V) J κ := by
  classical
  let _ : Fintype (RevStembridgePathFamily D J v) :=
    @Fintype.ofFinite _ (finite_revStembridgePathFamily hD J v)
  let _ : Fintype (TwoBlockPathFamily D Fin.elim0 v Fin.elim0 J) :=
    @Fintype.ofFinite _ (finite_twoBlockPathFamily hD Fin.elim0 v Fin.elim0 J)
  rw [revStembridgePathGF_eq_sum, twoBlockParityGF_eq_sum_filter _ _ _ _ _ _ κ
      (fun P ↦ P.IsConsecutive ∧ P.hasParity κ) (fun _ ↦ Iff.rfl)]
  refine Finset.sum_bij (fun F _ ↦ revStembridgePathEquivTwoBlock D J v F)
    (fun F _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (TwoBlockPathFamily.isConsecutive_iff _).mpr ⟨0, Nat.zero_le _, fun i _ ↦ Fin.elim0 i⟩,
      hκ F⟩)
    (fun _ _ _ _ h ↦ (revStembridgePathEquivTwoBlock D J v).injective h)
    (fun P _ ↦ ⟨(revStembridgePathEquivTwoBlock D J v).symm P, Finset.mem_univ _,
      (revStembridgePathEquivTwoBlock D J v).apply_symm_apply P⟩)
    (fun F _ ↦ by
      rw [RevStembridgePathFamily.weight_def, TwoBlockPathFamily.weight_def]
      dsimp only [revStembridgePathEquivTwoBlock]; simp)

private lemma hasParity_revStembridgePath (F : RevStembridgePathFamily D J v) :
    (revStembridgePathEquivTwoBlock D J v F).unmatchedUCount = 0 ∧
      (revStembridgePathEquivTwoBlock D J v F).unmatchedVCount = s := by
  refine ⟨?_, ?_⟩
  · rw [TwoBlockPathFamily.unmatchedUCount_def]
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i)
  · rw [TwoBlockPathFamily.unmatchedVCount_def]
    rw [Finset.filter_true_of_mem (fun j _ ↦ by simp [revStembridgePathEquivTwoBlock]),
      Finset.card_fin]

/-- **Dual Remark (lines 414–424), even case (`s = 2 * n`):**
`GF[𝒫₀(J; v)] = Pf [Q̃_J(v^{(s+1-i)}, v^{(s+1-j)})]`. -/
theorem revStembridgePathGF_even [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {n : ℕ} {J : Fin q → V} {v : Fin s → V}
    (hcomp : IsRevStembridgeDCompatible D J v) (heven : s = 2 * n) :
    revStembridgePathGF hD w J v =
      ((twoBlockQtilde hD w v J).submatrix
        (finCongr heven.symm) (finCongr heven.symm)).pfaffian := by
  have hκ : ∀ F : RevStembridgePathFamily D J v,
      (revStembridgePathEquivTwoBlock D J v F).hasParity .ee := fun F ↦ by
    obtain ⟨hU, hV⟩ := hasParity_revStembridgePath F
    rw [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_ee, hU, hV]
    exact ⟨Even.zero, ⟨n, by omega⟩⟩
  rw [revStembridgePathGF_eq_twoBlock hD w J v .ee hκ,
    ← twoBlockMatrixEE_pfaffian_eq hD w
      ((isRevStembridgeDCompatible_iff_isTwoBlock D J v).mp hcomp)
      ((isTwoBlockDSeparated_iff).mpr fun i ↦ Fin.elim0 i) (by omega : 0 + s = 2 * n),
    twoBlockMatrixEE_def]
  congr 1; ext a b
  dsimp only [_root_.Matrix.submatrix_apply]
  have ha : finCongr (by omega : 0 + s = 2 * n).symm a = Fin.natAdd 0 (finCongr heven.symm a) :=
    Fin.ext (by simp)
  have hb : finCongr (by omega : 0 + s = 2 * n).symm b = Fin.natAdd 0 (finCongr heven.symm b) :=
    Fin.ext (by simp)
  rw [ha, hb, Matrix.skewBlock_natAdd_natAdd]

/-- **Dual Remark (lines 414–424), odd case (`s = 2 * n + 1`):**
`GF[𝒫₀(J; v)] = Pf [[Q̃_J(v^{(s+1-i)}, v^{(s+1-j)}), Q̃_J(v^{(s+1-i)})], [-Q̃_J(...)ᵀ, 0]]`. -/
theorem revStembridgePathGF_odd [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {n : ℕ} {J : Fin q → V} {v : Fin s → V}
    (hcomp : IsRevStembridgeDCompatible D J v) (hodd : s + 1 = 2 * (n + 1)) :
    revStembridgePathGF hD w J v =
      ((Matrix.skewBlock (twoBlockQtilde hD w v J) (twoBlockQtildeCol hD w v J) 0).submatrix
        (finCongr hodd.symm) (finCongr hodd.symm)).pfaffian := by
  have hκ : ∀ F : RevStembridgePathFamily D J v,
      (revStembridgePathEquivTwoBlock D J v F).hasParity .eo := fun F ↦ by
    obtain ⟨hU, hV⟩ := hasParity_revStembridgePath F
    rw [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_eo, hU, hV]
    exact ⟨Even.zero, ⟨n, by omega⟩⟩
  rw [revStembridgePathGF_eq_twoBlock hD w J v .eo hκ,
    ← twoBlockMatrixEO_pfaffian_eq hD w
      ((isRevStembridgeDCompatible_iff_isTwoBlock D J v).mp hcomp)
      ((isTwoBlockDSeparated_iff).mpr fun i ↦ Fin.elim0 i) (by omega : 0 + (s + 1) = 2 * (n + 1)),
    twoBlockMatrixEO_def]
  congr 1; ext a b
  dsimp only [_root_.Matrix.submatrix_apply]
  have ha : finCongr (by omega : 0 + (s + 1) = 2 * (n + 1)).symm a =
      Fin.natAdd 0 (finCongr hodd.symm a) := Fin.ext (by simp)
  have hb : finCongr (by omega : 0 + (s + 1) = 2 * (n + 1)).symm b =
      Fin.natAdd 0 (finCongr hodd.symm b) := Fin.ext (by simp)
  rw [ha, hb, Matrix.skewBlock_natAdd_natAdd]

/-- **Dual Remark 1-vertex formula (line 421):** for `v : Fin 1 → V`,
`GF[𝒫₀(J; v)] = Q̃_J(v 0) = revIntervalPathGF1 hD w J (v 0)`. -/
theorem revStembridgePathGF_single [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (J : Fin q → V) (v : Fin 1 → V) :
    revStembridgePathGF hD w J v = revIntervalPathGF1 hD w J (v 0) := by
  have hcomp : IsRevStembridgeDCompatible D J v := fun _ _ j j' _ hj' ↦
    (hj'.ne (Subsingleton.elim j' j)).elim
  rw [revStembridgePathGF_odd hD w hcomp (n := 0) (by decide : 1 + 1 = 2 * (0 + 1)),
    _root_.Matrix.pfaffian_fin_two]
  dsimp only [_root_.Matrix.submatrix_apply]
  rw [show finCongr (by decide : 1 + 1 = 2 * 1).symm 0 = Fin.castAdd 1 0 from Fin.ext rfl,
    show finCongr (by decide : 1 + 1 = 2 * 1).symm 1 = Fin.natAdd 1 0 from Fin.ext rfl,
    Matrix.skewBlock_castAdd_natAdd, twoBlockQtildeCol_apply, show (0 : Fin 1).rev = 0 from rfl]

/-- **Dual Remark 2-vertex formula (line 421):** under `D`-compatibility of `J` and `v : Fin 2 → V`,
`GF[𝒫₀(J; v)] = Q̃_J(v 1, v 0) = revIntervalPathGF2 hD w J (v 1) (v 0)`. -/
theorem revStembridgePathGF_two [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {J : Fin q → V} {v : Fin 2 → V}
    (hcomp : IsRevStembridgeDCompatible D J v) :
    revStembridgePathGF hD w J v = revIntervalPathGF2 hD w J (v 1) (v 0) := by
  rw [revStembridgePathGF_even hD w hcomp (n := 1) (by decide : 2 = 2 * 1),
    _root_.Matrix.pfaffian_fin_two]
  dsimp only [_root_.Matrix.submatrix_apply]
  rw [show finCongr (by decide : 2 = 2 * 1).symm 0 = 0 from Fin.ext rfl,
    show finCongr (by decide : 2 = 2 * 1).symm 1 = 1 from Fin.ext rfl,
    twoBlockQtilde_apply, show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl]

end DualRemark

end PathPfaffians
end Papers.arxiv_2404_00281
