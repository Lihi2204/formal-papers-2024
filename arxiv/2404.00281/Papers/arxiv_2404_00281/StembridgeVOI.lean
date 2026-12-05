/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.TwoBlockPfaffians

/-!
# Stembridge's Second Theorem: Non-Intersecting Paths `u → v ⊕ I` (Section 3.2)

Formalization of Section 3.2 (`\label{voi}`, lines 449–545) of Zong-Jun Yao and
Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and applications into
skew-orthogonal polynomials* (`arXiv:2404.00281`,
`stembridge_Mar29.tex`), obtained by specializing
`TwoBlockPfaffians` at empty `J` (`q = 0`).

## Main declarations

* `IsStembridgeVOIDCompatible`, `isStembridgeVOIDCompatible_iff_isTwoBlockDCompatible`,
  `isStembridgeVOIDCompatible_elim0_iff_isDCompatible`, `isTwoBlockDSeparated_elim0`:
  `D`-compatibility and automatic `D`-separation for `u → v ⊕ I`.
* `StembridgeVOIFamily`, `StembridgeVOIFamily.weight`, `finite_stembridgeVOIFamily`,
  `stembridgeVOIGF`, `stembridgeVOIEquivTwoBlock`: non-intersecting path families
  `𝒫₀(u; v ⊕ I)` (`s ≤ r`) and their generating function.
* `stembridgeVOIGF_even`, `stembridgeVOIGF_odd`: Theorem `\label{stem2}` for even and odd `r + s`.
* `stembridgeVOIGF_uAug_eq`: odd-order auxiliary vertex `u*` augmentation (lines 536–542).
* `stembridgeVOIGF_lgv_eq_det`: LGV determinant degeneration at `p = 0, r = s` (lines 544–545).

## Source correspondence

From `stembridge_Mar29.tex` Section 3.2:
* Lines 451–456: `IsStembridgeVOIDCompatible`, `StembridgeVOIFamily`.
* Lines 458–498: `stembridgeVOIGF_even`,
  `stembridgeVOIGF_odd`.
* Lines 536–545: `stembridgeVOIGF_uAug_eq`, `stembridgeVOIGF_lgv_eq_det`.

## Formalization Notes

None for Section 3.2.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. Section 3.2: Non-Intersecting Paths `u → v ⊕ I` -/

section StembridgeVOI

variable {V : Type*} {r s p : ℕ}

/-- `D`-compatibility of `u` with the concatenated target `v ⊕ I`: `v` precedes
`I`, and every `(i < i', y' < y)` pair of walks `(u i → y, u i' → y')` must intersect. -/
def IsStembridgeVOIDCompatible (D : _root_.Digraph V) (u : Fin r → V) (v : Fin s → V)
    (I : Fin p → V) : Prop :=
  ∀ ⦃i i' : Fin r⦄ ⦃y y' : Fin s ⊕ Fin p⦄,
    i < i' → twoBlockOrderLt y' y →
      ∀ (P : ArrowWalk D.AdjHom (u i) (y.elim v I))
        (Q : ArrowWalk D.AdjHom (u i') (y'.elim v I)), ¬ AreVertexDisjoint P Q

theorem isStembridgeVOIDCompatible_def (D : _root_.Digraph V) (u : Fin r → V) (v : Fin s → V)
    (I : Fin p → V) :
    IsStembridgeVOIDCompatible D u v I =
      (∀ ⦃i i' : Fin r⦄ ⦃y y' : Fin s ⊕ Fin p⦄,
        i < i' → twoBlockOrderLt y' y →
          ∀ (P : ArrowWalk D.AdjHom (u i) (y.elim v I))
            (Q : ArrowWalk D.AdjHom (u i') (y'.elim v I)), ¬ AreVertexDisjoint P Q) := by rfl

theorem isStembridgeVOIDCompatible_iff (D : _root_.Digraph V) (u : Fin r → V) (v : Fin s → V)
    (I : Fin p → V) :
    IsStembridgeVOIDCompatible D u v I ↔
      ∀ ⦃i i' : Fin r⦄ ⦃y y' : Fin s ⊕ Fin p⦄,
        i < i' → twoBlockOrderLt y' y →
          ∀ (P : ArrowWalk D.AdjHom (u i) (y.elim v I))
            (Q : ArrowWalk D.AdjHom (u i') (y'.elim v I)), ¬ AreVertexDisjoint P Q := by rfl

/-- `IsStembridgeVOIDCompatible` coincides with `IsTwoBlockDCompatible` at `J = Fin.elim0`. -/
theorem isStembridgeVOIDCompatible_iff_isTwoBlockDCompatible (D : _root_.Digraph V)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) :
    IsStembridgeVOIDCompatible D u v I ↔
      IsTwoBlockDCompatible D u v I (Fin.elim0 : Fin 0 → V) := by
  rw [isStembridgeVOIDCompatible_iff, isTwoBlockDCompatible_iff]
  constructor
  · intro h x x' y y' hx hy P Q
    rcases x with b | i; · exact b.elim0
    rcases x' with b' | i'; · exact b'.elim0
    exact h (twoBlockOrderLt_inr_inr (a := 0) i i' |>.mp hx) hy P Q
  · intro h i i' y y' hii' hy P Q
    exact h (x := .inr i) (x' := .inr i') (twoBlockOrderLt_inr_inr (a := 0) i i' |>.mpr hii')
      hy P Q

/-- At `p = 0` (`I = Fin.elim0`), `IsStembridgeVOIDCompatible` coincides with
`Digraph.IsDCompatible`. -/
theorem isStembridgeVOIDCompatible_elim0_iff_isDCompatible (D : _root_.Digraph V)
    (u v : Fin s → V) :
    IsStembridgeVOIDCompatible D u v (Fin.elim0 : Fin 0 → V) ↔ Digraph.IsDCompatible D u v := by
  rw [isStembridgeVOIDCompatible_iff, Digraph.isDCompatible_iff]
  constructor
  · intro h i i' j j' hii' hjj' P Q
    exact h (y := .inl j) (y' := .inl j') hii' (by simp [hjj']) P Q
  · intro h i i' y y' hii' hy P Q
    rcases y with j | b; swap; · exact b.elim0
    rcases y' with j' | b'; swap; · exact b'.elim0
    exact h hii' (by simpa using hy) P Q

/-- `IsTwoBlockDSeparated` holds automatically when `J = Fin.elim0`. -/
theorem isTwoBlockDSeparated_elim0 (D : _root_.Digraph V)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) :
    IsTwoBlockDSeparated D u v I (Fin.elim0 : Fin 0 → V) :=
  (isTwoBlockDSeparated_iff).mpr fun _ _ b ↦ b.elim0

/-- Non-intersecting path family in `𝒫₀(u; v ⊕ I)` (Definition, lines 454–456): for `i < s`
the walk goes `u i → v i`, and for `s ≤ i` it goes `u i → I (dest (i - s))`. -/
structure StembridgeVOIFamily (D : _root_.Digraph V) (hs : s ≤ r)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) where
  /-- Target index in `I` for each `u i` with `s ≤ i.1`. -/
  dest : Fin (r - s) → Fin p
  /-- Directed walk starting at `u i`. -/
  walk : ∀ i : Fin r, ArrowWalk D.AdjHom (u i)
    (if h : i.1 < s then v ⟨i.1, h⟩ else I (dest ⟨i.1 - s, by omega⟩))
  /-- Pairwise vertex-disjointness of all `r` walks. -/
  disjoint : Pairwise fun i₁ i₂ ↦ AreVertexDisjoint (walk i₁) (walk i₂)

section VOIFamilyProps

variable {D : _root_.Digraph V} {hs : s ≤ r} {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}

@[ext] theorem StembridgeVOIFamily.ext {F₁ F₂ : StembridgeVOIFamily D hs u v I}
    (hd : F₁.dest = F₂.dest) (hw : HEq F₁.walk F₂.walk) : F₁ = F₂ := by
  cases F₁; cases F₂; cases hd; cases hw; rfl

/-- Multiplicative weight of a `StembridgeVOIFamily`. -/
def StembridgeVOIFamily.weight {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (F : StembridgeVOIFamily D hs u v I) : R :=
  ∏ i : Fin r, pathWeight w (F.walk i)

theorem StembridgeVOIFamily.weight_def {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (F : StembridgeVOIFamily D hs u v I) :
    F.weight w = ∏ i : Fin r, pathWeight w (F.walk i) := by rfl

/-- Finiteness of `StembridgeVOIFamily` on a finite acyclic digraph. -/
theorem finite_stembridgeVOIFamily [Finite V] (hD : D.IsAcyclic) (hs : s ≤ r)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) :
    Finite (StembridgeVOIFamily D hs u v I) := by
  have hQ := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let W (d : Fin (r - s) → Fin p) := ∀ i : Fin r,
    ArrowWalk D.AdjHom (u i) (if h : i.1 < s then v ⟨i.1, h⟩ else I (d ⟨i.1 - s, by omega⟩))
  have hW (d) : Finite (W d) := @Pi.finite _ _ _ fun _ ↦ finite_arrowWalk_of_isAcyclic hQ _ _
  have hRaw : Finite (Σ d, W d) := @Finite.instSigma _ _ inferInstance hW
  refine @Finite.of_injective _ _ hRaw (fun F ↦ ⟨F.dest, F.walk⟩) ?_
  rintro ⟨d₁, w₁, _⟩ ⟨d₂, w₂, _⟩ h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
  cases eq_of_heq h2; rfl

/-- Generating function `GF[𝒫₀(u; v ⊕ I)]` over `StembridgeVOIFamily`. -/
noncomputable def stembridgeVOIGF [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (hs : s ≤ r)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) : R :=
  have := finite_stembridgeVOIFamily hD hs u v I
  @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (StembridgeVOIFamily D hs u v I)))
    fun F ↦ F.weight w

theorem stembridgeVOIGF_def [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (hs : s ≤ r)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) :
    stembridgeVOIGF hD w hs u v I =
      (have := finite_stembridgeVOIFamily hD hs u v I;
        @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (StembridgeVOIFamily D hs u v I)))
          fun F ↦ F.weight w) := by rfl

/-- Evaluation of `stembridgeVOIGF` as a `Finset.univ` sum under any `Fintype` instance. -/
theorem stembridgeVOIGF_eq_sum [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (hs : s ≤ r)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V)
    [Fintype (StembridgeVOIFamily D hs u v I)] :
    stembridgeVOIGF hD w hs u v I = ∑ F : StembridgeVOIFamily D hs u v I, F.weight w := by
  rw [stembridgeVOIGF_def]; congr!

end VOIFamilyProps

section VOIBijection

variable {V : Type*} {r s p : ℕ} {D : _root_.Digraph V}
  {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}

private lemma consecutive_elim0_spec (P : TwoBlockPathFamily D u v I (Fin.elim0 : Fin 0 → V))
    (hcons : P.IsConsecutive) :
    ∀ (i : Fin r) (j : Fin s), P.endU i = .inr j ↔ i.1 < s ∧ j.1 = i.1 := by
  obtain ⟨k, hkm, hk⟩ := (TwoBlockPathFamily.isConsecutive_iff P).mp hcons
  have hks : k = s := by
    by_cases hs0 : s = 0
    · subst hs0; exact Nat.le_zero.mp (le_trans hkm (min_le_right _ _))
    · let j0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs0⟩
      rcases hV : P.startV j0 with b | i0
      · exact b.elim0
      · obtain ⟨_, hi0⟩ := (hk i0 j0).mp ((P.match_iff i0 j0).mpr hV)
        have hle : k ≤ s := le_trans hkm (min_le_right _ _)
        dsimp only [j0] at hi0; omega
  subst hks
  intro i j; simpa [Nat.sub_self] using hk i j

private lemma endU_elim0_isLeft_of_ge (P : TwoBlockPathFamily D u v I (Fin.elim0 : Fin 0 → V))
    (hcons : P.IsConsecutive) {i : Fin r} (hi : s ≤ i.1) : (P.endU i).isLeft = true := by
  rcases hU : P.endU i with a | j
  · rfl
  · exact absurd ((consecutive_elim0_spec P hcons i j).mp hU).1 (not_lt.mpr hi)

private def voiEndU {r s p : ℕ} (d : Fin (r - s) → Fin p) (i : Fin r) : Fin p ⊕ Fin s :=
  if h : i.1 < s then .inr ⟨i.1, h⟩ else .inl (d ⟨i.1 - s, by omega⟩)

private lemma voiEndU_elim (d : Fin (r - s) → Fin p) (i : Fin r) :
    (voiEndU d i).elim I v =
      if h : i.1 < s then v ⟨i.1, h⟩ else I (d ⟨i.1 - s, by omega⟩) := by
  dsimp only [voiEndU]; split_ifs <;> rfl

private lemma startV_elim0_eq (hs : s ≤ r)
    (P : TwoBlockPathFamily D u v I (Fin.elim0 : Fin 0 → V))
    (hcons : P.IsConsecutive) (j : Fin s) :
    P.startV j = .inr ⟨j.1, lt_of_lt_of_le j.isLt hs⟩ := by
  rcases hV : P.startV j with b | i
  · exact b.elim0
  · obtain ⟨_, hj⟩ := (consecutive_elim0_spec P hcons i j).mp ((P.match_iff i j).mpr hV)
    exact congrArg Sum.inr (Fin.ext hj.symm)

private lemma sumElim_elim0_inr (u : Fin r → V) (i : Fin r) :
    (Sum.inr i : Fin 0 ⊕ Fin r).elim Fin.elim0 u = u i := rfl

private lemma voi_walk_heq {hs : s ≤ r} (F : StembridgeVOIFamily D hs u v I)
    {i : Fin r} {j : Fin s} (h : i.1 = j.1) :
    F.walk i ≍ F.walk ⟨j.1, lt_of_lt_of_le j.isLt hs⟩ := by
  obtain rfl : i = ⟨j.1, lt_of_lt_of_le j.isLt hs⟩ := Fin.ext h
  rfl

private def voiToTwoBlock {hs : s ≤ r} (F : StembridgeVOIFamily D hs u v I) :
    {P : TwoBlockPathFamily D u v I (Fin.elim0 : Fin 0 → V) // P.IsConsecutive} :=
  ⟨{ endU := voiEndU F.dest
     startV := fun j ↦ .inr ⟨j.1, lt_of_lt_of_le j.isLt hs⟩
     match_iff := fun i j ↦ by
       dsimp only [voiEndU]; split_ifs with hi
       · simp [Fin.ext_iff, eq_comm]
       · simp only [false_iff, Sum.inr.injEq, Fin.ext_iff]; omega
     walkU := fun i ↦ castWalk rfl (voiEndU_elim F.dest i).symm (F.walk i)
     walkV := fun j ↦ castWalk (sumElim_elim0_inr u ⟨j.1, lt_of_lt_of_le j.isLt hs⟩).symm
       (by simp [j.isLt]) (F.walk ⟨j.1, lt_of_lt_of_le j.isLt hs⟩)
     walk_match := fun i j h ↦ by
       dsimp only [voiEndU] at h; split_ifs at h with hi
       have hij : i.1 = j.1 := congrArg Fin.val (Sum.inr.inj h)
       change castWalk _ _ (F.walk i) ≍ castWalk _ _ (F.walk ⟨j.1, lt_of_lt_of_le j.isLt hs⟩)
       exact (heq_castWalk _ _ _).trans ((voi_walk_heq F hij).trans (heq_castWalk _ _ _).symm)
     disjoint_walkU := fun i₁ i₂ hne ↦ by
       dsimp only
       rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
       exact F.disjoint hne
     disjoint_walkV := fun j₁ j₂ hne ↦ by
       dsimp only
       rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
       exact @F.disjoint ⟨j₁.1, lt_of_lt_of_le j₁.isLt hs⟩ ⟨j₂.1, lt_of_lt_of_le j₂.isLt hs⟩
         fun heq ↦ hne (Fin.ext (congrArg (@Fin.val r) heq))
     disjoint_walkU_walkV := fun i j hne ↦ by
       dsimp only
       rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
       exact F.disjoint fun heq ↦ hne (by
         have hval : i.1 = j.1 := congrArg Fin.val heq
         dsimp only [voiEndU]
         simp [hval, j.isLt]) },
   (TwoBlockPathFamily.isConsecutive_iff _).mpr ⟨s, le_min hs le_rfl, fun i j ↦ by
     dsimp only [voiEndU]; split_ifs with hi
     · simp [hi, Fin.ext_iff, eq_comm]
     · simp [hi]⟩⟩

private lemma endU_elim0_eq_inl_getLeft (P : TwoBlockPathFamily D u v I (Fin.elim0 : Fin 0 → V))
    (hcons : P.IsConsecutive) {i k : Fin r} (hik : k = i) (hi : s ≤ k.1) :
    (P.endU i).elim I v =
      I ((P.endU k).getLeft (endU_elim0_isLeft_of_ge P hcons hi)) := by
  subst hik
  have hget := Sum.inl_getLeft _ (endU_elim0_isLeft_of_ge P hcons hi)
  conv_lhs => rw [← hget]
  rfl

private def twoBlockToVOI {hs : s ≤ r}
    (P : {P : TwoBlockPathFamily D u v I (Fin.elim0 : Fin 0 → V) // P.IsConsecutive}) :
    StembridgeVOIFamily D hs u v I where
  dest k := (P.1.endU ⟨s + k.1, by omega⟩).getLeft
    (endU_elim0_isLeft_of_ge P.1 P.2 (by simp))
  walk i := castWalk rfl (by
    split_ifs with hi
    · rw [(consecutive_elim0_spec P.1 P.2 i ⟨i.1, hi⟩).mpr ⟨hi, rfl⟩]; rfl
    · exact endU_elim0_eq_inl_getLeft P.1 P.2 (Fin.ext (by dsimp; omega)) (by simp)) (P.1.walkU i)
  disjoint i₁ i₂ hne := by
    dsimp only
    rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
    exact P.1.disjoint_walkU hne

/-- Weight-preserving bijection between `StembridgeVOIFamily` and consecutive two-block path
families with `J = Fin.elim0`. -/
def stembridgeVOIEquivTwoBlock (D : _root_.Digraph V) (hs : s ≤ r)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) :
    StembridgeVOIFamily D hs u v I ≃
      {P : TwoBlockPathFamily D u v I (Fin.elim0 : Fin 0 → V) // P.IsConsecutive} where
  toFun := voiToTwoBlock
  invFun := twoBlockToVOI
  left_inv F := by
    apply StembridgeVOIFamily.ext
    · ext k; dsimp only [twoBlockToVOI, voiToTwoBlock, voiEndU]
      simp [show ¬ s + k.1 < s by omega]
    · refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_; cases eq_of_heq hi
      dsimp only [twoBlockToVOI, voiToTwoBlock]
      exact (heq_castWalk _ _ _).trans (heq_castWalk _ _ _)
  right_inv P := by
    apply Subtype.ext; apply TwoBlockPathFamily.ext
    · ext i; dsimp only [voiToTwoBlock, twoBlockToVOI, voiEndU]
      split_ifs with hi
      · exact ((consecutive_elim0_spec P.1 P.2 i ⟨i.1, hi⟩).mpr ⟨hi, rfl⟩).symm
      · have hidx : (⟨s + (i.1 - s), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
        have _ := endU_elim0_isLeft_of_ge P.1 P.2 (not_lt.mp hi)
        simp [hidx]
    · ext j; dsimp only [voiToTwoBlock]; exact (startV_elim0_eq hs P.1 P.2 j).symm
    · refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_; cases eq_of_heq hi
      dsimp only [voiToTwoBlock, twoBlockToVOI]
      exact (heq_castWalk _ _ _).trans (heq_castWalk _ _ _)
    · refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_; cases eq_of_heq hj
      dsimp only [voiToTwoBlock, twoBlockToVOI]
      let i₀ : Fin r := ⟨j₁.1, lt_of_lt_of_le j₁.isLt hs⟩
      have hU : P.1.endU i₀ = .inr j₁ :=
        (consecutive_elim0_spec P.1 P.2 i₀ j₁).mpr ⟨j₁.isLt, rfl⟩
      exact (heq_castWalk _ _ _).trans ((heq_castWalk _ _ _).trans (P.1.walk_match i₀ j₁ hU))

@[simp] theorem weight_stembridgeVOIEquivTwoBlock {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R) {hs : s ≤ r} (F : StembridgeVOIFamily D hs u v I) :
    (stembridgeVOIEquivTwoBlock D hs u v I F).1.weight w = F.weight w := by
  rw [TwoBlockPathFamily.weight_def, StembridgeVOIFamily.weight_def]
  have hV : ∏ j : Fin s, (if ((stembridgeVOIEquivTwoBlock D hs u v I F).1.startV j).isLeft then
      pathWeight w ((stembridgeVOIEquivTwoBlock D hs u v I F).1.walkV j) else 1) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ by simp [stembridgeVOIEquivTwoBlock, voiToTwoBlock]
  rw [hV, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact pathWeight_castWalk w rfl _ (F.walk i)

private lemma hasParity_voiToTwoBlock {hs : s ≤ r} (F : StembridgeVOIFamily D hs u v I) :
    (stembridgeVOIEquivTwoBlock D hs u v I F).1.unmatchedUCount = r - s ∧
      (stembridgeVOIEquivTwoBlock D hs u v I F).1.unmatchedVCount = 0 := by
  refine ⟨?_, ?_⟩
  · rw [TwoBlockPathFamily.unmatchedUCount_def]
    have hcard : (Finset.univ.filter fun i : Fin r ↦
        ((stembridgeVOIEquivTwoBlock D hs u v I F).1.endU i).isLeft) =
        Finset.univ.filter fun i : Fin r ↦ s ≤ i.1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (voiEndU F.dest i).isLeft = true ↔ s ≤ i.1
      dsimp only [voiEndU]; split_ifs <;> simp <;> omega
    rw [hcard]
    refine (Finset.card_bij (fun i hi ↦ (⟨i.1 - s, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (r - s)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun k _ ↦ ⟨⟨s + k.1, by omega⟩, by simp, Fin.ext (by simp)⟩)).trans
      (Finset.card_fin (r - s))
  · rw [TwoBlockPathFamily.unmatchedVCount_def]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by
      simp [stembridgeVOIEquivTwoBlock, voiToTwoBlock])

private theorem stembridgeVOIGF_eq_twoBlockParityGF [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R) (hs : s ≤ r)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (κ : TwoBlockParity)
    (hκ : ∀ F : StembridgeVOIFamily D hs u v I,
      (stembridgeVOIEquivTwoBlock D hs u v I F).1.hasParity κ) :
    stembridgeVOIGF hD w hs u v I = twoBlockParityGF hD w u v I (Fin.elim0 : Fin 0 → V) κ := by
  classical
  let _ : Fintype (StembridgeVOIFamily D hs u v I) :=
    @Fintype.ofFinite _ (finite_stembridgeVOIFamily hD hs u v I)
  let _ : Fintype (TwoBlockPathFamily D u v I (Fin.elim0 : Fin 0 → V)) :=
    @Fintype.ofFinite _ (finite_twoBlockPathFamily hD u v I Fin.elim0)
  rw [stembridgeVOIGF_eq_sum, twoBlockParityGF_eq_sum_filter _ _ _ _ _ _ κ
      (fun P ↦ P.IsConsecutive ∧ P.hasParity κ) (fun _ ↦ Iff.rfl)]
  refine Finset.sum_bij (fun F _ ↦ (stembridgeVOIEquivTwoBlock D hs u v I F).1)
    (fun F _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (stembridgeVOIEquivTwoBlock D hs u v I F).2, hκ F⟩)
    (fun F₁ _ F₂ _ h ↦ (stembridgeVOIEquivTwoBlock D hs u v I).injective (Subtype.ext h))
    (fun P hP ↦ ⟨(stembridgeVOIEquivTwoBlock D hs u v I).symm ⟨P, (Finset.mem_filter.mp hP).2.1⟩,
      Finset.mem_univ _,
      congrArg Subtype.val ((stembridgeVOIEquivTwoBlock D hs u v I).apply_symm_apply ⟨P, _⟩)⟩)
    (fun F _ ↦ (weight_stembridgeVOIEquivTwoBlock w F).symm)

/-- **Theorem `\label{stem2}`, even case (`Even (r + s)`):**
`GF[𝒫₀(u; v ⊕ I)] = Pf [[Q_I, H], [-Hᵀ, 0]]`. -/
theorem stembridgeVOIGF_even [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {hs : s ≤ r}
    {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    (hcomp : IsStembridgeVOIDCompatible D u v I) {M : ℕ} (heven : r + s = 2 * M) :
    stembridgeVOIGF hD w hs u v I =
      ((Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockH hD w u v)
          (0 : _root_.Matrix (Fin s) (Fin s) R)).submatrix
        (finCongr heven.symm) (finCongr heven.symm)).pfaffian := by
  have hκ : ∀ F : StembridgeVOIFamily D hs u v I,
      (stembridgeVOIEquivTwoBlock D hs u v I F).1.hasParity .ee := fun F ↦ by
    obtain ⟨hU, hV⟩ := hasParity_voiToTwoBlock F
    rw [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_ee, hU, hV]
    exact ⟨Nat.even_iff.mpr (by omega), Even.zero⟩
  rw [stembridgeVOIGF_eq_twoBlockParityGF hD w hs u v I .ee hκ,
    ← twoBlockMatrixEE_pfaffian_eq hD w
      ((isStembridgeVOIDCompatible_iff_isTwoBlockDCompatible D u v I).mp hcomp)
      (isTwoBlockDSeparated_elim0 D u v I) heven,
    twoBlockMatrixEE_def, twoBlockQtilde_elim0]

/-- **Theorem `\label{stem2}`, odd case (`Odd (r + s)`):**
`GF[𝒫₀(u; v ⊕ I)] = Pf [[Q_I, Q_I_col, H], [-Q_I_colᵀ, 0, 0], [-Hᵀ, 0, 0]]`. -/
theorem stembridgeVOIGF_odd [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {hs : s ≤ r}
    {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    (hcomp : IsStembridgeVOIDCompatible D u v I) {M : ℕ} (hodd : (r + 1) + s = 2 * M) :
    stembridgeVOIGF hD w hs u v I =
      ((Matrix.skewBlock
          (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
          (uBorderMatrix (twoBlockH hD w u v))
          (0 : _root_.Matrix (Fin s) (Fin s) R)).submatrix
        (finCongr hodd.symm) (finCongr hodd.symm)).pfaffian := by
  have hκ : ∀ F : StembridgeVOIFamily D hs u v I,
      (stembridgeVOIEquivTwoBlock D hs u v I F).1.hasParity .oe := fun F ↦ by
    obtain ⟨hU, hV⟩ := hasParity_voiToTwoBlock F
    rw [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_oe, hU, hV]
    exact ⟨Nat.odd_iff.mpr (by omega), Even.zero⟩
  rw [stembridgeVOIGF_eq_twoBlockParityGF hD w hs u v I .oe hκ,
    ← twoBlockMatrixOE_pfaffian_eq hD w
      ((isStembridgeVOIDCompatible_iff_isTwoBlockDCompatible D u v I).mp hcomp)
      (isTwoBlockDSeparated_elim0 D u v I) hodd,
    twoBlockMatrixOE_def, twoBlockQtilde_elim0]

/-- **Section 3.2 odd-case augmentation (`u*`, lines 536–542):**
adding an isolated trailing vertex `none` to both `u` and `I` preserves `GF[𝒫₀(u; v ⊕ I)]`. -/
theorem stembridgeVOIGF_uAug_eq [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) (hs : s ≤ r)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (hodd : Odd (r + s)) :
    stembridgeVOIGF (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (Nat.le_succ_of_le hs)
        (uAugU u) (Option.some ∘ v) (uAugI I) =
      stembridgeVOIGF hD w hs u v I := by
  have hκ1 : ∀ F : StembridgeVOIFamily (auxDigraph D) (Nat.le_succ_of_le hs)
        (uAugU u) (Option.some ∘ v) (uAugI I),
      (stembridgeVOIEquivTwoBlock (auxDigraph D) (Nat.le_succ_of_le hs)
        (uAugU u) (Option.some ∘ v) (uAugI I) F).1.hasParity .ee := fun F ↦ by
    obtain ⟨hU, hV⟩ := hasParity_voiToTwoBlock F
    rw [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_ee, hU, hV]
    obtain ⟨t, ht⟩ := hodd
    exact ⟨Nat.even_iff.mpr (by omega), Even.zero⟩
  have hκ2 : ∀ F : StembridgeVOIFamily D hs u v I,
      (stembridgeVOIEquivTwoBlock D hs u v I F).1.hasParity .oe := fun F ↦ by
    obtain ⟨hU, hV⟩ := hasParity_voiToTwoBlock F
    rw [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_oe, hU, hV]
    obtain ⟨t, ht⟩ := hodd
    exact ⟨Nat.odd_iff.mpr (by omega), Even.zero⟩
  rw [stembridgeVOIGF_eq_twoBlockParityGF (auxDigraph_isAcyclic hD) (auxEdgeWeight w) _ _ _ _
        .ee hκ1,
    stembridgeVOIGF_eq_twoBlockParityGF hD w _ _ _ _ .oe hκ2]
  have hcomp_eq : (Option.some ∘ (Fin.elim0 : Fin 0 → V)) = (Fin.elim0 : Fin 0 → Option V) :=
    funext fun i ↦ Fin.elim0 i
  rw [← hcomp_eq]
  exact twoBlockParityGF_uAug_ee_eq_oe hD w u v I (Fin.elim0 : Fin 0 → V)

/-- **Section 3.2 LGV degeneration (lines 544–545):** when `p = 0` and `r = s`,
`stembridgeVOIGF` reduces to the LGV determinant `det [h(u i, v j)]`. -/
theorem stembridgeVOIGF_lgv_eq_det [Finite V] (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {u v : Fin s → V}
    (hcomp : IsStembridgeVOIDCompatible D u v (Fin.elim0 : Fin 0 → V)) :
    stembridgeVOIGF hD w le_rfl u v (Fin.elim0 : Fin 0 → V) =
      (_root_.Matrix.of fun i j : Fin s ↦
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u i) (v j)).det := by
  have heven : s + s = 2 * s := (two_mul s).symm
  rw [stembridgeVOIGF_even hD w hcomp heven]
  let H : _root_.Matrix (Fin s) (Fin s) R := _root_.Matrix.of fun i j : Fin s ↦
    totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u i) (v j)
  have hQ0 : twoBlockQ hD w u (Fin.elim0 : Fin 0 → V) = 0 := by
    ext i j; simp [intervalPathGF2_def]
  have hH : twoBlockH hD w u v = H.submatrix id Fin.revPerm := by
    ext i j; simp [H]
  have hpf := Matrix.pfaffian_skewBlock_zero_diag_rev H
  rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      ((Matrix.IsAlternating.skewBlock _root_.Matrix.isAlternating_zero
        (H.submatrix id Fin.revPerm) _root_.Matrix.isAlternating_zero).submatrix
        (finCongr (two_mul s)))] at hpf
  have hmat : ((Matrix.skewBlock (twoBlockQ hD w u (Fin.elim0 : Fin 0 → V))
      (twoBlockH hD w u v) (0 : _root_.Matrix (Fin s) (Fin s) R)).submatrix
      (finCongr heven.symm) (finCongr heven.symm)) =
      ((Matrix.skewBlock (0 : _root_.Matrix (Fin s) (Fin s) R) (H.submatrix id Fin.revPerm)
      (0 : _root_.Matrix (Fin s) (Fin s) R)).submatrix
      (finCongr (two_mul s)) (finCongr (two_mul s))) := by
    ext a b; simp only [_root_.Matrix.submatrix_apply, hQ0, hH]
  rw [hmat, hpf]

end VOIBijection

end StembridgeVOI

end PathPfaffians
end Papers.arxiv_2404_00281
