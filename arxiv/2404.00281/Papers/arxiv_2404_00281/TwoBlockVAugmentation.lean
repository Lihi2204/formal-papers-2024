/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.TwoBlockUAugmentation

/-!
# `v`-Side Digraph Augmentation and Odd-`v` Parity Reductions

Section 4.1 (`\label{thm4.3}`, `stembridge_Mar29.tex`, lines 691–706) `v`-side `cons` vertex
augmentation (`vAugV`, `vAugJ`) for Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path
explanation for block Pfaffians and applications into skew-orthogonal polynomials*
(`arXiv:2404.00281v1`):

1. **`cons` index helpers**: `dropConsLeft`, `dropConsRight`, order-preservation
   `twoBlockOrderLt_dropConsLeft`, and endpoint evaluation lemmas.
2. **`v`-side augmentation (`vAugV`, `vAugJ`)**: preservation of `IsTwoBlockDCompatible` and
   `IsTwoBlockDSeparated`, weight-preserving bijection `vAugFamilyEquiv`, and parity-shifting
   identity `twoBlockParityGF_vAug_ee_eq_eo` (yielding `.eo` directly and combining with
   `twoBlockParityGF_uAug_eo_eq_oo` for `.oo`).

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. `cons` Index Helpers and Walk `HEq` Utilities -/

section ConsHelpers

private lemma ne_zero_val {a : ℕ} {i : Fin (a + 1)} (hx : i ≠ 0) : 0 < i.1 :=
  Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext h)

private def dropConsLeft {a b : ℕ} (x : Fin (a + 1) ⊕ Fin b) (hx : x ≠ .inl 0) :
    Fin a ⊕ Fin b :=
  match x with
  | .inl i =>
    have hi := ne_zero_val fun h ↦ hx (congrArg Sum.inl h)
    .inl ⟨i.1 - 1, by omega⟩
  | .inr j => .inr j

private def dropConsRight {a b : ℕ} (x : Fin a ⊕ Fin (b + 1)) (hx : x ≠ .inr 0) :
    Fin a ⊕ Fin b :=
  match x with
  | .inl i => .inl i
  | .inr j =>
    have hj := ne_zero_val fun h ↦ hx (congrArg Sum.inr h)
    .inr ⟨j.1 - 1, by omega⟩

private lemma lift_dropConsLeft {a b : ℕ} (x : Fin (a + 1) ⊕ Fin b) (hx : x ≠ .inl 0) :
    Sum.map Fin.succ id (dropConsLeft x hx) = x := by
  rcases x with i | j
  · have hi : i.1 ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
    simp [dropConsLeft, Fin.ext_iff]; omega
  · rfl

private lemma dropConsLeft_lift {a b : ℕ} (y : Fin a ⊕ Fin b)
    (hy : Sum.map Fin.succ id y ≠ .inl 0) :
    dropConsLeft (Sum.map Fin.succ id y) hy = y := by
  rcases y with i | j <;> simp [dropConsLeft]

private lemma dropConsLeft_eq_of_map {a b : ℕ} {x : Fin (a + 1) ⊕ Fin b} (hx : x ≠ .inl 0)
    {y : Fin a ⊕ Fin b} (h : x = Sum.map Fin.succ id y) : dropConsLeft x hx = y := by
  subst h; exact dropConsLeft_lift y hx

private lemma lift_dropConsRight {a b : ℕ} (x : Fin a ⊕ Fin (b + 1)) (hx : x ≠ .inr 0) :
    Sum.map id Fin.succ (dropConsRight x hx) = x := by
  rcases x with i | j
  · rfl
  · have hj : j.1 ≠ 0 := fun h ↦ hx (congrArg Sum.inr (Fin.ext h))
    simp [dropConsRight, Fin.ext_iff]; omega

private lemma dropConsRight_lift {a b : ℕ} (y : Fin a ⊕ Fin b)
    (hy : Sum.map id Fin.succ y ≠ .inr 0) :
    dropConsRight (Sum.map id Fin.succ y) hy = y := by
  rcases y with i | j <;> simp [dropConsRight]

private lemma dropConsRight_eq_of_map {a b : ℕ} {x : Fin a ⊕ Fin (b + 1)} (hx : x ≠ .inr 0)
    {y : Fin a ⊕ Fin b} (h : x = Sum.map id Fin.succ y) : dropConsRight x hx = y := by
  subst h; exact dropConsRight_lift y hx

private lemma isLeft_dropConsLeft {a b : ℕ} (x : Fin (a + 1) ⊕ Fin b) (hx : x ≠ .inl 0) :
    (dropConsLeft x hx).isLeft = x.isLeft := by
  rcases x with i | j <;> rfl

private lemma isLeft_dropConsRight {a b : ℕ} (x : Fin a ⊕ Fin (b + 1)) (hx : x ≠ .inr 0) :
    (dropConsRight x hx).isLeft = x.isLeft := by
  rcases x with i | j <;> rfl

private lemma twoBlockOrderLt_dropConsLeft {a b : ℕ} {x x' : Fin (a + 1) ⊕ Fin b}
    (hx : x ≠ .inl 0) (hx' : x' ≠ .inl 0) :
    twoBlockOrderLt (dropConsLeft x hx) (dropConsLeft x' hx') ↔ twoBlockOrderLt x x' := by
  rcases x with i | j <;> rcases x' with i' | j'
  · have hi : i.1 ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
    have hi' : i'.1 ≠ 0 := fun h ↦ hx' (congrArg Sum.inl (Fin.ext h))
    simp only [dropConsLeft, twoBlockOrderLt_inl_inl]
    rw [Fin.lt_def, Fin.lt_def]; dsimp only; omega
  · simp [dropConsLeft]
  · simp [dropConsLeft]
  · simp [dropConsLeft]

private lemma elim_vAugJ_dropConsLeft {V : Type*} {a b : ℕ} (J : Fin a → V) (u : Fin b → V)
    (x : Fin (a + 1) ⊕ Fin b) (hx : x ≠ .inl 0) :
    Sum.elim (vAugJ J) (Option.some ∘ u) x = .some (Sum.elim J u (dropConsLeft x hx)) := by
  conv_lhs => rw [← lift_dropConsLeft x hx]
  rcases dropConsLeft x hx with i | j <;> simp

private lemma elim_vAugV_dropConsLeft {V : Type*} {a b : ℕ} (v : Fin a → V) (I : Fin b → V)
    (y : Fin (a + 1) ⊕ Fin b) (hy : y ≠ .inl 0) :
    Sum.elim (vAugV v) (Option.some ∘ I) y = .some (Sum.elim v I (dropConsLeft y hy)) := by
  conv_lhs => rw [← lift_dropConsLeft y hy]
  rcases dropConsLeft y hy with i | j <;> simp

private lemma elim_vAugV_lift {V : Type*} {p s : ℕ} (I : Fin p → V) (v : Fin s → V)
    (x : Fin p ⊕ Fin s) :
    (Sum.map id Fin.succ x).elim (Option.some ∘ I) (vAugV v) = .some (x.elim I v) := by
  rcases x with a | j <;> simp

private lemma heq_auxWalkEquiv_symm_cast_v {V : Type*} {D : _root_.Digraph V}
    {x₁ y₁ x₂ y₂ : V} {sx ty : Option V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (hs : sx = .some x₁) (ht : ty = .some y₁) (q : ArrowWalk (auxDigraph D).AdjHom sx ty)
    (p : ArrowWalk D.AdjHom x₂ y₂) (hq : HEq q (auxWalkEquiv D x₂ y₂ p)) :
    HEq ((auxWalkEquiv D x₁ y₁).symm (castWalk hs ht q)) p := by
  subst hx hy hs ht; cases eq_of_heq hq; exact heq_of_eq ((auxWalkEquiv D x₁ y₁).symm_apply_apply p)

private lemma areVertexDisjoint_of_heq_v {V : Type*} {D : _root_.Digraph V}
    {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : V}
    {p₁ : ArrowWalk D.AdjHom a₁ b₁} {q₁ : ArrowWalk D.AdjHom c₁ d₁}
    {p₂ : ArrowWalk D.AdjHom a₂ b₂} {q₂ : ArrowWalk D.AdjHom c₂ d₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) (hdisj : AreVertexDisjoint p₂ q₂) :
    AreVertexDisjoint p₁ q₁ := by
  subst ha hb hc hd; cases eq_of_heq hp; cases eq_of_heq hq; exact hdisj

private lemma areVertexDisjoint_cast_none_some_v {V : Type*} {D : _root_.Digraph V}
    {sx₁ ty₁ sx₂ ty₂ : Option V} {x₂ y₂ : V}
    (hs₁ : sx₁ = none) (hs₂ : sx₂ = .some x₂) (ht₂ : ty₂ = .some y₂)
    (p : ArrowWalk (auxDigraph D).AdjHom sx₁ ty₁)
    (q : ArrowWalk (auxDigraph D).AdjHom sx₂ ty₂) : AreVertexDisjoint p q := by
  subst hs₁ hs₂ ht₂; exact areVertexDisjoint_of_none_some p (Or.inl rfl) q

end ConsHelpers

/-! ### 2. Compatibility, Separation, and Parity Bijection for `vAug` -/

section VAugBijection

variable {V : Type*} {r s p q : ℕ} {D : _root_.Digraph V}
  {u : Fin r → V} {v : Fin s → V} {I : Fin p → V} {J : Fin q → V}

/-- `v`-side `cons` augmentation preserves `IsTwoBlockDCompatible`. -/
theorem isTwoBlockDCompatible_vAug (hcomp : IsTwoBlockDCompatible D u v I J) :
    IsTwoBlockDCompatible (auxDigraph D) (Option.some ∘ u) (vAugV v) (Option.some ∘ I)
      (vAugJ J) := by
  rw [isTwoBlockDCompatible_iff] at hcomp ⊢
  intro x x' y y' hx hy P Q hdisj
  have hx'_ne : x' ≠ .inl 0 := fun h ↦ by
    subst h; rcases x with b | _
    · simp at hx
    · simp at hx
  have hy_ne : y ≠ .inl 0 := fun h ↦ by
    subst h; rcases y' with j' | _
    · simp at hy
    · simp at hy
  have hx_ne : x ≠ .inl 0 := fun h ↦ by
    have ht := eq_none_of_arrowWalk_none_left
      (castWalk (show Sum.elim (vAugJ J) (Option.some ∘ u) x = none by simp [h]) rfl P)
    rcases y with j | a
    · induction j using Fin.cases with
      | zero => exact hy_ne rfl
      | succ _ => simp at ht
    · simp at ht
  have hy'_ne : y' ≠ .inl 0 := fun h ↦ by
    have hs' := eq_none_of_arrowWalk_none_right
      (castWalk rfl (show Sum.elim (vAugV v) (Option.some ∘ I) y' = none by simp [h]) Q)
    rcases x' with b' | i'
    · induction b' using Fin.cases with
      | zero => exact hx'_ne rfl
      | succ _ => simp at hs'
    · simp at hs'
  exact hcomp ((twoBlockOrderLt_dropConsLeft hx_ne hx'_ne).mpr hx)
    ((twoBlockOrderLt_dropConsLeft hy'_ne hy_ne).mpr hy)
    ((auxWalkEquiv D _ _).symm
      (castWalk (elim_vAugJ_dropConsLeft J u x hx_ne)
        (elim_vAugV_dropConsLeft v I y hy_ne) P))
    ((auxWalkEquiv D _ _).symm
      (castWalk (elim_vAugJ_dropConsLeft J u x' hx'_ne)
        (elim_vAugV_dropConsLeft v I y' hy'_ne) Q))
    ((areVertexDisjoint_drop_lift _ _ _ _ P Q).mpr hdisj)

/-- `v`-side `cons` augmentation preserves `IsTwoBlockDSeparated`. -/
theorem isTwoBlockDSeparated_vAug (hsep : IsTwoBlockDSeparated D u v I J) :
    IsTwoBlockDSeparated (auxDigraph D) (Option.some ∘ u) (vAugV v) (Option.some ∘ I)
      (vAugJ J) := by
  rw [isTwoBlockDSeparated_iff] at hsep ⊢
  intro i a b j P Q
  induction b using Fin.cases with
  | zero => exact (areVertexDisjoint_of_none_some Q (Or.inl (by simp)) P).symm
  | succ b₀ =>
    induction j using Fin.cases with
    | zero => exact (areVertexDisjoint_of_none_some Q (Or.inr (by simp)) P).symm
    | succ j₀ =>
      rw [← areVertexDisjoint_drop_lift rfl rfl (vAugJ_succ J b₀) (vAugV_succ v j₀) P Q]
      exact hsep i a b₀ j₀ _ _

private lemma vAug_startV_zero (P : TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u) (vAugV v)
    (Option.some ∘ I) (vAugJ J)) : P.startV 0 = .inl 0 := by
  have hnone := eq_none_of_arrowWalk_none_right (castWalk rfl (vAugV_zero v) (P.walkV 0))
  rcases hV : P.startV 0 with b | i
  · have hb : vAugJ J b = none := by simpa [hV] using hnone
    induction b using Fin.cases with
    | zero => rfl
    | succ _ => simp at hb
  · simp [hV] at hnone

private lemma vAug_startV_succ_ne (P : TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u)
    (vAugV v) (Option.some ∘ I) (vAugJ J)) (j : Fin s) : P.startV j.succ ≠ .inl 0 := fun h ↦ by
  have h1 := eq_none_of_arrowWalk_none_left (castWalk (by simp [h]) rfl (P.walkV j.succ))
  simp at h1

private lemma vAug_endU_ne (P : TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u) (vAugV v)
    (Option.some ∘ I) (vAugJ J)) (i : Fin r) : P.endU i ≠ .inr 0 := fun h ↦ by
  have h1 := eq_none_of_arrowWalk_none_right (castWalk rfl (by simp [h]) (P.walkU i))
  simp at h1

private def dropVAugFamily (P : TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u) (vAugV v)
    (Option.some ∘ I) (vAugJ J)) : TwoBlockPathFamily D u v I J where
  endU i := dropConsRight (P.endU i) (vAug_endU_ne P i)
  startV j := dropConsLeft (P.startV j.succ) (vAug_startV_succ_ne P j)
  match_iff i j := by
    constructor
    · intro h
      have h1 : P.endU i = .inr j.succ := by
        simpa [lift_dropConsRight] using congrArg (Sum.map id Fin.succ) h
      have h2 := (P.match_iff i j.succ).mp h1
      rw [← lift_dropConsLeft (P.startV j.succ) (vAug_startV_succ_ne P j)] at h2
      cases h' : dropConsLeft (P.startV j.succ) (vAug_startV_succ_ne P j) with
      | inl _ => simp [h'] at h2
      | inr i' => simp only [h', Sum.map_inr, id_eq, Sum.inr.injEq] at h2
                  exact congrArg Sum.inr h2
    · intro h
      have h1 : P.startV j.succ = .inr i := by
        simpa [lift_dropConsLeft] using congrArg (Sum.map Fin.succ id) h
      have h2 := (P.match_iff i j.succ).mpr h1
      rw [← lift_dropConsRight (P.endU i) (vAug_endU_ne P i)] at h2
      cases h' : dropConsRight (P.endU i) (vAug_endU_ne P i) with
      | inl _ => simp [h'] at h2
      | inr j' => simp only [h', Sum.map_inr, Sum.inr.injEq, Fin.succ_inj] at h2
                  exact congrArg Sum.inr h2
  walkU i := (auxWalkEquiv D _ _).symm
    (castWalk rfl (by rw [← elim_vAugV_lift, lift_dropConsRight]) (P.walkU i))
  walkV j := (auxWalkEquiv D _ _).symm
    (castWalk (elim_vAugJ_dropConsLeft J u (P.startV j.succ) (vAug_startV_succ_ne P j))
      (vAugV_succ v j) (P.walkV j.succ))
  walk_match i j h := by
    have hU : P.endU i = .inr j.succ := by
      simpa [lift_dropConsRight] using congrArg (Sum.map id Fin.succ) h
    have hV : P.startV j.succ = .inr i := (P.match_iff i j.succ).mp hU
    have hdrop : dropConsLeft (P.startV j.succ) (vAug_startV_succ_ne P j) = .inr i := by
      rw [← lift_dropConsLeft (P.startV j.succ) (vAug_startV_succ_ne P j)] at hV
      cases h' : dropConsLeft (P.startV j.succ) (vAug_startV_succ_ne P j) with
      | inl _ => simp [h'] at hV
      | inr i' => simp only [h', Sum.map_inr, id_eq, Sum.inr.injEq] at hV
                  exact congrArg Sum.inr hV
    refine heq_auxWalkEquiv_symm ?_ ?_ _ _
      ((heq_castWalk _ _ _).trans ((P.walk_match i j.succ hU).trans (heq_castWalk _ _ _).symm))
    · simp [hdrop]
    · simp [h]
  disjoint_walkU i₁ i₂ hne :=
    (areVertexDisjoint_drop_lift _ _ _ _ (P.walkU i₁) (P.walkU i₂)).mpr (P.disjoint_walkU hne)
  disjoint_walkV j₁ j₂ hne :=
    (areVertexDisjoint_drop_lift _ _ _ _ (P.walkV j₁.succ) (P.walkV j₂.succ)).mpr
      (P.disjoint_walkV (Fin.succ_injective _ |>.ne hne))
  disjoint_walkU_walkV i j hne :=
    (areVertexDisjoint_drop_lift _ _ _ _ (P.walkU i) (P.walkV j.succ)).mpr
      (P.disjoint_walkU_walkV i j.succ fun h ↦ hne (by
        rw [← lift_dropConsRight (P.endU i) (vAug_endU_ne P i)] at h
        cases h' : dropConsRight (P.endU i) (vAug_endU_ne P i) with
        | inl _ => simp [h'] at h
        | inr j' => simp only [h', Sum.map_inr, Sum.inr.injEq, Fin.succ_inj] at h
                    exact congrArg Sum.inr h))

private def liftVAugStartV (P : TwoBlockPathFamily D u v I J) : Fin (s + 1) → Fin (q + 1) ⊕ Fin r :=
  Fin.cases (.inl 0) (fun j ↦ Sum.map Fin.succ id (P.startV j))

private lemma liftVAugStartV_zero (P : TwoBlockPathFamily D u v I J) :
    liftVAugStartV P 0 = .inl 0 := Fin.cases_zero

private lemma liftVAugStartV_succ (P : TwoBlockPathFamily D u v I J) (j : Fin s) :
    liftVAugStartV P j.succ = Sum.map Fin.succ id (P.startV j) := Fin.cases_succ j

private def liftVAugWalkV (P : TwoBlockPathFamily D u v I J) (j : Fin (s + 1)) :
    ArrowWalk (auxDigraph D).AdjHom
      ((Sum.elim (vAugJ J) (Option.some ∘ u)) (liftVAugStartV P j)) (vAugV v j) :=
  Fin.cases (motive := fun k ↦ ArrowWalk (auxDigraph D).AdjHom
      ((Sum.elim (vAugJ J) (Option.some ∘ u)) (liftVAugStartV P k)) (vAugV v k))
    (castWalk (by simp [liftVAugStartV_zero]) (vAugV_zero v).symm (ArrowWalk.nil none))
    (fun b ↦ castWalk (by rw [liftVAugStartV_succ]; cases P.startV b <;> simp)
      (vAugV_succ v b).symm (auxWalkEquiv D _ _ (P.walkV b))) j

private lemma heq_liftVAugWalkV_zero (P : TwoBlockPathFamily D u v I J) :
    HEq (liftVAugWalkV P 0) (ArrowWalk.nil (Q := (auxDigraph D).AdjHom) none) :=
  (heq_of_eq (Fin.cases_zero (motive := fun k ↦ ArrowWalk (auxDigraph D).AdjHom
    ((Sum.elim (vAugJ J) (Option.some ∘ u)) (liftVAugStartV P k)) (vAugV v k)))).trans
    (heq_castWalk _ _ _)

private lemma heq_liftVAugWalkV_succ (P : TwoBlockPathFamily D u v I J) (j : Fin s) :
    HEq (liftVAugWalkV P j.succ) (auxWalkEquiv D _ _ (P.walkV j)) :=
  (heq_of_eq (Fin.cases_succ (motive := fun k ↦ ArrowWalk (auxDigraph D).AdjHom
    ((Sum.elim (vAugJ J) (Option.some ∘ u)) (liftVAugStartV P k)) (vAugV v k)) j)).trans
    (heq_castWalk _ _ _)

private def liftVAugFamily (P : TwoBlockPathFamily D u v I J) :
    TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u) (vAugV v) (Option.some ∘ I)
      (vAugJ J) where
  endU i := Sum.map id Fin.succ (P.endU i)
  startV := liftVAugStartV P
  match_iff i j := by
    induction j using Fin.cases with
    | zero =>
      rw [liftVAugStartV_zero]
      refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
      rcases hU : P.endU i with a | j₀ <;> simp [hU] at h
    | succ j₀ =>
      rw [liftVAugStartV_succ]
      constructor
      · intro h
        rcases hU : P.endU i with a | j₁
        · simp [hU] at h
        · simp only [hU, Sum.map_inr, Sum.inr.injEq, Fin.succ_inj] at h
          subst h; simp [(P.match_iff i j₁).mp hU]
      · intro h
        rcases hV : P.startV j₀ with b | i'
        · simp [hV] at h
        · simp only [hV, Sum.map_inr, id_eq, Sum.inr.injEq] at h
          subst h; simp [(P.match_iff i' j₀).mpr hV]
  walkU i := castWalk rfl (elim_vAugV_lift I v (P.endU i)).symm (auxWalkEquiv D _ _ (P.walkU i))
  walkV := liftVAugWalkV P
  walk_match i j h := by
    induction j using Fin.cases with
    | zero =>
      exfalso; rcases h' : P.endU i with a | j₀ <;> simp [h'] at h
    | succ j₀ =>
      have hU : P.endU i = .inr j₀ := by
        rcases h' : P.endU i with a | j₁
        · simp [h'] at h
        · simp only [h', Sum.map_inr, Sum.inr.injEq, Fin.succ_inj] at h; subst h; rfl
      refine (heq_castWalk _ _ _).trans ?_
      refine (heq_auxWalkEquiv ?_ ?_ _ _ (P.walk_match i j₀ hU)).trans
        (heq_liftVAugWalkV_succ P j₀).symm
      · simp [(P.match_iff i j₀).mp hU]
      · simp [hU]
  disjoint_walkU i₁ i₂ hne := by
    refine areVertexDisjoint_of_heq_v rfl (elim_vAugV_lift I v (P.endU i₁))
      rfl (elim_vAugV_lift I v (P.endU i₂)) (heq_castWalk _ _ _) (heq_castWalk _ _ _) ?_
    rw [areVertexDisjoint_auxWalkEquiv]
    exact P.disjoint_walkU hne
  disjoint_walkV j₁ j₂ hne := by
    have hst (j : Fin s) : (Sum.elim (vAugJ J) (Option.some ∘ u)) (liftVAugStartV P j.succ) =
        .some ((Sum.elim J u) (P.startV j)) := by
      rw [liftVAugStartV_succ]; cases P.startV j <;> simp
    induction j₁ using Fin.cases with
    | zero =>
      induction j₂ using Fin.cases with
      | zero => exact (hne rfl).elim
      | succ b₂ =>
        exact areVertexDisjoint_cast_none_some_v (by simp [liftVAugStartV_zero])
          (hst b₂) (vAugV_succ v b₂) _ _
    | succ b₁ =>
      induction j₂ using Fin.cases with
      | zero =>
        exact (areVertexDisjoint_cast_none_some_v (by simp [liftVAugStartV_zero])
          (hst b₁) (vAugV_succ v b₁) _ _).symm
      | succ b₂ =>
        refine areVertexDisjoint_of_heq_v (hst b₁) (vAugV_succ v b₁) (hst b₂) (vAugV_succ v b₂)
          (heq_liftVAugWalkV_succ P b₁) (heq_liftVAugWalkV_succ P b₂) ?_
        rw [areVertexDisjoint_auxWalkEquiv]
        exact P.disjoint_walkV fun h ↦ hne (congrArg Fin.succ h)
  disjoint_walkU_walkV i j hne := by
    have hst (b : Fin s) : (Sum.elim (vAugJ J) (Option.some ∘ u)) (liftVAugStartV P b.succ) =
        .some ((Sum.elim J u) (P.startV b)) := by
      rw [liftVAugStartV_succ]; cases P.startV b <;> simp
    induction j using Fin.cases with
    | zero =>
      exact (areVertexDisjoint_cast_none_some_v (by simp [liftVAugStartV_zero])
        rfl (elim_vAugV_lift I v (P.endU i)) _ _).symm
    | succ j₀ =>
      refine areVertexDisjoint_of_heq_v rfl (elim_vAugV_lift I v (P.endU i))
        (hst j₀) (vAugV_succ v j₀) (heq_castWalk _ _ _) (heq_liftVAugWalkV_succ P j₀) ?_
      rw [areVertexDisjoint_auxWalkEquiv]
      exact P.disjoint_walkU_walkV i j₀ fun h ↦ hne (by simp [h])

/-- Weight-preserving bijection between `v`-augmented path families and `TwoBlockPathFamily`. -/
def vAugFamilyEquiv (D : _root_.Digraph V) (u : Fin r → V) (v : Fin s → V)
    (I : Fin p → V) (J : Fin q → V) :
    TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u) (vAugV v) (Option.some ∘ I) (vAugJ J) ≃
      TwoBlockPathFamily D u v I J where
  toFun := dropVAugFamily
  invFun := liftVAugFamily
  left_inv P := by
    have heU : (liftVAugFamily (dropVAugFamily P)).endU = P.endU := by
      ext i; simp [liftVAugFamily, dropVAugFamily, lift_dropConsRight]
    have hsV : (liftVAugFamily (dropVAugFamily P)).startV = P.startV := by
      ext j; induction j using Fin.cases with
      | zero => simp [liftVAugFamily, vAug_startV_zero]
      | succ j₀ => simp [liftVAugFamily, dropVAugFamily, liftVAugStartV_succ, lift_dropConsLeft]
    refine TwoBlockPathFamily.ext heU hsV (Function.hfunext rfl fun i₁ i₂ hi ↦ ?_)
      (Function.hfunext rfl fun j₁ j₂ hj ↦ ?_)
    · cases eq_of_heq hi; dsimp only [liftVAugFamily, dropVAugFamily]
      exact (heq_castWalk _ _ _).trans (heq_auxWalkEquiv_apply_symm rfl
        (by rw [← elim_vAugV_lift, lift_dropConsRight]) (P.walkU i₁))
    · cases eq_of_heq hj
      induction j₁ using Fin.cases with
      | zero =>
        dsimp only [liftVAugFamily]
        have hp_heq : HEq (ArrowWalk.nil (Q := (auxDigraph D).AdjHom) none) (P.walkV 0) := by
          have hs : (Sum.elim (vAugJ J) (Option.some ∘ u)) (P.startV 0) = none := by
            simp [vAug_startV_zero P]
          exact (heq_of_eq (arrowWalk_none_eq_nil
            (castWalk hs (vAugV_zero v) (P.walkV 0))).symm).trans (heq_castWalk _ _ _)
        exact (heq_liftVAugWalkV_zero (dropVAugFamily P)).trans hp_heq
      | succ j₀ =>
        dsimp only [liftVAugFamily]
        refine (heq_liftVAugWalkV_succ (dropVAugFamily P) j₀).trans ?_
        dsimp only [dropVAugFamily]
        exact heq_auxWalkEquiv_apply_symm
          (elim_vAugJ_dropConsLeft J u (P.startV j₀.succ) (vAug_startV_succ_ne P j₀))
          (vAugV_succ v j₀) (P.walkV _)
  right_inv P := by
    refine TwoBlockPathFamily.ext
      (funext fun i ↦ by
        dsimp only [dropVAugFamily, liftVAugFamily]
        exact dropConsRight_lift (P.endU i) _)
      (funext fun j ↦ by
        dsimp only [dropVAugFamily, liftVAugFamily]
        exact dropConsLeft_eq_of_map _ (liftVAugStartV_succ P j))
      (Function.hfunext rfl fun i₁ i₂ hi ↦ ?_) (Function.hfunext rfl fun j₁ j₂ hj ↦ ?_)
    · cases eq_of_heq hi; dsimp only [dropVAugFamily, liftVAugFamily]
      refine heq_auxWalkEquiv_symm_cast_v rfl ?_ rfl
        (by rw [← elim_vAugV_lift, lift_dropConsRight]) _ (P.walkU i₁) (heq_castWalk _ _ _)
      simp [dropConsRight_lift]
    · cases eq_of_heq hj; dsimp only [dropVAugFamily, liftVAugFamily]
      refine heq_auxWalkEquiv_symm_cast_v
        (by rw [dropConsLeft_eq_of_map _ (liftVAugStartV_succ P j₁)]) rfl
        (elim_vAugJ_dropConsLeft J u _ _) (vAugV_succ v j₁) _ (P.walkV j₁)
        (heq_liftVAugWalkV_succ P j₁)

@[simp] theorem weight_vAugFamilyEquiv {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R)
    (P : TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u) (vAugV v) (Option.some ∘ I)
      (vAugJ J)) :
    (vAugFamilyEquiv D u v I J P).weight w = P.weight (auxEdgeWeight w) := by
  rw [TwoBlockPathFamily.weight_def, TwoBlockPathFamily.weight_def, Fin.prod_univ_succ]
  have hzero : (if (P.startV 0).isLeft then pathWeight (auxEdgeWeight w) (P.walkV 0) else 1) =
      1 := by
    simp only [vAug_startV_zero P, Sum.isLeft_inl, ↓reduceIte]
    have hs : (Sum.elim (vAugJ J) (Option.some ∘ u)) (P.startV 0) = none := by
      simp [vAug_startV_zero P]
    have heq := arrowWalk_none_eq_nil (castWalk hs (vAugV_zero v) (P.walkV 0))
    rw [← pathWeight_castWalk (auxEdgeWeight w) hs (vAugV_zero v) (P.walkV 0), heq,
      pathWeight_nil]
  rw [hzero, one_mul]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [vAugFamilyEquiv, Equiv.coe_fn_mk, dropVAugFamily]
    rw [← pathWeight_auxWalkEquiv w, Equiv.apply_symm_apply, pathWeight_castWalk]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [vAugFamilyEquiv, Equiv.coe_fn_mk, dropVAugFamily]
    simp only [isLeft_dropConsLeft]; split_ifs
    · rw [← pathWeight_auxWalkEquiv w, Equiv.apply_symm_apply, pathWeight_castWalk]
    · rfl

@[simp] theorem unmatchedUCount_vAugFamilyEquiv
    (P : TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u) (vAugV v) (Option.some ∘ I)
      (vAugJ J)) :
    (vAugFamilyEquiv D u v I J P).unmatchedUCount = P.unmatchedUCount := by
  rw [TwoBlockPathFamily.unmatchedUCount_def, TwoBlockPathFamily.unmatchedUCount_def]
  dsimp only [vAugFamilyEquiv, Equiv.coe_fn_mk, dropVAugFamily]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isLeft_dropConsRight]

@[simp] theorem unmatchedVCount_vAugFamilyEquiv
    (P : TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u) (vAugV v) (Option.some ∘ I)
      (vAugJ J)) :
    P.unmatchedVCount = (vAugFamilyEquiv D u v I J P).unmatchedVCount + 1 := by
  rw [TwoBlockPathFamily.unmatchedVCount_def, TwoBlockPathFamily.unmatchedVCount_def]
  have hset : (Finset.univ.filter fun j : Fin (s + 1) ↦ (P.startV j).isLeft) =
      Insert.insert 0 ((Finset.univ.filter fun j : Fin s ↦
        ((vAugFamilyEquiv D u v I J P).startV j).isLeft).map (Fin.succEmb s)) := by
    ext j; induction j using Fin.cases with
    | zero => simp [vAug_startV_zero P]
    | succ j₀ =>
      dsimp only [vAugFamilyEquiv, Equiv.coe_fn_mk, dropVAugFamily]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.succ_ne_zero, Finset.mem_map, Fin.coe_succEmb, Fin.succ_inj, exists_eq_right,
        false_or, isLeft_dropConsLeft]
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map]

@[simp] theorem isConsecutive_vAugFamilyEquiv
    (P : TwoBlockPathFamily (auxDigraph D) (Option.some ∘ u) (vAugV v) (Option.some ∘ I)
      (vAugJ J)) :
    (vAugFamilyEquiv D u v I J P).IsConsecutive ↔ P.IsConsecutive := by
  simp only [TwoBlockPathFamily.isConsecutive_iff]
  have heq (i : Fin r) (j : Fin s) :
      (vAugFamilyEquiv D u v I J P).endU i = .inr j ↔ P.endU i = .inr j.succ := by
    dsimp only [vAugFamilyEquiv, Equiv.coe_fn_mk, dropVAugFamily]
    constructor
    · intro h; simpa [lift_dropConsRight] using congrArg (Sum.map id Fin.succ) h
    · intro h
      rw [← lift_dropConsRight (P.endU i) (vAug_endU_ne P i)] at h
      cases h' : dropConsRight (P.endU i) (vAug_endU_ne P i) with
      | inl _ => simp [h'] at h
      | inr j' => simp only [h', Sum.map_inr, Sum.inr.injEq, Fin.succ_inj] at h
                  exact congrArg Sum.inr h
  constructor
  · rintro ⟨k, hk, h⟩; refine ⟨k, by omega, fun i j ↦ ?_⟩
    induction j using Fin.cases with
    | zero =>
      refine ⟨fun hbad ↦ (vAug_endU_ne P i hbad).elim, fun ⟨hi, h0⟩ ↦ ?_⟩
      have hks : k ≤ s := le_trans hk (min_le_right _ _)
      simp only [Fin.val_zero] at h0; omega
    | succ j₀ =>
      refine (heq i j₀).symm.trans ((h i j₀).trans (and_congr_right fun _ ↦ ?_))
      have hks : k ≤ s := le_trans hk (min_le_right _ _)
      simp only [Fin.val_succ]; omega
  · rintro ⟨k, hk, h⟩
    have hks : k ≤ s := by
      by_contra hlt; have hsk : s < k := not_le.mp hlt
      have hk1 : k = s + 1 := by have := le_trans hk (min_le_right _ _); omega
      have hkr : k ≤ r := le_trans hk (min_le_left _ _)
      have hbad := (h ⟨0, by omega⟩ 0).mpr ⟨by dsimp; omega, by simp [hk1]⟩
      exact vAug_endU_ne P ⟨0, by omega⟩ hbad
    exact ⟨k, le_min (le_trans hk (min_le_left _ _)) hks, fun i j ↦ (heq i j).trans (by
      have := h i j.succ; simp only [Fin.val_succ] at this
      exact this.trans (and_congr_right fun _ ↦ by omega))⟩

/-- Under `v`-side `cons` augmentation, `.ee` recovers `.eo` (`Even` `u → I`, `Odd` `J → v`). -/
theorem twoBlockParityGF_vAug_ee_eq_eo [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V) :
    twoBlockParityGF (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
        (Option.some ∘ u) (vAugV v) (Option.some ∘ I) (vAugJ J) .ee =
      twoBlockParityGF hD w u v I J .eo :=
  twoBlockParityGF_eq_of_equiv hD (auxDigraph_isAcyclic hD) w (auxEdgeWeight w)
    (vAugFamilyEquiv D u v I J) (weight_vAugFamilyEquiv w) isConsecutive_vAugFamilyEquiv fun P ↦ by
      simp only [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_ee,
        TwoBlockParity.matches_eo, unmatchedUCount_vAugFamilyEquiv,
        unmatchedVCount_vAugFamilyEquiv, Nat.even_add_one, Nat.not_even_iff_odd]

end VAugBijection

end PathPfaffians
end Papers.arxiv_2404_00281
