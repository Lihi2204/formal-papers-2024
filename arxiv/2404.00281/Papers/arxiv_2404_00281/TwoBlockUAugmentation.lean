/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.TwoBlockDigraphAux

/-!
# `u`-Side Digraph Augmentation and Odd-`u` Parity Reductions

Section 4.1 (`\label{thm4.3}`, `stembridge_Mar29.tex`, lines 691–715) `u`-side `snoc` vertex
augmentation (`uAugU`, `uAugI`) for Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path
explanation for block Pfaffians and applications into skew-orthogonal polynomials*
(`arXiv:2404.00281v1`):

1. **General parity transport** (`twoBlockParityGF_eq_of_equiv`) across any equivalence of
   `TwoBlockPathFamily` preserving weights, consecutiveness, and parity.
2. **`u`-side augmentation (`uAugU`, `uAugI`)**: preservation of `IsTwoBlockDCompatible` and
   `IsTwoBlockDSeparated`, weight-preserving bijection `uAugFamilyEquiv`, and parity-shifting
   identities `twoBlockParityGF_uAug_ee_eq_oe` and `twoBlockParityGF_uAug_eo_eq_oo`.

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. General Parity-GF Bijection Principle and `snoc` Index Helpers -/

section ParityTransport

/-- Any bijection between `TwoBlockPathFamily` instances preserving weights, consecutiveness, and
matching parities equates their `twoBlockParityGF` values. -/
theorem twoBlockParityGF_eq_of_equiv {V V' : Type*} [Finite V] [Finite V']
    {D : _root_.Digraph V} (hD : D.IsAcyclic) {D' : _root_.Digraph V'} (hD' : D'.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R) (w' : ∀ x y, D'.AdjHom x y → R)
    {r s p q r' s' p' q' : ℕ}
    {u : Fin r → V} {v : Fin s → V} {I : Fin p → V} {J : Fin q → V}
    {u' : Fin r' → V'} {v' : Fin s' → V'} {I' : Fin p' → V'} {J' : Fin q' → V'}
    (e : TwoBlockPathFamily D' u' v' I' J' ≃ TwoBlockPathFamily D u v I J)
    (hw : ∀ P, (e P).weight w = P.weight w')
    (hcons : ∀ P, (e P).IsConsecutive ↔ P.IsConsecutive)
    {κ' κ : TwoBlockParity} (hpar : ∀ P, P.hasParity κ' ↔ (e P).hasParity κ) :
    twoBlockParityGF hD' w' u' v' I' J' κ' = twoBlockParityGF hD w u v I J κ := by
  classical
  let _ : Fintype (TwoBlockPathFamily D' u' v' I' J') :=
    @Fintype.ofFinite _ (finite_twoBlockPathFamily hD' u' v' I' J')
  let _ : Fintype (TwoBlockPathFamily D u v I J) :=
    @Fintype.ofFinite _ (finite_twoBlockPathFamily hD u v I J)
  rw [twoBlockParityGF_eq_sum_filter _ _ _ _ _ _ κ'
      (fun P ↦ P.IsConsecutive ∧ P.hasParity κ') (fun _ ↦ Iff.rfl),
    twoBlockParityGF_eq_sum_filter _ _ _ _ _ _ κ
      (fun P ↦ P.IsConsecutive ∧ P.hasParity κ) (fun _ ↦ Iff.rfl)]
  refine Finset.sum_bij (fun P _ ↦ e P)
    (fun P hP ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(hcons P).mpr (Finset.mem_filter.mp hP).2.1, (hpar P).mp (Finset.mem_filter.mp hP).2.2⟩⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun P hP ↦ ⟨e.symm P,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(hcons _).mp (by simpa using (Finset.mem_filter.mp hP).2.1),
         (hpar _).mpr (by simpa using (Finset.mem_filter.mp hP).2.2)⟩⟩,
      e.apply_symm_apply P⟩)
    (fun P _ ↦ (hw P).symm)

end ParityTransport

section SnocHelpers

private lemma ne_last_val {a : ℕ} {i : Fin (a + 1)} (hx : i ≠ Fin.last a) : i.1 < a :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hx (Fin.ext h)

private def dropSnocLeft {a b : ℕ} (x : Fin (a + 1) ⊕ Fin b) (hx : x ≠ .inl (Fin.last a)) :
    Fin a ⊕ Fin b :=
  match x with
  | .inl i => .inl ⟨i.1, ne_last_val fun h ↦ hx (congrArg Sum.inl h)⟩
  | .inr j => .inr j

private def dropSnocRight {a b : ℕ} (x : Fin a ⊕ Fin (b + 1)) (hx : x ≠ .inr (Fin.last b)) :
    Fin a ⊕ Fin b :=
  match x with
  | .inl i => .inl i
  | .inr j => .inr ⟨j.1, ne_last_val fun h ↦ hx (congrArg Sum.inr h)⟩

private lemma lift_dropSnocLeft {a b : ℕ} (x : Fin (a + 1) ⊕ Fin b)
    (hx : x ≠ .inl (Fin.last a)) : Sum.map Fin.castSucc id (dropSnocLeft x hx) = x := by
  rcases x with i | j <;> simp [dropSnocLeft]

private lemma dropSnocLeft_lift {a b : ℕ} (y : Fin a ⊕ Fin b)
    (hy : Sum.map Fin.castSucc id y ≠ .inl (Fin.last a)) :
    dropSnocLeft (Sum.map Fin.castSucc id y) hy = y := by
  rcases y with i | j <;> simp [dropSnocLeft]

private lemma lift_dropSnocRight {a b : ℕ} (x : Fin a ⊕ Fin (b + 1))
    (hx : x ≠ .inr (Fin.last b)) : Sum.map id Fin.castSucc (dropSnocRight x hx) = x := by
  rcases x with i | j <;> simp [dropSnocRight]

private lemma dropSnocRight_lift {a b : ℕ} (y : Fin a ⊕ Fin b)
    (hy : Sum.map id Fin.castSucc y ≠ .inr (Fin.last b)) :
    dropSnocRight (Sum.map id Fin.castSucc y) hy = y := by
  rcases y with i | j <;> simp [dropSnocRight]

private lemma dropSnocLeft_eq_of_map {a b : ℕ} {x : Fin (a + 1) ⊕ Fin b}
    (hx : x ≠ .inl (Fin.last a)) {y : Fin a ⊕ Fin b}
    (h : x = Sum.map Fin.castSucc id y) : dropSnocLeft x hx = y := by
  subst h; exact dropSnocLeft_lift y hx

private lemma dropSnocRight_eq_of_map {a b : ℕ} {x : Fin a ⊕ Fin (b + 1)}
    (hx : x ≠ .inr (Fin.last b)) {y : Fin a ⊕ Fin b}
    (h : x = Sum.map id Fin.castSucc y) : dropSnocRight x hx = y := by
  subst h; exact dropSnocRight_lift y hx

private lemma isLeft_dropSnocLeft {a b : ℕ} (x : Fin (a + 1) ⊕ Fin b)
    (hx : x ≠ .inl (Fin.last a)) : (dropSnocLeft x hx).isLeft = x.isLeft := by
  rcases x with i | j <;> rfl

private lemma isLeft_dropSnocRight {a b : ℕ} (x : Fin a ⊕ Fin (b + 1))
    (hx : x ≠ .inr (Fin.last b)) : (dropSnocRight x hx).isLeft = x.isLeft := by
  rcases x with i | j <;> rfl

private lemma twoBlockOrderLt_dropSnocRight {a b : ℕ} {x x' : Fin a ⊕ Fin (b + 1)}
    (hx : x ≠ .inr (Fin.last b)) (hx' : x' ≠ .inr (Fin.last b)) :
    twoBlockOrderLt (dropSnocRight x hx) (dropSnocRight x' hx') ↔ twoBlockOrderLt x x' := by
  rcases x with i | j <;> rcases x' with i' | j'
  · simp [dropSnocRight]
  · simp [dropSnocRight]
  · simp [dropSnocRight]
  · simp only [dropSnocRight, twoBlockOrderLt_inr_inr]; exact Fin.lt_def.trans Fin.lt_def.symm

private lemma elim_uAugU_dropSnocRight {V : Type*} {a b : ℕ} (J : Fin a → V) (u : Fin b → V)
    (x : Fin a ⊕ Fin (b + 1)) (hx : x ≠ .inr (Fin.last b)) :
    Sum.elim (Option.some ∘ J) (uAugU u) x = .some (Sum.elim J u (dropSnocRight x hx)) := by
  conv_lhs => rw [← lift_dropSnocRight x hx]
  rcases dropSnocRight x hx with i | j <;> simp

private lemma elim_uAugI_dropSnocRight {V : Type*} {a b : ℕ} (v : Fin a → V) (I : Fin b → V)
    (y : Fin a ⊕ Fin (b + 1)) (hy : y ≠ .inr (Fin.last b)) :
    Sum.elim (Option.some ∘ v) (uAugI I) y = .some (Sum.elim v I (dropSnocRight y hy)) := by
  conv_lhs => rw [← lift_dropSnocRight y hy]
  rcases dropSnocRight y hy with i | j <;> simp

private lemma elim_uAugI_lift {V : Type*} {p s : ℕ} (I : Fin p → V) (v : Fin s → V)
    (x : Fin p ⊕ Fin s) :
    (Sum.map Fin.castSucc id x).elim (uAugI I) (Option.some ∘ v) = .some (x.elim I v) := by
  rcases x with a | j <;> simp

private lemma heq_auxWalkEquiv_symm_cast_eq {V : Type*} {D : _root_.Digraph V}
    {x₁ y₁ x₂ y₂ : V} {sx ty : Option V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (hs : sx = .some x₁) (ht : ty = .some y₁) (q : ArrowWalk (auxDigraph D).AdjHom sx ty)
    (p : ArrowWalk D.AdjHom x₂ y₂) (hq : HEq q (auxWalkEquiv D x₂ y₂ p)) :
    HEq ((auxWalkEquiv D x₁ y₁).symm (castWalk hs ht q)) p := by
  subst hx hy hs ht; cases eq_of_heq hq; exact heq_of_eq ((auxWalkEquiv D x₁ y₁).symm_apply_apply p)

private lemma areVertexDisjoint_of_heq {V : Type*} {D : _root_.Digraph V}
    {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : V}
    {p₁ : ArrowWalk D.AdjHom a₁ b₁} {q₁ : ArrowWalk D.AdjHom c₁ d₁}
    {p₂ : ArrowWalk D.AdjHom a₂ b₂} {q₂ : ArrowWalk D.AdjHom c₂ d₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) (hdisj : AreVertexDisjoint p₂ q₂) :
    AreVertexDisjoint p₁ q₁ := by
  subst ha hb hc hd; cases eq_of_heq hp; cases eq_of_heq hq; exact hdisj

private lemma areVertexDisjoint_cast_none_some {V : Type*} {D : _root_.Digraph V}
    {sx₁ ty₁ sx₂ ty₂ : Option V} {x₂ y₂ : V}
    (hs₁ : sx₁ = none) (hs₂ : sx₂ = .some x₂) (ht₂ : ty₂ = .some y₂)
    (p : ArrowWalk (auxDigraph D).AdjHom sx₁ ty₁)
    (q : ArrowWalk (auxDigraph D).AdjHom sx₂ ty₂) : AreVertexDisjoint p q := by
  subst hs₁ hs₂ ht₂; exact areVertexDisjoint_of_none_some p (Or.inl rfl) q

end SnocHelpers

/-! ### 2. Compatibility, Separation, and Parity Bijections for `uAug` -/

section UAugBijection

variable {V : Type*} {r s p q : ℕ} {D : _root_.Digraph V}
  {u : Fin r → V} {v : Fin s → V} {I : Fin p → V} {J : Fin q → V}

/-- `u`-side `snoc` augmentation preserves `IsTwoBlockDCompatible`. -/
theorem isTwoBlockDCompatible_uAug (hcomp : IsTwoBlockDCompatible D u v I J) :
    IsTwoBlockDCompatible (auxDigraph D) (uAugU u) (Option.some ∘ v) (uAugI I)
      (Option.some ∘ J) := by
  rw [isTwoBlockDCompatible_iff] at hcomp ⊢
  intro x x' y y' hx hy P Q hdisj
  have hx_ne : x ≠ .inr (Fin.last r) := fun h ↦ by
    subst h; rcases x' with _ | j'
    · simp at hx
    · exact ((Fin.le_last j').not_gt (by simpa using hx)).elim
  have hy'_ne : y' ≠ .inr (Fin.last p) := fun h ↦ by
    subst h; rcases y with _ | a
    · simp at hy
    · exact ((Fin.le_last a).not_gt (by simpa using hy)).elim
  have hx'_ne : x' ≠ .inr (Fin.last r) := fun h ↦ by
    have ht' := eq_none_of_arrowWalk_none_left
      (castWalk (show Sum.elim (Option.some ∘ J) (uAugU u) x' = none by simp [h]) rfl Q)
    rcases y' with j' | a'
    · simp at ht'
    · revert hy'_ne ht'
      refine Fin.lastCases (fun hy'_ne _ ↦ hy'_ne rfl) (fun _ _ ht' ↦ by simp at ht') a'
  have hy_ne : y ≠ .inr (Fin.last p) := fun h ↦ by
    have hs := eq_none_of_arrowWalk_none_right
      (castWalk rfl (show Sum.elim (Option.some ∘ v) (uAugI I) y = none by simp [h]) P)
    rcases x with b | i
    · simp at hs
    · revert hx_ne hs
      refine Fin.lastCases (fun hx_ne _ ↦ hx_ne rfl) (fun _ _ hs ↦ by simp at hs) i
  exact hcomp ((twoBlockOrderLt_dropSnocRight hx_ne hx'_ne).mpr hx)
    ((twoBlockOrderLt_dropSnocRight hy'_ne hy_ne).mpr hy)
    ((auxWalkEquiv D _ _).symm
      (castWalk (elim_uAugU_dropSnocRight J u x hx_ne)
        (elim_uAugI_dropSnocRight v I y hy_ne) P))
    ((auxWalkEquiv D _ _).symm
      (castWalk (elim_uAugU_dropSnocRight J u x' hx'_ne)
        (elim_uAugI_dropSnocRight v I y' hy'_ne) Q))
    ((areVertexDisjoint_drop_lift _ _ _ _ P Q).mpr hdisj)

/-- `u`-side `snoc` augmentation preserves `IsTwoBlockDSeparated`. -/
theorem isTwoBlockDSeparated_uAug (hsep : IsTwoBlockDSeparated D u v I J) :
    IsTwoBlockDSeparated (auxDigraph D) (uAugU u) (Option.some ∘ v) (uAugI I)
      (Option.some ∘ J) := by
  rw [isTwoBlockDSeparated_iff] at hsep ⊢
  intro i a b j P Q
  induction i using Fin.lastCases with
  | last => exact areVertexDisjoint_of_none_some P (Or.inl (by simp)) Q
  | cast i₀ =>
    induction a using Fin.lastCases with
    | last => exact areVertexDisjoint_of_none_some P (Or.inr (by simp)) Q
    | cast a₀ =>
      rw [← areVertexDisjoint_drop_lift (uAugU_castSucc u i₀) (uAugI_castSucc I a₀) rfl rfl P Q]
      exact hsep i₀ a₀ b j _ _

private lemma uAug_endU_last (P : TwoBlockPathFamily (auxDigraph D) (uAugU u) (Option.some ∘ v)
    (uAugI I) (Option.some ∘ J)) : P.endU (Fin.last r) = .inl (Fin.last p) := by
  have hnone := eq_none_of_arrowWalk_none_left (castWalk (uAugU_last u) rfl (P.walkU (Fin.last r)))
  rcases hU : P.endU (Fin.last r) with a | j
  · have ha : uAugI I a = none := by simpa [hU] using hnone
    induction a using Fin.lastCases with
    | last => rfl
    | cast a₀ => simp at ha
  · simp [hU] at hnone

private lemma uAug_endU_castSucc_ne (P : TwoBlockPathFamily (auxDigraph D) (uAugU u)
    (Option.some ∘ v) (uAugI I) (Option.some ∘ J)) (i : Fin r) :
    P.endU i.castSucc ≠ .inl (Fin.last p) := fun h ↦ by
  have h1 := eq_none_of_arrowWalk_none_right (castWalk rfl (by simp [h]) (P.walkU i.castSucc))
  simp at h1

private lemma uAug_startV_ne (P : TwoBlockPathFamily (auxDigraph D) (uAugU u)
    (Option.some ∘ v) (uAugI I) (Option.some ∘ J)) (j : Fin s) :
    P.startV j ≠ .inr (Fin.last r) := fun h ↦ by
  have h1 := eq_none_of_arrowWalk_none_left (castWalk (by simp [h]) rfl (P.walkV j))
  simp at h1

private def dropUAugFamily (P : TwoBlockPathFamily (auxDigraph D) (uAugU u)
    (Option.some ∘ v) (uAugI I) (Option.some ∘ J)) : TwoBlockPathFamily D u v I J where
  endU i := dropSnocLeft (P.endU i.castSucc) (uAug_endU_castSucc_ne P i)
  startV j := dropSnocRight (P.startV j) (uAug_startV_ne P j)
  match_iff i j := by
    constructor
    · intro h
      have h1 : P.endU i.castSucc = .inr j := by
        simpa [lift_dropSnocLeft] using congrArg (Sum.map Fin.castSucc id) h
      have h2 := (P.match_iff i.castSucc j).mp h1
      rw [← lift_dropSnocRight (P.startV j) (uAug_startV_ne P j)] at h2
      cases h' : dropSnocRight (P.startV j) (uAug_startV_ne P j) with
      | inl _ => simp [h'] at h2
      | inr i' => simp only [h', Sum.map_inr, Sum.inr.injEq, Fin.castSucc_inj] at h2
                  exact congrArg Sum.inr h2
    · intro h
      have h1 : P.startV j = .inr i.castSucc := by
        simpa [lift_dropSnocRight] using congrArg (Sum.map id Fin.castSucc) h
      have h2 := (P.match_iff i.castSucc j).mpr h1
      rw [← lift_dropSnocLeft (P.endU i.castSucc) (uAug_endU_castSucc_ne P i)] at h2
      cases h' : dropSnocLeft (P.endU i.castSucc) (uAug_endU_castSucc_ne P i) with
      | inl _ => simp [h'] at h2
      | inr j' => simp only [h', Sum.map_inr, id_eq, Sum.inr.injEq] at h2
                  exact congrArg Sum.inr h2
  walkU i := (auxWalkEquiv D _ _).symm
    (castWalk (uAugU_castSucc u i)
      (by rw [← elim_uAugI_lift, lift_dropSnocLeft]) (P.walkU i.castSucc))
  walkV j := (auxWalkEquiv D _ _).symm
    (castWalk (elim_uAugU_dropSnocRight J u (P.startV j) (uAug_startV_ne P j)) rfl (P.walkV j))
  walk_match i j h := by
    have hU : P.endU i.castSucc = .inr j := by
      simpa [lift_dropSnocLeft] using congrArg (Sum.map Fin.castSucc id) h
    have hV : P.startV j = .inr i.castSucc := (P.match_iff i.castSucc j).mp hU
    have hdrop : dropSnocRight (P.startV j) (uAug_startV_ne P j) = .inr i := by
      rw [← lift_dropSnocRight (P.startV j) (uAug_startV_ne P j)] at hV
      cases h' : dropSnocRight (P.startV j) (uAug_startV_ne P j) with
      | inl _ => simp [h'] at hV
      | inr i' => simp only [h', Sum.map_inr, Sum.inr.injEq, Fin.castSucc_inj] at hV
                  exact congrArg Sum.inr hV
    refine heq_auxWalkEquiv_symm ?_ ?_ _ _
      ((heq_castWalk _ _ _).trans ((P.walk_match i.castSucc j hU).trans (heq_castWalk _ _ _).symm))
    · simp [hdrop]
    · simp [h]
  disjoint_walkU i₁ i₂ hne :=
    (areVertexDisjoint_drop_lift _ _ _ _ (P.walkU i₁.castSucc) (P.walkU i₂.castSucc)).mpr
      (P.disjoint_walkU (Fin.castSucc_injective _ |>.ne hne))
  disjoint_walkV j₁ j₂ hne :=
    (areVertexDisjoint_drop_lift _ _ _ _ (P.walkV j₁) (P.walkV j₂)).mpr (P.disjoint_walkV hne)
  disjoint_walkU_walkV i j hne :=
    (areVertexDisjoint_drop_lift _ _ _ _ (P.walkU i.castSucc) (P.walkV j)).mpr
      (P.disjoint_walkU_walkV i.castSucc j fun h ↦ hne (by
        rw [← lift_dropSnocLeft (P.endU i.castSucc) (uAug_endU_castSucc_ne P i)] at h
        cases h' : dropSnocLeft (P.endU i.castSucc) (uAug_endU_castSucc_ne P i) with
        | inl _ => simp [h'] at h
        | inr j' => simp only [h', Sum.map_inr, id_eq, Sum.inr.injEq] at h
                    exact congrArg Sum.inr h))

private def liftUAugEndU (P : TwoBlockPathFamily D u v I J) : Fin (r + 1) → Fin (p + 1) ⊕ Fin s :=
  Fin.lastCases (.inl (Fin.last p)) (fun i ↦ Sum.map Fin.castSucc id (P.endU i))

private lemma liftUAugEndU_last (P : TwoBlockPathFamily D u v I J) :
    liftUAugEndU P (Fin.last r) = .inl (Fin.last p) := Fin.lastCases_last

private lemma liftUAugEndU_castSucc (P : TwoBlockPathFamily D u v I J) (i : Fin r) :
    liftUAugEndU P i.castSucc = Sum.map Fin.castSucc id (P.endU i) := Fin.lastCases_castSucc i

private def liftUAugWalkU (P : TwoBlockPathFamily D u v I J) (i : Fin (r + 1)) :
    ArrowWalk (auxDigraph D).AdjHom (uAugU u i)
      ((Sum.elim (uAugI I) (Option.some ∘ v)) (liftUAugEndU P i)) :=
  Fin.lastCases (motive := fun k ↦ ArrowWalk (auxDigraph D).AdjHom (uAugU u k)
      ((Sum.elim (uAugI I) (Option.some ∘ v)) (liftUAugEndU P k)))
    (castWalk (uAugU_last u).symm (by simp [liftUAugEndU_last]) (ArrowWalk.nil none))
    (fun a ↦ castWalk (uAugU_castSucc u a).symm
      (by rw [liftUAugEndU_castSucc, elim_uAugI_lift]) (auxWalkEquiv D _ _ (P.walkU a))) i

private lemma heq_liftUAugWalkU_last (P : TwoBlockPathFamily D u v I J) :
    HEq (liftUAugWalkU P (Fin.last r)) (ArrowWalk.nil (Q := (auxDigraph D).AdjHom) none) :=
  (heq_of_eq (Fin.lastCases_last (motive := fun k ↦ ArrowWalk (auxDigraph D).AdjHom (uAugU u k)
    ((Sum.elim (uAugI I) (Option.some ∘ v)) (liftUAugEndU P k))))).trans (heq_castWalk _ _ _)

private lemma heq_liftUAugWalkU_castSucc (P : TwoBlockPathFamily D u v I J) (i : Fin r) :
    HEq (liftUAugWalkU P i.castSucc) (auxWalkEquiv D _ _ (P.walkU i)) :=
  (heq_of_eq (Fin.lastCases_castSucc (motive := fun k ↦ ArrowWalk (auxDigraph D).AdjHom
    (uAugU u k) ((Sum.elim (uAugI I) (Option.some ∘ v)) (liftUAugEndU P k))) i)).trans
    (heq_castWalk _ _ _)

private def liftUAugFamily (P : TwoBlockPathFamily D u v I J) :
    TwoBlockPathFamily (auxDigraph D) (uAugU u) (Option.some ∘ v) (uAugI I)
      (Option.some ∘ J) where
  endU := liftUAugEndU P
  startV j := Sum.map id Fin.castSucc (P.startV j)
  match_iff i j := by
    induction i using Fin.lastCases with
    | last =>
      rw [liftUAugEndU_last]
      refine ⟨fun h ↦ by simp at h, fun h ↦ ?_⟩
      rcases hV : P.startV j with b | i₀ <;> simp [hV] at h
    | cast i₀ =>
      rw [liftUAugEndU_castSucc]
      constructor
      · intro h
        rcases hU : P.endU i₀ with a | j'
        · simp [hU] at h
        · simp only [hU, Sum.map_inr, id_eq, Sum.inr.injEq] at h
          subst h; simp [(P.match_iff i₀ j').mp hU]
      · intro h
        rcases hV : P.startV j with b | i₁
        · simp [hV] at h
        · simp only [hV, Sum.map_inr, Sum.inr.injEq, Fin.castSucc_inj] at h
          subst h; simp [(P.match_iff i₁ j).mpr hV]
  walkU := liftUAugWalkU P
  walkV j := castWalk (by cases P.startV j <;> simp) rfl (auxWalkEquiv D _ _ (P.walkV j))
  walk_match i j h := by
    induction i using Fin.lastCases with
    | last => rw [liftUAugEndU_last] at h; simp at h
    | cast i₀ =>
      rw [liftUAugEndU_castSucc] at h
      have hU : P.endU i₀ = .inr j := by
        rcases h' : P.endU i₀ with a | j'
        · simp [h'] at h
        · simp only [h', Sum.map_inr, id_eq, Sum.inr.injEq] at h; subst h; rfl
      refine (heq_liftUAugWalkU_castSucc P i₀).trans ?_
      refine (heq_auxWalkEquiv ?_ ?_ _ _ (P.walk_match i₀ j hU)).trans (heq_castWalk _ _ _).symm
      · simp [(P.match_iff i₀ j).mp hU]
      · simp [hU]
  disjoint_walkU i₁ i₂ hne := by
    induction i₁ using Fin.lastCases with
    | last =>
      induction i₂ using Fin.lastCases with
      | last => exact (hne rfl).elim
      | cast a₂ =>
        exact areVertexDisjoint_cast_none_some (uAugU_last u) (uAugU_castSucc u a₂)
          (by rw [liftUAugEndU_castSucc, elim_uAugI_lift]) _ _
    | cast a₁ =>
      induction i₂ using Fin.lastCases with
      | last =>
        exact (areVertexDisjoint_cast_none_some (uAugU_last u) (uAugU_castSucc u a₁)
          (by rw [liftUAugEndU_castSucc, elim_uAugI_lift]) _ _).symm
      | cast a₂ =>
        refine areVertexDisjoint_of_heq (uAugU_castSucc u a₁)
          (by rw [liftUAugEndU_castSucc, elim_uAugI_lift]) (uAugU_castSucc u a₂)
          (by rw [liftUAugEndU_castSucc, elim_uAugI_lift])
          (heq_liftUAugWalkU_castSucc P a₁) (heq_liftUAugWalkU_castSucc P a₂) ?_
        rw [areVertexDisjoint_auxWalkEquiv]
        exact P.disjoint_walkU fun h ↦ hne (congrArg Fin.castSucc h)
  disjoint_walkV j₁ j₂ hne := by
    have hsv (j : Fin s) : (Sum.elim (Option.some ∘ J) (uAugU u)) (Sum.map id Fin.castSucc
        (P.startV j)) = .some ((Sum.elim J u) (P.startV j)) := by cases P.startV j <;> simp
    refine areVertexDisjoint_of_heq (hsv j₁) rfl (hsv j₂) rfl (heq_castWalk _ _ _)
      (heq_castWalk _ _ _) ?_
    rw [areVertexDisjoint_auxWalkEquiv]
    exact P.disjoint_walkV hne
  disjoint_walkU_walkV i j hne := by
    have hsv (j : Fin s) : (Sum.elim (Option.some ∘ J) (uAugU u)) (Sum.map id Fin.castSucc
        (P.startV j)) = .some ((Sum.elim J u) (P.startV j)) := by cases P.startV j <;> simp
    induction i using Fin.lastCases with
    | last => exact areVertexDisjoint_cast_none_some (uAugU_last u) (hsv j) rfl _ _
    | cast i₀ =>
      refine areVertexDisjoint_of_heq (uAugU_castSucc u i₀)
        (by rw [liftUAugEndU_castSucc, elim_uAugI_lift]) (hsv j) rfl
        (heq_liftUAugWalkU_castSucc P i₀) (heq_castWalk _ _ _) ?_
      rw [areVertexDisjoint_auxWalkEquiv]
      exact P.disjoint_walkU_walkV i₀ j fun h ↦ hne (by rw [liftUAugEndU_castSucc]; simp [h])

/-- Weight-preserving bijection between `u`-augmented path families and `TwoBlockPathFamily`. -/
def uAugFamilyEquiv (D : _root_.Digraph V) (u : Fin r → V) (v : Fin s → V)
    (I : Fin p → V) (J : Fin q → V) :
    TwoBlockPathFamily (auxDigraph D) (uAugU u) (Option.some ∘ v) (uAugI I) (Option.some ∘ J) ≃
      TwoBlockPathFamily D u v I J where
  toFun := dropUAugFamily
  invFun := liftUAugFamily
  left_inv P := by
    have heU : (liftUAugFamily (dropUAugFamily P)).endU = P.endU := by
      ext i; induction i using Fin.lastCases with
      | last => simp [liftUAugFamily, uAug_endU_last]
      | cast i₀ => simp [liftUAugFamily, dropUAugFamily, liftUAugEndU_castSucc, lift_dropSnocLeft]
    have hsV : (liftUAugFamily (dropUAugFamily P)).startV = P.startV := by
      ext j; simp [liftUAugFamily, dropUAugFamily, lift_dropSnocRight]
    refine TwoBlockPathFamily.ext heU hsV (Function.hfunext rfl fun i₁ i₂ hi ↦ ?_)
      (Function.hfunext rfl fun j₁ j₂ hj ↦ ?_)
    · cases eq_of_heq hi
      induction i₁ using Fin.lastCases with
      | last =>
        dsimp only [liftUAugFamily]
        have hp_heq : HEq (ArrowWalk.nil (Q := (auxDigraph D).AdjHom) none)
            (P.walkU (Fin.last r)) := by
          have ht : (Sum.elim (uAugI I) (Option.some ∘ v)) (P.endU (Fin.last r)) = none := by
            simp [uAug_endU_last P]
          exact (heq_of_eq (arrowWalk_none_eq_nil
            (castWalk (uAugU_last u) ht (P.walkU (Fin.last r)))).symm).trans (heq_castWalk _ _ _)
        exact (heq_liftUAugWalkU_last (dropUAugFamily P)).trans hp_heq
      | cast i₀ =>
        dsimp only [liftUAugFamily]
        refine (heq_liftUAugWalkU_castSucc (dropUAugFamily P) i₀).trans ?_
        dsimp only [dropUAugFamily]
        exact heq_auxWalkEquiv_apply_symm
          (uAugU_castSucc u i₀) (by rw [← elim_uAugI_lift, lift_dropSnocLeft]) (P.walkU _)
    · cases eq_of_heq hj; dsimp only [liftUAugFamily, dropUAugFamily]
      exact (heq_castWalk _ _ _).trans (heq_auxWalkEquiv_apply_symm
        (elim_uAugU_dropSnocRight J u (P.startV j₁) (uAug_startV_ne P j₁)) rfl (P.walkV j₁))
  right_inv P := by
    refine TwoBlockPathFamily.ext
      (funext fun i ↦ by
        dsimp only [dropUAugFamily, liftUAugFamily]
        exact dropSnocLeft_eq_of_map _ (liftUAugEndU_castSucc P i))
      (funext fun j ↦ by
        dsimp only [dropUAugFamily, liftUAugFamily]
        exact dropSnocRight_lift (P.startV j) _)
      (Function.hfunext rfl fun i₁ i₂ hi ↦ ?_) (Function.hfunext rfl fun j₁ j₂ hj ↦ ?_)
    · cases eq_of_heq hi; dsimp only [dropUAugFamily, liftUAugFamily]
      refine heq_auxWalkEquiv_symm_cast_eq rfl
        (by rw [dropSnocLeft_eq_of_map _ (liftUAugEndU_castSucc P i₁)])
        (uAugU_castSucc u i₁) (by rw [← elim_uAugI_lift, lift_dropSnocLeft]) _ (P.walkU i₁)
        (heq_liftUAugWalkU_castSucc P i₁)
    · cases eq_of_heq hj; dsimp only [dropUAugFamily, liftUAugFamily]
      refine heq_auxWalkEquiv_symm_cast_eq ?_ rfl
        (elim_uAugU_dropSnocRight J u _ _) rfl _ (P.walkV j₁) (heq_castWalk _ _ _)
      simp [dropSnocRight_lift]

@[simp] theorem weight_uAugFamilyEquiv {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R)
    (P : TwoBlockPathFamily (auxDigraph D) (uAugU u) (Option.some ∘ v) (uAugI I)
      (Option.some ∘ J)) :
    (uAugFamilyEquiv D u v I J P).weight w = P.weight (auxEdgeWeight w) := by
  rw [TwoBlockPathFamily.weight_def, TwoBlockPathFamily.weight_def, Fin.prod_univ_castSucc]
  have hlast : pathWeight (auxEdgeWeight w) (P.walkU (Fin.last r)) = 1 := by
    have ht : (Sum.elim (uAugI I) (Option.some ∘ v)) (P.endU (Fin.last r)) = none := by
      simp [uAug_endU_last P]
    have heq := arrowWalk_none_eq_nil (castWalk (uAugU_last u) ht (P.walkU (Fin.last r)))
    rw [← pathWeight_castWalk (auxEdgeWeight w) (uAugU_last u) ht (P.walkU (Fin.last r)),
      heq, pathWeight_nil]
  rw [hlast, mul_one]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [uAugFamilyEquiv, Equiv.coe_fn_mk, dropUAugFamily]
    rw [← pathWeight_auxWalkEquiv w, Equiv.apply_symm_apply, pathWeight_castWalk]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [uAugFamilyEquiv, Equiv.coe_fn_mk, dropUAugFamily]
    simp only [isLeft_dropSnocRight]; split_ifs
    · rw [← pathWeight_auxWalkEquiv w, Equiv.apply_symm_apply, pathWeight_castWalk]
    · rfl

@[simp] theorem unmatchedUCount_uAugFamilyEquiv
    (P : TwoBlockPathFamily (auxDigraph D) (uAugU u) (Option.some ∘ v) (uAugI I)
      (Option.some ∘ J)) :
    P.unmatchedUCount = (uAugFamilyEquiv D u v I J P).unmatchedUCount + 1 := by
  rw [TwoBlockPathFamily.unmatchedUCount_def, TwoBlockPathFamily.unmatchedUCount_def]
  have hset : (Finset.univ.filter fun i : Fin (r + 1) ↦ (P.endU i).isLeft) =
      Insert.insert (Fin.last r)
        ((Finset.univ.filter fun i : Fin r ↦
          ((uAugFamilyEquiv D u v I J P).endU i).isLeft).map Fin.castSuccEmb) := by
    ext i; induction i using Fin.lastCases with
    | last => simp [uAug_endU_last P]
    | cast i₀ =>
      dsimp only [uAugFamilyEquiv, Equiv.coe_fn_mk, dropUAugFamily]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_ne_last, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
        exists_eq_right, false_or, isLeft_dropSnocLeft]
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map]

@[simp] theorem unmatchedVCount_uAugFamilyEquiv
    (P : TwoBlockPathFamily (auxDigraph D) (uAugU u) (Option.some ∘ v) (uAugI I)
      (Option.some ∘ J)) :
    (uAugFamilyEquiv D u v I J P).unmatchedVCount = P.unmatchedVCount := by
  rw [TwoBlockPathFamily.unmatchedVCount_def, TwoBlockPathFamily.unmatchedVCount_def]
  dsimp only [uAugFamilyEquiv, Equiv.coe_fn_mk, dropUAugFamily]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isLeft_dropSnocRight]

@[simp] theorem isConsecutive_uAugFamilyEquiv
    (P : TwoBlockPathFamily (auxDigraph D) (uAugU u) (Option.some ∘ v) (uAugI I)
      (Option.some ∘ J)) :
    (uAugFamilyEquiv D u v I J P).IsConsecutive ↔ P.IsConsecutive := by
  simp only [TwoBlockPathFamily.isConsecutive_iff]
  have heq (i : Fin r) (j : Fin s) :
      (uAugFamilyEquiv D u v I J P).endU i = .inr j ↔ P.endU i.castSucc = .inr j := by
    dsimp only [uAugFamilyEquiv, Equiv.coe_fn_mk, dropUAugFamily]
    constructor
    · intro h; simpa [lift_dropSnocLeft] using congrArg (Sum.map Fin.castSucc id) h
    · intro h
      rw [← lift_dropSnocLeft (P.endU i.castSucc) (uAug_endU_castSucc_ne P i)] at h
      cases h' : dropSnocLeft (P.endU i.castSucc) (uAug_endU_castSucc_ne P i) with
      | inl _ => simp [h'] at h
      | inr j' => simp only [h', Sum.map_inr, id_eq, Sum.inr.injEq] at h
                  exact congrArg Sum.inr h
  constructor
  · rintro ⟨k, hk, h⟩; refine ⟨k, by omega, fun i j ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => simp [uAug_endU_last P]; omega
    | cast i₀ => simpa using (heq i₀ j).symm.trans (h i₀ j)
  · rintro ⟨k, hk, h⟩
    have hkr : k ≤ r := by
      by_contra hlt; have hrk : r < k := not_le.mp hlt
      have hbad := (h (Fin.last r) ⟨s - k + r, by omega⟩).mpr ⟨hrk, by simp⟩
      simp [uAug_endU_last P] at hbad
    exact ⟨k, le_min hkr (le_trans hk (min_le_right _ _)), fun i j ↦ (heq i j).trans (by
      simpa using h i.castSucc j)⟩

/-- Under `u`-side `snoc` augmentation, `.ee` recovers `.oe` (`Odd` `u → I`, `Even` `J → v`). -/
theorem twoBlockParityGF_uAug_ee_eq_oe [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V) :
    twoBlockParityGF (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
        (uAugU u) (Option.some ∘ v) (uAugI I) (Option.some ∘ J) .ee =
      twoBlockParityGF hD w u v I J .oe :=
  twoBlockParityGF_eq_of_equiv hD (auxDigraph_isAcyclic hD) w (auxEdgeWeight w)
    (uAugFamilyEquiv D u v I J) (weight_uAugFamilyEquiv w) isConsecutive_uAugFamilyEquiv fun P ↦ by
      simp only [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_ee,
        TwoBlockParity.matches_oe, unmatchedUCount_uAugFamilyEquiv,
        unmatchedVCount_uAugFamilyEquiv, Nat.even_add_one, Nat.not_even_iff_odd]

/-- Under `u`-side `snoc` augmentation, `.eo` recovers `.oo` (`Odd` `u → I`, `Odd` `J → v`). -/
theorem twoBlockParityGF_uAug_eo_eq_oo [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V) :
    twoBlockParityGF (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
        (uAugU u) (Option.some ∘ v) (uAugI I) (Option.some ∘ J) .eo =
      twoBlockParityGF hD w u v I J .oo :=
  twoBlockParityGF_eq_of_equiv hD (auxDigraph_isAcyclic hD) w (auxEdgeWeight w)
    (uAugFamilyEquiv D u v I J) (weight_uAugFamilyEquiv w) isConsecutive_uAugFamilyEquiv fun P ↦ by
      simp only [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_eo,
        TwoBlockParity.matches_oo, unmatchedUCount_uAugFamilyEquiv,
        unmatchedVCount_uAugFamilyEquiv, Nat.even_add_one, Nat.not_even_iff_odd]

end UAugBijection

end PathPfaffians
end Papers.arxiv_2404_00281
