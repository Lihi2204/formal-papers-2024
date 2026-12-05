module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Yi-Heng Liu, "On the Structure and
   Generators of the $n$th-order Chromatic Algebra", arXiv:2401.06095 (v1),
   https://arxiv.org/abs/2401.06095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06095.FlowPolynomial
public import Papers.arxiv_2401_06095.StackingMonoid

/-!
# Boundary-Colored Flow Transfer Matrices on Chromatic Diagrams

This module constructs multiplicative boundary-colored nowhere-zero $\mathbb{F}_2^k$-flow transfer
matrices `transferMat n k : ChromaticDiagram n →* Matrix (Fin n → NzVec k) (Fin n → NzVec k) ℤ` and
proves their exact pairing identity `sum_sigma_transferMat_eq_eval_flowPoly` with the
boundary-glued flow polynomials `flowPoly σ`, for Ethan Yi-Heng Liu, *On the Structure and
Generators of the $n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`), proved under standard Lean
axioms.

## Main declarations

* `bdryVal`, `IsRawBoundaryFlow`, `RawBoundaryFlow`, `IsBoundaryNzFlow`, and `BoundaryNzFlow`:
  nowhere-zero $\mathbb{F}_2^k$-flows on planar pre-diagrams with prescribed top and bottom
  boundary colorings.
* `transferMatPre`, `transferMatPre_eq_of_iso`, `transferMatPre_verticalIdentity`,
  `transferMatPre_vcomp`, and `transferMat`: multiplicative transfer-matrix representation of the
  diagram monoid $\mathcal{G}_n$.
* `IsSigmaKirchhoff`, `flowPolyCD`, and `sum_sigma_transferMat_eq_eval_flowPoly`: fiber-sum
  evaluation of `flowPolyCD σ D` at $(2 : \mathbb{Z})^k$ via `transferMat n k D`.

## Source correspondence

* `arXiv:2401.06095v1`, Section 2.4 & Section 3.3 (multiplicative transfer-matrix realization of
  chromatic diagram evaluations).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv Polynomial

/-! ### 1. Boundary-Colored Nowhere-Zero Flows -/

private lemma semiconj_zpow {α β : Type*} {f : α → β} {σ : Perm α} {τ : Perm β}
    (hf : ∀ x, f (σ x) = τ (f x)) (m : ℤ) (x : α) : f ((σ ^ m) x) = (τ ^ m) (f x) := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
      Perm.mul_apply, Perm.mul_apply, hf, ih]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
      Perm.mul_apply, Perm.mul_apply]
    exact τ.injective (by simpa [← hf] using ih)

private lemma sigma_prod_subtype_ext {α X Y : Type*} {P : α → X → Prop} {Q : α → Y → Prop}
    {a₁ a₂ : α} {x₁ : {x // P a₁ x}} {x₂ : {x // P a₂ x}}
    {y₁ : {y // Q a₁ y}} {y₂ : {y // Q a₂ y}}
    (ha : a₁ = a₂) (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) :
    (⟨a₁, (x₁, y₁)⟩ : Σ a, {x // P a x} × {y // Q a y}) = ⟨a₂, (x₂, y₂)⟩ := by
  cases ha
  exact congrArg (Sigma.mk a₁) (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

private lemma sigma_subtype_ext {α X : Type*} {P : α → X → Prop}
    {a₁ a₂ : α} {x₁ : {x // P a₁ x}} {x₂ : {x // P a₂ x}}
    (ha : a₁ = a₂) (hx : x₁.1 = x₂.1) :
    (⟨a₁, x₁⟩ : Σ a, {x // P a x}) = ⟨a₂, x₂⟩ := by
  cases ha
  exact congrArg (Sigma.mk a₁) (Subtype.ext hx)

/-- Combine top and bottom boundary colorings `t, b : Fin n → NzVec k` into a labeling of
`Fin (2 * n)` via `boundarySideEquiv n`. -/
@[expose] def bdryVal {n k : ℕ} (t b : Fin n → NzVec k) (j : Fin (2 * n)) : NzVec k :=
  Sum.elim b t ((boundarySideEquiv n).symm j)

@[simp]
theorem bdryVal_bottomPt {n k : ℕ} (t b : Fin n → NzVec k) (i : Fin n) :
    bdryVal t b (bottomPt n i) = b i := by
  rw [bdryVal, boundarySideEquiv_symm_bottomPt]; rfl

@[simp]
theorem bdryVal_topPt {n k : ℕ} (t b : Fin n → NzVec k) (i : Fin n) :
    bdryVal t b (topPt n i) = t i := by
  rw [bdryVal, boundarySideEquiv_symm_topPt]; rfl

/-- Raw nowhere-zero $\mathbb{F}_2^k$-flow predicate on interior dart set `D` with rotation `rot`
and edge-reversal `edgeRev`, matching boundary colorings `(t, b)`. -/
@[expose] def IsRawBoundaryFlow {n : ℕ} (k : ℕ) {D : Type} [Fintype D] [DecidableEq D]
    (rot : Perm D) (edgeRev : Perm (Fin (2 * n) ⊕ D)) (t b : Fin n → NzVec k)
    (f : Fin (2 * n) ⊕ D → NzVec k) : Prop :=
  (∀ z : Fin (2 * n) ⊕ D, f (edgeRev z) = f z) ∧
  (∀ j : Fin (2 * n), f (Sum.inl j) = bdryVal t b j) ∧
  (∀ w : D, ∑ x ∈ Finset.univ.filter (fun d : D ↦ rot.SameCycle w d), (f (Sum.inr x)).1 = 0)

/-- Finite carrier of raw boundary-colored nowhere-zero flows. -/
abbrev RawBoundaryFlow {n : ℕ} (k : ℕ) {D : Type} [Fintype D] [DecidableEq D]
    (rot : Perm D) (edgeRev : Perm (Fin (2 * n) ⊕ D)) (t b : Fin n → NzVec k) : Type :=
  {f : Fin (2 * n) ⊕ D → NzVec k // IsRawBoundaryFlow k rot edgeRev t b f}

noncomputable instance instFintypeRawBoundaryFlow {n k : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (rot : Perm D) (edgeRev : Perm (Fin (2 * n) ⊕ D)) (t b : Fin n → NzVec k) :
    Fintype (RawBoundaryFlow k rot edgeRev t b) := by
  classical
  exact Subtype.fintype _

/-- Nowhere-zero $\mathbb{F}_2^k$-flow predicate on a `PreDiagram n` matching `(t, b)`. -/
abbrev IsBoundaryNzFlow {n : ℕ} (k : ℕ) (G : PreDiagram n) (t b : Fin n → NzVec k)
    (f : Fin (2 * n) ⊕ G.D → NzVec k) : Prop :=
  IsRawBoundaryFlow k G.rot G.edgeRev t b f

/-- Finite type of nowhere-zero $\mathbb{F}_2^k$-flows on `G` matching `(t, b)`. -/
abbrev BoundaryNzFlow {n : ℕ} (k : ℕ) (G : PreDiagram n) (t b : Fin n → NzVec k) : Type :=
  RawBoundaryFlow k G.rot G.edgeRev t b

/-! ### 2. Transfer Matrices and Multiplicativity Under Vertical Stacking -/

/-- Transfer matrix of a planar pre-diagram `G` at $Q = 2^k$, counting boundary-colored nowhere-zero
flows weighted by $(2^k - 1)^{|\text{circles}(G)|}$. -/
@[expose] noncomputable def transferMatPre (n k : ℕ) (G : PreDiagram n) :
    Matrix (Fin n → NzVec k) (Fin n → NzVec k) ℤ :=
  Matrix.of fun t b ↦
    ((2 : ℤ) ^ k - 1) ^ (Fintype.card G.circles) *
      (Fintype.card (BoundaryNzFlow k G t b) : ℤ)

@[simp]
theorem transferMatPre_apply (n k : ℕ) (G : PreDiagram n) (t b : Fin n → NzVec k) :
    transferMatPre n k G t b =
      ((2 : ℤ) ^ k - 1) ^ (Fintype.card G.circles) *
        (Fintype.card (BoundaryNzFlow k G t b) : ℤ) := rfl

theorem transferMatPre_eq_of_iso {n k : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) :
    transferMatPre n k G₁ = transferMatPre n k G₂ := by
  ext t b
  dsimp only [transferMatPre, Matrix.of_apply]
  rw [Fintype.card_congr e.circleEquiv]
  congr 2
  let φ := (Equiv.refl (Fin (2 * n))).sumCongr e.dartEquiv
  have hrot_symm : ∀ z, e.dartEquiv.symm (G₂.rot z) = G₁.rot (e.dartEquiv.symm z) :=
    fun z ↦ e.dartEquiv.injective (by simp [e.map_rot])
  have hsc_iff : ∀ w y : G₂.D, G₂.rot.SameCycle w y ↔
      G₁.rot.SameCycle (e.dartEquiv.symm w) (e.dartEquiv.symm y) := fun w y ↦
    ⟨fun ⟨m, hm⟩ ↦ ⟨m, (semiconj_zpow hrot_symm m w).symm.trans (congrArg e.dartEquiv.symm hm)⟩,
     fun ⟨m, hm⟩ ↦ ⟨m, by
      have h := semiconj_zpow e.map_rot m (e.dartEquiv.symm w)
      rw [e.dartEquiv.apply_symm_apply] at h
      exact h.symm.trans ((congrArg e.dartEquiv hm).trans (e.dartEquiv.apply_symm_apply y))⟩⟩
  exact Fintype.card_congr
    { toFun := fun f ↦ ⟨fun y ↦ f.1 (φ.symm y),
        ⟨fun y ↦ by
          have h := e.map_edgeRev (φ.symm y)
          rw [φ.apply_symm_apply] at h
          dsimp only
          rw [← h, φ.symm_apply_apply, f.2.1],
         fun j ↦ f.2.2.1 j,
         fun w ↦ by
          dsimp only
          have hsf := Finset.sum_filter (s := (Finset.univ : Finset G₂.D))
            (p := fun x : G₂.D ↦ G₂.rot.SameCycle w x)
            (f := fun x : G₂.D ↦ (f.1 (φ.symm (Sum.inr x))).1)
          rw [hsf]
          have hbij : ∑ x : G₁.D, (if G₂.rot.SameCycle w (e.dartEquiv x) then
              (f.1 (φ.symm (Sum.inr (e.dartEquiv x)))).1 else 0) =
            ∑ y : G₂.D, (if G₂.rot.SameCycle w y then (f.1 (φ.symm (Sum.inr y))).1 else 0) :=
            Equiv.sum_comp e.dartEquiv (fun y : G₂.D ↦
              if G₂.rot.SameCycle w y then (f.1 (φ.symm (Sum.inr y))).1 else 0)
          rw [← hbij]
          have hcongr : ∀ x : G₁.D,
              (if G₂.rot.SameCycle w (e.dartEquiv x) then
                (f.1 (φ.symm (Sum.inr (e.dartEquiv x)))).1 else 0) =
              if G₁.rot.SameCycle (e.dartEquiv.symm w) x then (f.1 (Sum.inr x)).1 else 0 :=
            fun x ↦ by simp [φ, hsc_iff w (e.dartEquiv x)]
          rw [Fintype.sum_congr _ _ hcongr, ← Finset.sum_filter]
          exact f.2.2.2 (e.dartEquiv.symm w)⟩⟩
      invFun := fun g ↦ ⟨fun x ↦ g.1 (φ x),
        ⟨fun x ↦ by dsimp only; rw [e.map_edgeRev x, g.2.1],
         fun j ↦ g.2.2.1 j,
         fun w ↦ by
          dsimp only
          have hsf := Finset.sum_filter (s := (Finset.univ : Finset G₁.D))
            (p := fun x : G₁.D ↦ G₁.rot.SameCycle w x)
            (f := fun x : G₁.D ↦ (g.1 (φ (Sum.inr x))).1)
          rw [hsf]
          have hbij : ∑ y : G₂.D, (if G₁.rot.SameCycle w (e.dartEquiv.symm y) then
              (g.1 (φ (Sum.inr (e.dartEquiv.symm y)))).1 else 0) =
            ∑ x : G₁.D, (if G₁.rot.SameCycle w x then (g.1 (φ (Sum.inr x))).1 else 0) :=
            Equiv.sum_comp e.dartEquiv.symm (fun x : G₁.D ↦
              if G₁.rot.SameCycle w x then (g.1 (φ (Sum.inr x))).1 else 0)
          rw [← hbij]
          have hcongr : ∀ y : G₂.D,
              (if G₁.rot.SameCycle w (e.dartEquiv.symm y) then
                (g.1 (φ (Sum.inr (e.dartEquiv.symm y)))).1 else 0) =
              if G₂.rot.SameCycle (e.dartEquiv w) y then (g.1 (Sum.inr y)).1 else 0 :=
            fun y ↦ by simp [φ, hsc_iff (e.dartEquiv w) y]
          rw [Fintype.sum_congr _ _ hcongr, ← Finset.sum_filter]
          exact g.2.2.2 (e.dartEquiv w)⟩⟩
      left_inv := fun f ↦ Subtype.ext (_root_.funext fun x ↦ by simp [φ])
      right_inv := fun g ↦ Subtype.ext (_root_.funext fun y ↦ by simp [φ]) }

theorem isEmpty_verticalIdentity_D (n : ℕ) : IsEmpty (PreDiagram.verticalIdentity n).D :=
  ⟨fun d ↦ by
    have hb := ((PreDiagram.verticalIdentity n).isBasisPreDiagram_iff.mp
      (PreDiagram.isBasisPreDiagram_verticalIdentity n))
    obtain ⟨j, hj⟩ := ((PreDiagram.verticalIdentity n).not_isInnerDart_iff d).mp (hb.1 d)
    have hinv := (TauCeti.isPerfectMatching_iff.mp
      (PreDiagram.verticalIdentity n).isPerfectMatching_edgeRev).1
    have hj' : (PreDiagram.verticalIdentity n).edgeRev (Sum.inl j) = Sum.inr d := by
      rw [← hj, hinv]
    obtain ⟨i | i, rfl⟩ := (boundarySideEquiv n).surjective j
    · rw [boundarySideEquiv_inl, PreDiagram.verticalIdentity_edgeRev_bottomPt] at hj'
      cases hj'
    · rw [boundarySideEquiv_inr, PreDiagram.verticalIdentity_edgeRev_topPt] at hj'
      cases hj'⟩

theorem transferMatPre_verticalIdentity (n k : ℕ) :
    transferMatPre n k (PreDiagram.verticalIdentity n) = 1 := by
  classical
  have hD := isEmpty_verticalIdentity_D n
  have hC := ((PreDiagram.verticalIdentity n).isBasisPreDiagram_iff.mp
    (PreDiagram.isBasisPreDiagram_verticalIdentity n)).2.2.1
  ext t b
  dsimp only [transferMatPre, Matrix.of_apply]
  have hcir : Fintype.card (PreDiagram.verticalIdentity n).circles = 0 :=
    @Fintype.card_eq_zero _ _ hC
  rw [hcir, pow_zero, one_mul, Matrix.one_apply]
  by_cases htb : t = b
  · subst htb
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    let f₀ : Fin (2 * n) ⊕ (PreDiagram.verticalIdentity n).D → NzVec k := fun
      | Sum.inl j => bdryVal t t j
      | Sum.inr d => hD.elim d
    have hf₀ : IsBoundaryNzFlow k (PreDiagram.verticalIdentity n) t t f₀ := by
      refine ⟨?_, fun _ ↦ rfl, fun w ↦ hD.elim w⟩
      rintro (j | d)
      · obtain ⟨i | i, rfl⟩ := (boundarySideEquiv n).surjective j
        · rw [boundarySideEquiv_inl, PreDiagram.verticalIdentity_edgeRev_bottomPt]
          change bdryVal t t (topPt n i) = bdryVal t t (bottomPt n i)
          rw [bdryVal_topPt, bdryVal_bottomPt]
        · rw [boundarySideEquiv_inr, PreDiagram.verticalIdentity_edgeRev_topPt]
          change bdryVal t t (bottomPt n i) = bdryVal t t (topPt n i)
          rw [bdryVal_bottomPt, bdryVal_topPt]
      · exact hD.elim d
    have hcard1 : Fintype.card (BoundaryNzFlow k (PreDiagram.verticalIdentity n) t t) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨f₀, hf₀⟩, fun ⟨g, hg⟩ ↦ Subtype.ext <| _root_.funext fun
        | Sum.inl j => hg.2.1 j
        | Sum.inr d => hD.elim d⟩
    rw [hcard1]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false htb)]
    have hempty : IsEmpty (BoundaryNzFlow k (PreDiagram.verticalIdentity n) t b) := ⟨fun ⟨g, hg⟩ ↦
      htb <| _root_.funext fun i ↦ by
        have h1 := hg.1 (Sum.inl (bottomPt n i))
        rw [PreDiagram.verticalIdentity_edgeRev_bottomPt, hg.2.1, hg.2.1,
          bdryVal_topPt, bdryVal_bottomPt] at h1
        exact h1⟩
    rw [@Fintype.card_eq_zero _ _ hempty]; rfl

private def IsSeamFlow {n k : ℕ} (A B : PreDiagram n) (t b : Fin n → NzVec k)
    (F : StackDart n A B → NzVec k) : Prop :=
  (∀ x : StackDart n A B, F ((A.edgeRev.sumCongr B.edgeRev) x) = F x) ∧
  (∀ x : StackDart n A B, F (midSwap x) = F x) ∧
  (∀ i : Fin n, F (Sum.inl (Sum.inl (topPt n i))) = t i ∧
    F (Sum.inr (Sum.inl (bottomPt n i))) = b i) ∧
  (∀ w : A.D, ∑ x ∈ Finset.univ.filter (fun d : A.D ↦ A.rot.SameCycle w d),
    (F (Sum.inl (Sum.inr x))).1 = 0) ∧
  (∀ w : B.D, ∑ x ∈ Finset.univ.filter (fun d : B.D ↦ B.rot.SameCycle w d),
    (F (Sum.inr (Sum.inr x))).1 = 0)

private def sigmaBoundaryEquivSeam {n k : ℕ} (A B : PreDiagram n) (t b : Fin n → NzVec k) :
    (Σ m : Fin n → NzVec k, BoundaryNzFlow k A t m × BoundaryNzFlow k B m b) ≃
      {F : StackDart n A B → NzVec k // IsSeamFlow A B t b F} where
  toFun := fun ⟨m, fA, fB⟩ ↦
    ⟨Sum.elim fA.1 fB.1,
      ⟨fun | Sum.inl z => fA.2.1 z | Sum.inr z => fB.2.1 z,
       fun x ↦ by
        rcases x with (j | d) | (j | d)
        · by_cases hj : j.val < n
          · have heq : j = bottomPt n ⟨j.val, hj⟩ := Fin.ext (bottomPt_val n ⟨j.val, hj⟩).symm
            rw [heq, midSwap_inl_bottomPt]
            change fB.1 (Sum.inl (topPt n _)) = fA.1 (Sum.inl (bottomPt n _))
            rw [fB.2.2.1, fA.2.2.1, bdryVal_topPt, bdryVal_bottomPt]
          · rw [(midSwap_eq_self_iff _).mpr ((isExtOrInner_inl_inl_iff j).mpr
              (Nat.le_of_not_lt hj))]
        · rw [(midSwap_eq_self_iff _).mpr (isExtOrInner_inl_inr d)]
        · by_cases hj : j.val < n
          · rw [(midSwap_eq_self_iff _).mpr ((isExtOrInner_inr_inl_iff j).mpr hj)]
          · have hj' : n ≤ j.val := Nat.le_of_not_lt hj
            have heq : j = topPt n ⟨2 * n - 1 - j.val, by omega⟩ := by
              ext; have := j.isLt; simp; omega
            rw [heq, midSwap_inr_topPt]
            change fA.1 (Sum.inl (bottomPt n _)) = fB.1 (Sum.inl (topPt n _))
            rw [fA.2.2.1, fB.2.2.1, bdryVal_bottomPt, bdryVal_topPt]
        · rw [(midSwap_eq_self_iff _).mpr (isExtOrInner_inr_inr d)],
       fun i ↦ ⟨(fA.2.2.1 (topPt n i)).trans (bdryVal_topPt t m i),
        (fB.2.2.1 (bottomPt n i)).trans (bdryVal_bottomPt m b i)⟩,
       fA.2.2.2, fB.2.2.2⟩⟩
  invFun := fun F ↦
    let m : Fin n → NzVec k := fun i ↦ F.1 (Sum.inl (Sum.inl (bottomPt n i)))
    ⟨m,
      ⟨fun z ↦ F.1 (Sum.inl z),
        ⟨fun z ↦ F.2.1 (Sum.inl z),
         fun j ↦ by
          obtain ⟨i | i, rfl⟩ := (boundarySideEquiv n).surjective j
          · dsimp only; rw [boundarySideEquiv_inl, bdryVal_bottomPt]
          · dsimp only; rw [boundarySideEquiv_inr, bdryVal_topPt, (F.2.2.2.1 i).1],
         F.2.2.2.2.1⟩⟩,
      ⟨fun z ↦ F.1 (Sum.inr z),
        ⟨fun z ↦ F.2.1 (Sum.inr z),
         fun j ↦ by
          obtain ⟨i | i, rfl⟩ := (boundarySideEquiv n).surjective j
          · dsimp only; rw [boundarySideEquiv_inl, bdryVal_bottomPt, (F.2.2.2.1 i).2]
          · dsimp only; rw [boundarySideEquiv_inr, bdryVal_topPt]
            have hm := F.2.2.1 (Sum.inl (Sum.inl (bottomPt n i)))
            rwa [midSwap_inl_bottomPt] at hm,
         F.2.2.2.2.2⟩⟩⟩
  left_inv := fun ⟨m, fA, fB⟩ ↦ by
    dsimp only
    exact sigma_prod_subtype_ext (P := fun m' f ↦ IsBoundaryNzFlow k A t m' f)
      (Q := fun m' f ↦ IsBoundaryNzFlow k B m' b f)
      (funext fun i ↦ (fA.2.2.1 (bottomPt n i)).trans (bdryVal_bottomPt t m i))
      rfl rfl
  right_inv := fun F ↦ Subtype.ext (funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl)

private theorem exists_pow_stackStep_isExtOrInner {n : ℕ} (A B : PreDiagram n)
    {x : StackDart n A B} (hx : ReachesExtOrInner A B x) :
    ∃ r : ℕ, IsExtOrInner (((stackStep A B) ^ r) x) := by
  classical
  let M := midRibbonGraph A B
  let E : Perm (StackDart n A B) := A.edgeRev.sumCongr B.edgeRev
  have hE_inv : Function.Involutive E :=
    (TauCeti.isPerfectMatching_iff.mp
      (isPerfectMatching_sumCongr A.isPerfectMatching_edgeRev B.isPerfectMatching_edgeRev)).1
  have hss : ∀ w : StackDart n A B, stackStep A B w = E (midSwap w) := fun w ↦ by
    rw [stackStep_def, Perm.mul_apply]
  let U : StackDart n A B → Prop := fun z ↦ ∃ r : ℕ, IsExtOrInner (((stackStep A B) ^ r) z)
  have hU_ext : ∀ z, IsExtOrInner z → U z := fun z hz ↦ ⟨0, hz⟩
  have hU_step : ∀ z, U z → U (stackStep A B z) := fun z hz ↦ by
    by_cases hp : IsExtOrInner z
    · have h1 := (stackStep A B).one_le_firstReturnTime IsExtOrInner ⟨z, hp⟩
      have h2 := (stackStep A B).pow_firstReturnTime_apply_prop IsExtOrInner ⟨z, hp⟩
      exact ⟨(stackStep A B).firstReturnTime IsExtOrInner ⟨z, hp⟩ - 1,
        by rwa [← Nat.sub_add_cancel h1, pow_succ, Perm.mul_apply] at h2⟩
    · obtain ⟨r, hr⟩ := hz
      have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hp (by simpa [h0] using hr)
      exact ⟨r - 1, by rwa [← Nat.sub_add_cancel hr1, pow_succ, Perm.mul_apply] at hr⟩
  have hU_mid : ∀ z, U z → U (midSwap z) := fun z ⟨r, hr⟩ ↦ by
    have hrev_pow : ∀ m : ℕ, ((stackStep A B) ^ m) (midSwap (((stackStep A B) ^ m) z)) =
        midSwap z := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hs : stackStep A B (midSwap (stackStep A B (((stackStep A B) ^ m) z))) =
            midSwap (((stackStep A B) ^ m) z) := by
          rw [hss, hss, midSwap_involutive, hE_inv]
        have h1 : ((stackStep A B) ^ (m + 1)) z = stackStep A B (((stackStep A B) ^ m) z) := by
          rw [pow_succ', Perm.mul_apply]
        have h2 : ((stackStep A B) ^ (m + 1)) (midSwap (((stackStep A B) ^ (m + 1)) z)) =
            ((stackStep A B) ^ m) (stackStep A B (midSwap (((stackStep A B) ^ (m + 1)) z))) := by
          rw [pow_succ, Perm.mul_apply]
        rw [h2, h1, hs, ih]
    have hmid_y : midSwap (((stackStep A B) ^ r) z) = ((stackStep A B) ^ r) z :=
      (midSwap_eq_self_iff _).mpr hr
    have heq := hrev_pow r
    rw [hmid_y, ← Perm.mul_apply, ← pow_add] at heq
    have hU2r : U (((stackStep A B) ^ (r + r)) z) := by
      have h : ∀ m : ℕ, U (((stackStep A B) ^ m) (((stackStep A B) ^ r) z)) := fun m ↦ by
        induction m with
        | zero => exact ⟨0, hr⟩
        | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hU_step _ ih
      have hrr := h r
      rwa [← Perm.mul_apply, ← pow_add] at hrr
    exact heq ▸ hU2r
  have hU_E : ∀ z, U z → U (E z) := fun z hz ↦ by
    have he : E z = stackStep A B (midSwap z) := by rw [hss, midSwap_involutive]
    rw [he]; exact hU_step _ (hU_mid z hz)
  have hU_Mrot : ∀ z : M.D, U z → U (M.rot z) := fun z hz ↦ by
    by_cases hp : IsExtOrInner (z : StackDart n A B)
    · rw [midRibbonGraph_rot_of_isExtOrInner A B hp]
      exact hU_ext _ (extOrInnerEquiv.symm _).2
    · rw [midRibbonGraph_rot_of_not_isExtOrInner A B hp]
      exact hU_mid z hz
  let H : Subgroup (Perm M.D) :=
    { carrier := {τ | ∀ z : M.D, U z ↔ U (τ z)}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun {a b} ha hb z ↦ (hb z).trans (ha (b z))
      inv_mem' := fun {a} ha z ↦ by
        have h := ha (a.symm z)
        rw [a.apply_symm_apply] at h
        exact h.symm }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    rintro τ (rfl | rfl)
    · intro z
      refine ⟨hU_Mrot z, fun h ↦ ?_⟩
      have hpow : ∀ m : ℕ, U ((M.rot ^ m) (M.rot z)) := fun m ↦ by
        induction m with
        | zero => exact h
        | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hU_Mrot _ ih
      have hpos := orderOf_pos M.rot
      have hord := hpow (orderOf M.rot - 1)
      rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one,
        Perm.one_apply] at hord
    · exact fun z ↦ ⟨hU_E z, fun h ↦ hE_inv z ▸ hU_E (E z) h⟩
  obtain ⟨y₀, hy₀, hcomp⟩ := (reachesExtOrInner_iff A B x).mp hx
  obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp hcomp
  have hg' : (g : Perm M.D) y₀ = x := hg
  exact hg' ▸ (hle g.2 y₀).mp (hU_ext y₀ hy₀)

private noncomputable def seamEquivVcompProdMidCircle {n k : ℕ} (A B : PreDiagram n)
    (t b : Fin n → NzVec k) :
    {F : StackDart n A B → NzVec k // IsSeamFlow A B t b F} ≃
      RawBoundaryFlow k (A.rot.sumCongr B.rot) (vcompEdgeRev A B) t b ×
        (MidCircle A B → NzVec k) := by
  classical
  let M := midRibbonGraph A B
  let Rmid := @PaperLib.RibbonGraph.restrict M (fun x ↦ ¬ ReachesExtOrInner A B x)
    (fun x ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner A B x))
    (fun x ↦ (reachesExtOrInner_rot_iff A B x).not)
    (fun x ↦ (reachesExtOrInner_edgeRev_iff A B x).not)
  let E : Perm (StackDart n A B) := A.edgeRev.sumCongr B.edgeRev
  have hE_inv : Function.Involutive E :=
    (TauCeti.isPerfectMatching_iff.mp
      (isPerfectMatching_sumCongr A.isPerfectMatching_edgeRev B.isPerfectMatching_edgeRev)).1
  have hss : ∀ w : StackDart n A B, stackStep A B w = E (midSwap w) := fun w ↦ by
    rw [stackStep_def, Perm.mul_apply]
  have hsc_sum :
      (∀ (w : A.D) (d : A.D ⊕ B.D),
        (A.rot.sumCongr B.rot).SameCycle (Sum.inl w) d ↔
          ∃ dA, d = Sum.inl dA ∧ A.rot.SameCycle w dA) ∧
      (∀ (w : B.D) (d : A.D ⊕ B.D),
        (A.rot.sumCongr B.rot).SameCycle (Sum.inr w) d ↔
          ∃ dB, d = Sum.inr dB ∧ B.rot.SameCycle w dB) := by
    have hpowA : ∀ (m : ℤ) (w : A.D),
        ((A.rot.sumCongr B.rot) ^ m) (Sum.inl w) = Sum.inl ((A.rot ^ m) w) := fun m w ↦
      semiconj_zpow (f := Sum.inl) (fun _ ↦ rfl) m w |>.symm
    have hpowB : ∀ (m : ℤ) (w : B.D),
        ((A.rot.sumCongr B.rot) ^ m) (Sum.inr w) = Sum.inr ((B.rot ^ m) w) := fun m w ↦
      semiconj_zpow (f := Sum.inr) (fun _ ↦ rfl) m w |>.symm
    exact ⟨fun w d ↦ ⟨fun ⟨m, hm⟩ ↦ by rw [hpowA] at hm; exact ⟨(A.rot ^ m) w, hm.symm, ⟨m, rfl⟩⟩,
        fun ⟨dA, hd, ⟨m, hm⟩⟩ ↦ ⟨m, by rw [hpowA, hm, hd]⟩⟩,
      fun w d ↦ ⟨fun ⟨m, hm⟩ ↦ by rw [hpowB] at hm; exact ⟨(B.rot ^ m) w, hm.symm, ⟨m, rfl⟩⟩,
        fun ⟨dB, hd, ⟨m, hm⟩⟩ ↦ ⟨m, by rw [hpowB, hm, hd]⟩⟩⟩
  refine
    { toFun := fun F ↦
        have hstep_inv : ∀ x, F.1 (stackStep A B x) = F.1 x := fun x ↦ by
          rw [hss]; exact (F.2.1 (midSwap x)).trans (F.2.2.1 x)
        have hpow_inv : ∀ (r : ℕ) (x : StackDart n A B),
            F.1 (((stackStep A B) ^ r) x) = F.1 x := fun r x ↦ by
          induction r with
          | zero => rfl
          | succ r ih => rw [pow_succ', Perm.mul_apply, hstep_inv, ih]
        have hRmid_inv : ∀ z₁ z₂ : Rmid.D, Rmid.componentOf z₁ = Rmid.componentOf z₂ →
            F.1 z₁.1 = F.1 z₂.1 := by
          intro z₁ z₂ hc
          obtain ⟨g, rfl⟩ := Rmid.componentOf_eq_componentOf_iff.mp hc.symm
          let H : Subgroup (Perm Rmid.D) :=
            { carrier := {τ | ∀ z : Rmid.D, F.1 (τ z).1 = F.1 z.1}
              one_mem' := fun _ ↦ rfl
              mul_mem' := fun {a b} ha hb z ↦ (ha (b z)).trans (hb z)
              inv_mem' := fun {a} ha z ↦ by
                have h := ha (a.symm z)
                rw [a.apply_symm_apply] at h
                exact h.symm }
          have hle : Rmid.monodromyGroup ≤ H := by
            rw [Rmid.monodromyGroup_def, Subgroup.closure_le]
            rintro τ (rfl | rfl)
            · intro z
              have hn : ¬ IsExtOrInner z.1 :=
                fun hz ↦ z.2 (reachesExtOrInner_of_isExtOrInner hz)
              change F.1 (M.rot z.1) = F.1 z.1
              rw [midRibbonGraph_rot_of_not_isExtOrInner A B hn]
              exact F.2.2.1 z.1
            · exact fun z ↦ F.2.1 z.1
          exact (hle g.2 z₁).symm
        (⟨fun y ↦ F.1 (extOrInnerEquiv.symm y).1,
          ⟨fun y ↦ by
            dsimp only
            rw [vcompEdgeRev_def, Equiv.permCongr_apply, extOrInnerEquiv.symm_apply_apply,
              Perm.coe_firstReturn_apply]
            exact hpow_inv _ _,
           fun j ↦ by
            obtain ⟨i | i, rfl⟩ := (boundarySideEquiv n).surjective j
            · dsimp only
              rw [boundarySideEquiv_inl, extOrInnerEquiv_symm_inl_of_lt (bottomPt_lt n i),
                bdryVal_bottomPt]
              exact (F.2.2.2.1 i).2
            · dsimp only
              rw [boundarySideEquiv_inr, extOrInnerEquiv_symm_inl_of_le (le_topPt n i),
                bdryVal_topPt]
              exact (F.2.2.2.1 i).1,
           fun w ↦ by
            dsimp only
            rcases w with wA | wB
            · have hmap : Finset.univ.filter (fun d : A.D ⊕ B.D ↦
                  (A.rot.sumCongr B.rot).SameCycle (Sum.inl wA) d) =
                  (Finset.univ.filter (fun dA : A.D ↦ A.rot.SameCycle wA dA)).map
                    ⟨Sum.inl, Sum.inl_injective⟩ := by
                ext (dA | dB) <;> simp [hsc_sum.1 wA]
              rw [hmap, Finset.sum_map]
              refine (Finset.sum_congr rfl fun dA _ ↦ ?_).trans (F.2.2.2.2.1 wA)
              change (F.1 (extOrInnerEquiv.symm (Sum.inr (Sum.inl dA))).1).1 = _
              rw [extOrInnerEquiv_symm_inr_inl]
            · have hmap : Finset.univ.filter (fun d : A.D ⊕ B.D ↦
                  (A.rot.sumCongr B.rot).SameCycle (Sum.inr wB) d) =
                  (Finset.univ.filter (fun dB : B.D ↦ B.rot.SameCycle wB dB)).map
                    ⟨Sum.inr, Sum.inr_injective⟩ := by
                ext (dA | dB) <;> simp [hsc_sum.2 wB]
              rw [hmap, Finset.sum_map]
              refine (Finset.sum_congr rfl fun dB _ ↦ ?_).trans (F.2.2.2.2.2 wB)
              change (F.1 (extOrInnerEquiv.symm (Sum.inr (Sum.inr dB))).1).1 = _
              rw [extOrInnerEquiv_symm_inr_inr]⟩⟩,
         Quotient.lift (fun z : Rmid.D ↦ F.1 z.1) fun z₁ z₂ h ↦
          hRmid_inv z₁ z₂ (Quotient.sound h))
      invFun := fun ⟨fv, cm⟩ ↦
        let Ffun : StackDart n A B → NzVec k := fun x ↦
          if hx : ReachesExtOrInner A B x then
            let h := exists_pow_stackStep_isExtOrInner A B hx
            fv.1 (extOrInnerEquiv ⟨((stackStep A B) ^ Nat.find h) x, Nat.find_spec h⟩)
          else
            cm (Rmid.componentOf ⟨x, hx⟩)
        have hF_ext : ∀ (x : StackDart n A B) (hx : IsExtOrInner x),
            Ffun x = fv.1 (extOrInnerEquiv ⟨x, hx⟩) := fun x hx ↦ by
          have hr : ReachesExtOrInner A B x := reachesExtOrInner_of_isExtOrInner hx
          dsimp only [Ffun]
          rw [dite_eq_left_of_eq_true (eq_true hr)]
          have h0 : Nat.find (exists_pow_stackStep_isExtOrInner A B hr) = 0 :=
            Nat.eq_zero_of_le_zero (Nat.find_min' _ hx)
          have hsub : (⟨((stackStep A B) ^ Nat.find (exists_pow_stackStep_isExtOrInner A B hr)) x,
              Nat.find_spec (exists_pow_stackStep_isExtOrInner A B hr)⟩ :
              {w // IsExtOrInner w}) = ⟨x, hx⟩ :=
            Subtype.ext (by
              change (((stackStep A B) ^ Nat.find (exists_pow_stackStep_isExtOrInner A B hr)) x) = x
              rw [h0]; rfl)
          rw [hsub]
        have hreach_step : ∀ x, ReachesExtOrInner A B (stackStep A B x) ↔
            ReachesExtOrInner A B x := fun x ↦ by
          have hmid : ReachesExtOrInner A B (midSwap x) ↔ ReachesExtOrInner A B x := by
            by_cases hx : IsExtOrInner x
            · rw [(midSwap_eq_self_iff _).mpr hx]
            · have hm := reachesExtOrInner_rot_iff A B x
              rwa [midRibbonGraph_rot_of_not_isExtOrInner A B hx] at hm
          rw [hss]
          dsimp only [E]
          rw [← midRibbonGraph_edgeRev A B]
          exact (reachesExtOrInner_edgeRev_iff A B (midSwap x)).trans hmid
        have hF_step : ∀ x : StackDart n A B, Ffun (stackStep A B x) = Ffun x := fun x ↦ by
          by_cases hx : ReachesExtOrInner A B x
          · have hx' : ReachesExtOrInner A B (stackStep A B x) := (hreach_step x).mpr hx
            let h := exists_pow_stackStep_isExtOrInner A B hx
            let h' := exists_pow_stackStep_isExtOrInner A B hx'
            by_cases hp : IsExtOrInner x
            · rw [hF_ext x hp]
              dsimp only [Ffun]
              rw [dite_eq_left_of_eq_true (eq_true hx')]
              have hrt : Nat.find h' + 1 =
                  (stackStep A B).firstReturnTime IsExtOrInner ⟨x, hp⟩ := by
                rw [eq_comm, Perm.firstReturnTime_eq_iff]
                refine ⟨by omega, by rw [pow_succ, Perm.mul_apply]; exact Nat.find_spec h',
                  fun r hr0 hrl ↦ ?_⟩
                have hm := Nat.find_min h' (m := r - 1) (by omega)
                rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hr0] at hm
              have hsub : (⟨((stackStep A B) ^ Nat.find h') (stackStep A B x),
                  Nat.find_spec h'⟩ : {w // IsExtOrInner w}) =
                  (stackStep A B).firstReturn IsExtOrInner ⟨x, hp⟩ := Subtype.ext <| by
                rw [Perm.coe_firstReturn_apply, ← hrt, pow_succ, Perm.mul_apply]
              rw [hsub]
              have hv_eq : vcompEdgeRev A B (extOrInnerEquiv ⟨x, hp⟩) =
                  extOrInnerEquiv ((stackStep A B).firstReturn IsExtOrInner ⟨x, hp⟩) := by
                rw [vcompEdgeRev_def, Equiv.permCongr_apply, extOrInnerEquiv.symm_apply_apply]
              exact hv_eq ▸ fv.2.1 (extOrInnerEquiv ⟨x, hp⟩)
            · dsimp only [Ffun]
              rw [dite_eq_left_of_eq_true (eq_true hx'), dite_eq_left_of_eq_true (eq_true hx)]
              have hht : Nat.find h = Nat.find h' + 1 := le_antisymm
                (Nat.find_min' h (by rw [pow_succ, Perm.mul_apply]; exact Nat.find_spec h'))
                (by
                  have hpos : 1 ≤ Nat.find h := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
                    hp (by have hs := Nat.find_spec h; simpa [h0] using hs)
                  have hle : Nat.find h' ≤ Nat.find h - 1 := Nat.find_min' h' (by
                    have hs := Nat.find_spec h
                    rwa [← Nat.sub_add_cancel hpos, pow_succ, Perm.mul_apply] at hs)
                  omega)
              have hsub : (⟨((stackStep A B) ^ Nat.find h') (stackStep A B x),
                  Nat.find_spec h'⟩ : {w // IsExtOrInner w}) =
                  ⟨((stackStep A B) ^ Nat.find h) x, Nat.find_spec h⟩ := Subtype.ext <| by
                change (((stackStep A B) ^ Nat.find h') (stackStep A B x)) =
                  (((stackStep A B) ^ Nat.find h) x)
                rw [hht, pow_succ, Perm.mul_apply]
              rw [hsub]
          · have hx' : ¬ ReachesExtOrInner A B (stackStep A B x) := (hreach_step x).not.mpr hx
            have hn_ext : ¬ IsExtOrInner x := fun h ↦ hx (reachesExtOrInner_of_isExtOrInner h)
            have hn_mid : ¬ ReachesExtOrInner A B (midSwap x) := by
              have hm := (reachesExtOrInner_rot_iff A B x).not.mpr hx
              rwa [midRibbonGraph_rot_of_not_isExtOrInner A B hn_ext] at hm
            dsimp only [Ffun]
            rw [dite_eq_right_of_eq_false (eq_false hx'), dite_eq_right_of_eq_false (eq_false hx)]
            congr 1
            have hed : Rmid.edgeRev ⟨midSwap x, hn_mid⟩ = ⟨stackStep A B x, hx'⟩ :=
              Subtype.ext (hss x).symm
            have hc1 : Rmid.componentOf ⟨stackStep A B x, hx'⟩ =
                Rmid.componentOf ⟨midSwap x, hn_mid⟩ := by
              rw [← hed]; exact Rmid.componentOf_edgeRev _
            have hc2 : Rmid.componentOf ⟨midSwap x, hn_mid⟩ = Rmid.componentOf ⟨x, hx⟩ := by
              have hrot_eq : Rmid.rot ⟨x, hx⟩ = ⟨midSwap x, hn_mid⟩ :=
                Subtype.ext (midRibbonGraph_rot_of_not_isExtOrInner A B hn_ext)
              rw [← hrot_eq]; exact Rmid.componentOf_rot ⟨x, hx⟩
            exact hc1.trans hc2
        have hF_pow : ∀ (m : ℕ) (z : StackDart n A B),
            Ffun (((stackStep A B) ^ m) z) = Ffun z := fun m z ↦ by
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Perm.mul_apply, hF_step, ih]
        have hF_mid : ∀ x : StackDart n A B, Ffun (midSwap x) = Ffun x := fun x ↦ by
          by_cases hx : ReachesExtOrInner A B x
          · let h := exists_pow_stackStep_isExtOrInner A B hx
            let r := Nat.find h
            have hrev_pow : ∀ m : ℕ,
                ((stackStep A B) ^ m) (midSwap (((stackStep A B) ^ m) x)) = midSwap x := fun m ↦ by
              induction m with
              | zero => rfl
              | succ m ih =>
                have hs : stackStep A B (midSwap (stackStep A B (((stackStep A B) ^ m) x))) =
                    midSwap (((stackStep A B) ^ m) x) := by
                  rw [hss, hss, midSwap_involutive, hE_inv]
                have h1 : ((stackStep A B) ^ (m + 1)) x =
                    stackStep A B (((stackStep A B) ^ m) x) := by rw [pow_succ', Perm.mul_apply]
                have h2 : ((stackStep A B) ^ (m + 1)) (midSwap (((stackStep A B) ^ (m + 1)) x)) =
                    ((stackStep A B) ^ m)
                      (stackStep A B (midSwap (((stackStep A B) ^ (m + 1)) x))) := by
                  rw [pow_succ, Perm.mul_apply]
                rw [h2, h1, hs, ih]
            have hmid_y : midSwap (((stackStep A B) ^ r) x) = ((stackStep A B) ^ r) x :=
              (midSwap_eq_self_iff _).mpr (Nat.find_spec h)
            have heq := hrev_pow r
            rw [hmid_y] at heq
            rw [← heq, hF_pow, hF_pow]
          · have hn_ext : ¬ IsExtOrInner x := fun h ↦ hx (reachesExtOrInner_of_isExtOrInner h)
            have hn_mid : ¬ ReachesExtOrInner A B (midSwap x) := by
              have hm := (reachesExtOrInner_rot_iff A B x).not.mpr hx
              rwa [midRibbonGraph_rot_of_not_isExtOrInner A B hn_ext] at hm
            dsimp only [Ffun]
            rw [dite_eq_right_of_eq_false (eq_false hn_mid),
              dite_eq_right_of_eq_false (eq_false hx)]
            congr 1
            have hrot_eq : Rmid.rot ⟨x, hx⟩ = ⟨midSwap x, hn_mid⟩ :=
              Subtype.ext (midRibbonGraph_rot_of_not_isExtOrInner A B hn_ext)
            rw [← hrot_eq]; exact Rmid.componentOf_rot ⟨x, hx⟩
        have hF_E : ∀ x : StackDart n A B, Ffun (E x) = Ffun x := fun x ↦ by
          have he : E x = stackStep A B (midSwap x) := by rw [hss, midSwap_involutive]
          rw [he, hF_step, hF_mid]
        ⟨Ffun,
          ⟨hF_E, hF_mid,
           fun i ↦ ⟨by
              rw [hF_ext _ ((isExtOrInner_inl_inl_iff (topPt n i)).mpr (le_topPt n i)),
                extOrInnerEquiv_inl_topPt, fv.2.2.1, bdryVal_topPt],
            by
              rw [hF_ext _ ((isExtOrInner_inr_inl_iff (bottomPt n i)).mpr (bottomPt_lt n i)),
                extOrInnerEquiv_inr_bottomPt, fv.2.2.1, bdryVal_bottomPt]⟩,
           fun wA ↦ by
            have hmap : Finset.univ.filter (fun d : A.D ⊕ B.D ↦
                (A.rot.sumCongr B.rot).SameCycle (Sum.inl wA) d) =
                (Finset.univ.filter (fun dA : A.D ↦ A.rot.SameCycle wA dA)).map
                  ⟨Sum.inl, Sum.inl_injective⟩ := by
              ext (dA | dB) <;> simp [hsc_sum.1 wA]
            have hv := fv.2.2.2 (Sum.inl wA)
            rw [hmap, Finset.sum_map] at hv
            refine (Finset.sum_congr rfl fun dA _ ↦ ?_).trans hv
            rw [hF_ext (Sum.inl (Sum.inr dA)) (isExtOrInner_inl_inr dA), extOrInnerEquiv_inl_inr]
            rfl,
           fun wB ↦ by
            have hmap : Finset.univ.filter (fun d : A.D ⊕ B.D ↦
                (A.rot.sumCongr B.rot).SameCycle (Sum.inr wB) d) =
                (Finset.univ.filter (fun dB : B.D ↦ B.rot.SameCycle wB dB)).map
                  ⟨Sum.inr, Sum.inr_injective⟩ := by
              ext (dA | dB) <;> simp [hsc_sum.2 wB]
            have hv := fv.2.2.2 (Sum.inr wB)
            rw [hmap, Finset.sum_map] at hv
            refine (Finset.sum_congr rfl fun dB _ ↦ ?_).trans hv
            rw [hF_ext (Sum.inr (Sum.inr dB)) (isExtOrInner_inr_inr dB), extOrInnerEquiv_inr_inr]
            rfl⟩⟩
      left_inv := fun F ↦ Subtype.ext <| funext fun x ↦ by
        have hstep_inv : ∀ z, F.1 (stackStep A B z) = F.1 z := fun z ↦ by
          rw [hss]; exact (F.2.1 (midSwap z)).trans (F.2.2.1 z)
        have hpow_inv : ∀ (r : ℕ) (z : StackDart n A B),
            F.1 (((stackStep A B) ^ r) z) = F.1 z := fun r z ↦ by
          induction r with
          | zero => rfl
          | succ r ih => rw [pow_succ', Perm.mul_apply, hstep_inv, ih]
        dsimp only
        by_cases hx : ReachesExtOrInner A B x
        · rw [dite_eq_left_of_eq_true (eq_true hx), extOrInnerEquiv.symm_apply_apply]
          exact hpow_inv _ x
        · rw [dite_eq_right_of_eq_false (eq_false hx)]
          rfl
      right_inv := fun ⟨fv, cm⟩ ↦ by
        ext1
        · apply Subtype.ext; funext y
          dsimp only
          have hr : ReachesExtOrInner A B (extOrInnerEquiv.symm y).1 :=
            reachesExtOrInner_of_isExtOrInner (extOrInnerEquiv.symm y).2
          rw [dite_eq_left_of_eq_true (eq_true hr)]
          have h0 : Nat.find (exists_pow_stackStep_isExtOrInner A B hr) = 0 :=
            Nat.eq_zero_of_le_zero (Nat.find_min' _ (extOrInnerEquiv.symm y).2)
          have hsub : (⟨((stackStep A B) ^ Nat.find (exists_pow_stackStep_isExtOrInner A B hr))
              (extOrInnerEquiv.symm y).1,
              Nat.find_spec (exists_pow_stackStep_isExtOrInner A B hr)⟩ : {w // IsExtOrInner w}) =
              extOrInnerEquiv.symm y :=
            Subtype.ext (by
              change (((stackStep A B) ^ Nat.find _) (extOrInnerEquiv.symm y).1) =
                (extOrInnerEquiv.symm y).1
              rw [h0]; rfl)
          rw [hsub, extOrInnerEquiv.apply_symm_apply]
        · funext c
          obtain ⟨z, rfl⟩ := Rmid.componentOf_surjective c
          change (if hx : ReachesExtOrInner A B z.1 then _ else cm (Rmid.componentOf ⟨z.1, hx⟩)) =
            cm (Rmid.componentOf z)
          rw [dite_eq_right_of_eq_false (eq_false z.2)]
          exact congrArg (cm ∘ Rmid.componentOf) (Subtype.ext rfl) }

theorem transferMatPre_vcomp {n k : ℕ} (A B : PreDiagram n) :
    transferMatPre n k (A.vcomp B) = transferMatPre n k A * transferMatPre n k B := by
  classical
  ext t b
  rw [Matrix.mul_apply]
  dsimp only [transferMatPre, Matrix.of_apply]
  have hprod : ∀ m : Fin n → NzVec k,
      (((2 : ℤ) ^ k - 1) ^ Fintype.card A.circles *
        (Fintype.card (BoundaryNzFlow k A t m) : ℤ)) *
      (((2 : ℤ) ^ k - 1) ^ Fintype.card B.circles *
        (Fintype.card (BoundaryNzFlow k B m b) : ℤ)) =
      ((2 : ℤ) ^ k - 1) ^ (Fintype.card A.circles + Fintype.card B.circles) *
        ((Fintype.card (BoundaryNzFlow k A t m × BoundaryNzFlow k B m b) : ℕ) : ℤ) :=
    fun m ↦ by rw [Fintype.card_prod, Nat.cast_mul, pow_add]; ring
  simp_rw [hprod, ← Finset.mul_sum]
  have hsigma : (∑ m : Fin n → NzVec k,
      ((Fintype.card (BoundaryNzFlow k A t m × BoundaryNzFlow k B m b) : ℕ) : ℤ)) =
      (Fintype.card (Σ m : Fin n → NzVec k,
        BoundaryNzFlow k A t m × BoundaryNzFlow k B m b) : ℤ) := by
    rw [← Nat.cast_sum, Fintype.card_sigma]
  rw [hsigma]
  have hbij := Fintype.card_congr
    ((sigmaBoundaryEquivSeam A B t b).trans (seamEquivVcompProdMidCircle A B t b))
  have hcard_vcomp : Fintype.card (BoundaryNzFlow k (A.vcomp B) t b) =
      Fintype.card (RawBoundaryFlow k (A.rot.sumCongr B.rot) (vcompEdgeRev A B) t b) := rfl
  have hcir_vcomp : Fintype.card (A.vcomp B).circles =
      (Fintype.card A.circles + Fintype.card B.circles) + Fintype.card (MidCircle A B) := by
    change Fintype.card ((A.circles ⊕ B.circles) ⊕ MidCircle A B) = _
    rw [Fintype.card_sum, Fintype.card_sum]
  rw [hbij, Fintype.card_prod, Fintype.card_fun, card_nzVec, ← hcard_vcomp, hcir_vcomp,
    pow_add, pow_add]
  have hsub : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
    rw [Int.ofNat_sub (Nat.one_le_pow k 2 (by decide))]; simp
  push_cast [hsub]
  ring

/-- Multiplicative transfer-matrix representation of `ChromaticDiagram n` at $Q = 2^k$. -/
noncomputable def transferMat (n k : ℕ) :
    ChromaticDiagram n →* Matrix (Fin n → NzVec k) (Fin n → NzVec k) ℤ where
  toFun := ChromaticDiagram.lift (transferMatPre n k) fun _ _ e ↦ transferMatPre_eq_of_iso e
  map_one' := by
    rw [ChromaticDiagram.one_eq_verticalIdentity, ChromaticDiagram.verticalIdentity_def,
      ChromaticDiagram.lift_mk, transferMatPre_verticalIdentity]
  map_mul' a b := by
    induction a using ChromaticDiagram.ind with | h A =>
    induction b using ChromaticDiagram.ind with | h B =>
    rw [ChromaticDiagram.mk_mul_mk, ChromaticDiagram.lift_mk, ChromaticDiagram.lift_mk,
      ChromaticDiagram.lift_mk, transferMatPre_vcomp]

@[simp]
theorem transferMat_mk (n k : ℕ) (G : PreDiagram n) :
    transferMat n k (ChromaticDiagram.mk G) = transferMatPre n k G :=
  ChromaticDiagram.lift_mk _ _ G

/-! ### 3. Pairing `transferMat` with `flowPoly` -/

/-- Boundary Kirchhoff conservation on each block of a singleton-free noncrossing partition
`σ ∈ P_{2n}`. -/
def IsSigmaKirchhoff {n k : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n))
    (t b : Fin n → NzVec k) : Prop :=
  ∀ q ∈ σ.1.1.parts, ∑ j ∈ q, (bdryVal t b j).1 = 0

noncomputable instance instDecidableIsSigmaKirchhoff {n k : ℕ}
    (σ : SingletonFreeNoncrossingPartition (2 * n)) (t b : Fin n → NzVec k) :
    Decidable (IsSigmaKirchhoff σ t b) :=
  Classical.dec _

/-- `flowPoly σ` lifted across `PreDiagram.Iso` to `ChromaticDiagram n`. -/
noncomputable def flowPolyCD {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n)) :
    ChromaticDiagram n → Polynomial ℤ :=
  ChromaticDiagram.lift (flowPoly σ) fun _ _ e ↦ flowPoly_eq_of_iso σ e

@[simp]
theorem flowPolyCD_mk {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n)) (G : PreDiagram n) :
    flowPolyCD σ (ChromaticDiagram.mk G) = flowPoly σ G :=
  ChromaticDiagram.lift_mk _ _ G

theorem sum_sigma_transferMat_eq_eval_flowPoly {n k : ℕ}
    (σ : SingletonFreeNoncrossingPartition (2 * n)) (D : ChromaticDiagram n) :
    (∑ tb ∈ Finset.univ.filter
        (fun tb : (Fin n → NzVec k) × (Fin n → NzVec k) ↦ IsSigmaKirchhoff σ tb.1 tb.2),
      transferMat n k D tb.1 tb.2) = (flowPolyCD σ D).eval ((2 : ℤ) ^ k) := by
  induction D using ChromaticDiagram.ind with | h G =>
  rw [transferMat_mk, flowPolyCD_mk, eval_two_pow_flowPoly]
  dsimp only [transferMatPre, Matrix.of_apply]
  rw [← Finset.mul_sum]
  congr 1
  have hsum_sigma : (∑ tb ∈ Finset.univ.filter
        (fun tb : (Fin n → NzVec k) × (Fin n → NzVec k) ↦ IsSigmaKirchhoff σ tb.1 tb.2),
      (Fintype.card (BoundaryNzFlow k G tb.1 tb.2) : ℤ)) =
      (Fintype.card (Σ tb : {tb : (Fin n → NzVec k) × (Fin n → NzVec k) //
        IsSigmaKirchhoff σ tb.1 tb.2}, BoundaryNzFlow k G tb.1.1 tb.1.2) : ℤ) := by
    rw [← Nat.cast_sum, Fintype.card_sigma]
    exact congrArg (Nat.cast (R := ℤ))
      (Finset.sum_subtype
        (Finset.univ.filter
          (fun tb : (Fin n → NzVec k) × (Fin n → NzVec k) ↦ IsSigmaKirchhoff σ tb.1 tb.2))
        (fun _ ↦ by simp) fun tb ↦ Fintype.card (BoundaryNzFlow k G tb.1 tb.2))
  rw [hsum_sigma]
  congr 1
  have hset_inl : ∀ (q : Finset (Fin (2 * n))) (hq : q ∈ σ.1.1.parts),
      Finset.univ.filter (fun z : Fin (2 * n) ⊕ G.D ↦
        gluedVtx σ G z = (Sum.inl ⟨q, hq⟩ : GluedVertex σ G)) =
      q.map ⟨Sum.inl, Sum.inl_injective⟩ := fun q hq ↦ by
    refine Finset.ext fun z ↦ ?_
    rw [Finset.mem_filter, Finset.mem_map]
    rcases z with j | d
    · refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨j', hj', heq⟩ ↦ ⟨Finset.mem_univ _, ?_⟩⟩
      · have hp : σ.1.1.part j = q := congrArg Subtype.val (Sum.inl.inj h)
        exact ⟨j, hp ▸ σ.1.1.mem_part (Finset.mem_univ j), rfl⟩
      · obtain rfl : j' = j := Sum.inl.inj heq
        exact congrArg Sum.inl (Subtype.ext (σ.1.1.part_eq_of_mem hq hj'))
    · exact ⟨fun ⟨_, h⟩ ↦ (by cases h), fun ⟨_, _, h⟩ ↦ (by cases h)⟩
  have hset_inr : ∀ w : G.D,
      Finset.univ.filter (fun z : Fin (2 * n) ⊕ G.D ↦
        gluedVtx σ G z =
          (Sum.inr (Quotient.mk (Perm.SameCycle.setoid G.rot) w) : GluedVertex σ G)) =
      (Finset.univ.filter (fun d : G.D ↦ G.rot.SameCycle w d)).map
        ⟨Sum.inr, Sum.inr_injective⟩ := fun w ↦ by
    refine Finset.ext fun z ↦ ?_
    rw [Finset.mem_filter, Finset.mem_map]
    rcases z with j | d
    · exact ⟨fun ⟨_, h⟩ ↦ (by cases h), fun ⟨_, _, h⟩ ↦ (by cases h)⟩
    · refine ⟨fun ⟨_, h⟩ ↦ ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, ?_⟩, rfl⟩,
        fun ⟨d', hd', heq⟩ ↦ ⟨Finset.mem_univ _, ?_⟩⟩
      · exact (Quotient.exact (Sum.inr.inj h)).symm
      · obtain rfl : d' = d := Sum.inr.inj heq
        exact congrArg Sum.inr (Quotient.sound (Finset.mem_filter.mp hd').2.symm)
  refine Fintype.card_congr
    { toFun := fun ⟨⟨⟨t, b⟩, hsk⟩, f⟩ ↦
        ⟨f.1, ⟨f.2.1, fun v ↦ by
          rcases v with ⟨q, hq⟩ | v_in
          · rw [hset_inl q hq, Finset.sum_map]
            refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hsk q hq)
            exact congrArg Subtype.val (f.2.2.1 j)
          · induction v_in using Quotient.inductionOn with | _ w =>
            change ∑ z ∈ Finset.univ.filter (fun z : Fin (2 * n) ⊕ G.D ↦
              gluedVtx σ G z =
                (Sum.inr (Quotient.mk (Perm.SameCycle.setoid G.rot) w) : GluedVertex σ G)),
              (f.1 z).1 = 0
            rw [hset_inr w, Finset.sum_map]
            exact f.2.2.2 w⟩⟩
      invFun := fun g ↦
        let t : Fin n → NzVec k := fun i ↦ g.1 (Sum.inl (topPt n i))
        let b : Fin n → NzVec k := fun i ↦ g.1 (Sum.inl (bottomPt n i))
        have hbdry : ∀ j : Fin (2 * n), g.1 (Sum.inl j) = bdryVal t b j := fun j ↦ by
          obtain ⟨i | i, rfl⟩ := (boundarySideEquiv n).surjective j
          · rw [boundarySideEquiv_inl, bdryVal_bottomPt]
          · rw [boundarySideEquiv_inr, bdryVal_topPt]
        have hsk : IsSigmaKirchhoff σ t b := fun q hq ↦ by
          have hv := g.2.2 (Sum.inl ⟨q, hq⟩)
          rw [hset_inl q hq, Finset.sum_map] at hv
          exact (Finset.sum_congr rfl fun j _ ↦ congrArg Subtype.val (hbdry j).symm).trans hv
        ⟨⟨(t, b), hsk⟩, ⟨g.1, ⟨g.2.1, hbdry, fun w ↦ by
          have hv := g.2.2 (Sum.inr (Quotient.mk (Perm.SameCycle.setoid G.rot) w))
          rwa [hset_inr w, Finset.sum_map] at hv⟩⟩⟩
      left_inv := fun ⟨⟨⟨t, b⟩, hsk⟩, f⟩ ↦ by
        dsimp only
        refine sigma_subtype_ext
          (P := fun (tb : {tb : (Fin n → NzVec k) × (Fin n → NzVec k) //
            IsSigmaKirchhoff σ tb.1 tb.2}) g ↦ IsBoundaryNzFlow k G tb.1.1 tb.1.2 g) ?_ rfl
        exact Subtype.ext (Prod.ext
          (_root_.funext fun i ↦ (f.2.2.1 (topPt n i)).trans (bdryVal_topPt t b i))
          (_root_.funext fun i ↦ (f.2.2.1 (bottomPt n i)).trans (bdryVal_bottomPt t b i)))
      right_inv := fun _ ↦ rfl }

end Papers.arxiv_2401_06095
