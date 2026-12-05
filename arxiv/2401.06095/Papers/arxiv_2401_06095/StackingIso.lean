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

public import Papers.arxiv_2401_06095.Stacking

/-!
# Isotopy Invariance and Vertical Identity Laws for Chromatic Diagram Stacking

This module formalizes isotopy invariance and the left and right vertical identity laws of
vertical stacking `PreDiagram.vcomp` for Ethan Yi-Heng Liu, *On the Structure and Generators of
the $n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`), proved under standard Lean axioms.

## Main declarations

* `midSwap_inl_inl_of_le`, `midSwap_inl_inr`, `midSwap_inr_inl_of_lt`, `midSwap_inr_inr`:
  fixed-point evaluations of `midSwap` on outer boundary and inner darts.
* `PreDiagram.Iso.vcomp`: isotopy invariance of `PreDiagram.vcomp`.
* `PreDiagram.vcompVerticalIdentityIso`, `PreDiagram.vcomp_verticalIdentity`,
  `PreDiagram.verticalIdentityVcompIso`, and `PreDiagram.verticalIdentity_vcomp`: right and left
  vertical identity isomorphisms.

## Source correspondence

* `arXiv:2401.06095v1`, Section 2.4: well-definedness of vertical stacking on $\mathcal{G}_n$.
* `arXiv:2401.06095v1`, Section 5 (`\label{sec:generating-set}`, Remark after
  `\label{fig:generator}`): the vertical-strand identity element in $\mathcal{G}_n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. First-Return and Connected-Component Helpers -/

private theorem coe_firstReturn_eq_of_pow {α : Type*} [Finite α] (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (x : {a : α // p a}) {r : ℕ} (hr0 : 0 < r) (hrp : p ((σ ^ r) x.1))
    (hmin : ∀ k, 0 < k → k < r → ¬ p ((σ ^ k) x.1)) :
    (σ.firstReturn p x).1 = (σ ^ r) x.1 := by
  rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff p x).mpr ⟨hr0, hrp, hmin⟩]


private theorem permCongr_trans_eq {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) (σ : Perm α) :
    (e₁.trans e₂).permCongr σ = e₂.permCongr (e₁.permCongr σ) :=
  Perm.ext fun z ↦ by simp [Equiv.permCongr_apply]


private theorem iso_componentOf_iff {N₁ N₂ : PaperLib.RibbonGraph.{0}} (f : N₁.Iso N₂)
    (a b : N₁.D) :
    N₁.componentOf a = N₁.componentOf b ↔
      N₂.componentOf (f.dart a) = N₂.componentOf (f.dart b) := by
  rw [N₁.componentOf_eq_componentOf_iff, N₂.componentOf_eq_componentOf_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv g, ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv.symm g, f.dart.injective ?_⟩⟩
  · exact (congrArg (fun σ : Perm N₂.D ↦ σ (f.dart b))
      (f.coe_monodromyGroupEquiv_apply g)).trans (by simp [Equiv.permCongr_apply, hg])
  · have hc := congrArg (fun σ : Perm N₂.D ↦ σ (f.dart b))
      (f.coe_monodromyGroupEquiv_apply (f.monodromyGroupEquiv.symm g))
    rw [MulEquiv.apply_symm_apply] at hc
    simpa [Equiv.permCongr_apply] using hc.symm.trans hg

private noncomputable def isoConnectedComponentEquiv {N₁ N₂ : PaperLib.RibbonGraph.{0}}
    (f : N₁.Iso N₂) : N₁.ConnectedComponent ≃ N₂.ConnectedComponent :=
  Equiv.ofBijective
    (Quotient.map f.dart fun x y h ↦
      Quotient.exact ((iso_componentOf_iff f x y).mp (Quotient.sound h)))
    ⟨Quotient.ind₂ fun x y h ↦
      (iso_componentOf_iff f x y).mpr (Quotient.sound (Quotient.exact h)),
      Quotient.ind fun y ↦ ⟨N₁.componentOf (f.dart.symm y),
        by change N₂.componentOf (f.dart (f.dart.symm y)) = N₂.componentOf y; simp⟩⟩


/-! ### 2. Isotopy Invariance of Vertical Stacking (`PreDiagram.Iso.vcomp`) -/

/-- `midSwap` fixes upper-boundary darts of the top diagram. -/
theorem midSwap_inl_inl_of_le {n : ℕ} {A B : PreDiagram n} {k : Fin (2 * n)}
    (hk : n ≤ k.val) : midSwap (A := A) (B := B) (Sum.inl (Sum.inl k)) = Sum.inl (Sum.inl k) :=
  (midSwap_eq_self_iff (A := A) (B := B) (Sum.inl (Sum.inl k))).mpr hk

/-- `midSwap` fixes inner darts of the top diagram. -/
theorem midSwap_inl_inr {n : ℕ} {A B : PreDiagram n} (d : A.D) :
    midSwap (A := A) (B := B) (Sum.inl (Sum.inr d)) = Sum.inl (Sum.inr d) :=
  (midSwap_eq_self_iff (A := A) (B := B) (Sum.inl (Sum.inr d))).mpr trivial

/-- `midSwap` fixes lower-boundary darts of the bottom diagram. -/
theorem midSwap_inr_inl_of_lt {n : ℕ} {A B : PreDiagram n} {k : Fin (2 * n)}
    (hk : k.val < n) : midSwap (A := A) (B := B) (Sum.inr (Sum.inl k)) = Sum.inr (Sum.inl k) :=
  (midSwap_eq_self_iff (A := A) (B := B) (Sum.inr (Sum.inl k))).mpr hk

/-- `midSwap` fixes inner darts of the bottom diagram. -/
theorem midSwap_inr_inr {n : ℕ} {A B : PreDiagram n} (d : B.D) :
    midSwap (A := A) (B := B) (Sum.inr (Sum.inr d)) = Sum.inr (Sum.inr d) :=
  (midSwap_eq_self_iff (A := A) (B := B) (Sum.inr (Sum.inr d))).mpr trivial

private def stackDartEquiv {n : ℕ} {A₁ A₂ B₁ B₂ : PreDiagram n}
    (eA : A₁.Iso A₂) (eB : B₁.Iso B₂) : StackDart n A₁ B₁ ≃ StackDart n A₂ B₂ :=
  ((Equiv.refl (Fin (2 * n))).sumCongr eA.dartEquiv).sumCongr
    ((Equiv.refl (Fin (2 * n))).sumCongr eB.dartEquiv)

private theorem stackDartEquiv_isExtOrInner {n : ℕ} {A₁ A₂ B₁ B₂ : PreDiagram n}
    (eA : A₁.Iso A₂) (eB : B₁.Iso B₂) (x : StackDart n A₁ B₁) :
    IsExtOrInner (stackDartEquiv eA eB x) ↔ IsExtOrInner x := by
  rcases x with (k | d) | (k | d) <;> rfl

private theorem stackDartEquiv_midSwap {n : ℕ} {A₁ A₂ B₁ B₂ : PreDiagram n}
    (eA : A₁.Iso A₂) (eB : B₁.Iso B₂) (x : StackDart n A₁ B₁) :
    stackDartEquiv eA eB (midSwap x) = midSwap (stackDartEquiv eA eB x) := by
  rcases x with (k | d) | (k | d)
  · by_cases hk : k.val < n
    · rw [midSwap_inl_inl_of_lt hk]
      simp only [stackDartEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
      rw [midSwap_inl_inl_of_lt hk]
    · have hle : n ≤ k.val := Nat.le_of_not_lt hk
      rw [midSwap_inl_inl_of_le hle]
      simp only [stackDartEquiv, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
      rw [midSwap_inl_inl_of_le hle]
  · rw [midSwap_inl_inr]
    simp only [stackDartEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    rw [midSwap_inl_inr]
  · by_cases hk : n ≤ k.val
    · rw [midSwap_inr_inl_of_le hk]
      simp only [stackDartEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
      rw [midSwap_inr_inl_of_le hk]
    · have hlt : k.val < n := Nat.lt_of_not_le hk
      rw [midSwap_inr_inl_of_lt hlt]
      simp only [stackDartEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
      rw [midSwap_inr_inl_of_lt hlt]
  · rw [midSwap_inr_inr]
    simp only [stackDartEquiv, Equiv.sumCongr_apply, Sum.map_inr]
    rw [midSwap_inr_inr]

private theorem stackDartEquiv_edgeRev {n : ℕ} {A₁ A₂ B₁ B₂ : PreDiagram n}
    (eA : A₁.Iso A₂) (eB : B₁.Iso B₂) (x : StackDart n A₁ B₁) :
    stackDartEquiv eA eB ((A₁.edgeRev.sumCongr B₁.edgeRev) x) =
      (A₂.edgeRev.sumCongr B₂.edgeRev) (stackDartEquiv eA eB x) := by
  rcases x with x | x
  · exact congrArg Sum.inl (eA.map_edgeRev x)
  · exact congrArg Sum.inr (eB.map_edgeRev x)

private theorem extOrInnerEquiv_stackDartEquiv {n : ℕ} {A₁ A₂ B₁ B₂ : PreDiagram n}
    (eA : A₁.Iso A₂) (eB : B₁.Iso B₂) (x : {z : StackDart n A₁ B₁ // IsExtOrInner z}) :
    extOrInnerEquiv ⟨stackDartEquiv eA eB x.1,
      (stackDartEquiv_isExtOrInner eA eB x.1).mpr x.2⟩ =
      ((Equiv.refl (Fin (2 * n))).sumCongr (eA.dartEquiv.sumCongr eB.dartEquiv))
        (extOrInnerEquiv x) := by
  rcases x with ⟨(k | d) | (k | d), hx⟩
  · have hk : n ≤ k.val := hx
    change extOrInnerEquiv ⟨Sum.inl (Sum.inl k), hk⟩ =
      ((Equiv.refl _).sumCongr _) (extOrInnerEquiv ⟨Sum.inl (Sum.inl k), hk⟩)
    rw [extOrInnerEquiv_inl_inl k hk, extOrInnerEquiv_inl_inl k hk]; rfl
  · change extOrInnerEquiv ⟨Sum.inl (Sum.inr (eA.dartEquiv d)), trivial⟩ =
      ((Equiv.refl _).sumCongr _) (extOrInnerEquiv ⟨Sum.inl (Sum.inr d), trivial⟩)
    rw [extOrInnerEquiv_inl_inr, extOrInnerEquiv_inl_inr]; rfl
  · have hk : k.val < n := hx
    change extOrInnerEquiv ⟨Sum.inr (Sum.inl k), hk⟩ =
      ((Equiv.refl _).sumCongr _) (extOrInnerEquiv ⟨Sum.inr (Sum.inl k), hk⟩)
    rw [extOrInnerEquiv_inr_inl k hk, extOrInnerEquiv_inr_inl k hk]; rfl
  · change extOrInnerEquiv ⟨Sum.inr (Sum.inr (eB.dartEquiv d)), trivial⟩ =
      ((Equiv.refl _).sumCongr _) (extOrInnerEquiv ⟨Sum.inr (Sum.inr d), trivial⟩)
    rw [extOrInnerEquiv_inr_inr, extOrInnerEquiv_inr_inr]; rfl

private theorem midRibbonGraphIso_map_rot {n : ℕ} {A₁ A₂ B₁ B₂ : PreDiagram n}
    (eA : A₁.Iso A₂) (eB : B₁.Iso B₂) (x : StackDart n A₁ B₁) :
    stackDartEquiv eA eB ((midRibbonGraph A₁ B₁).rot x) =
      (midRibbonGraph A₂ B₂).rot (stackDartEquiv eA eB x) := by
  by_cases hx : IsExtOrInner x
  · have hx' : IsExtOrInner (stackDartEquiv eA eB x) :=
      (stackDartEquiv_isExtOrInner eA eB x).mpr hx
    rw [midRibbonGraph_rot_of_isExtOrInner A₁ B₁ hx, midRibbonGraph_rot_of_isExtOrInner A₂ B₂ hx']
    have hsymm := congrArg (extOrInnerEquiv (A := A₂) (B := B₂)).symm
      (extOrInnerEquiv_stackDartEquiv eA eB
        (extOrInnerEquiv.symm (((finRotate (2 * n))⁻¹.sumCongr (A₁.rot.sumCongr B₁.rot))
          (extOrInnerEquiv ⟨x, hx⟩))))
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hsymm
    refine (congrArg Subtype.val hsymm).trans (congrArg (fun u ↦ (extOrInnerEquiv.symm u).1) ?_)
    rw [show (⟨stackDartEquiv eA eB x, hx'⟩ : {z // IsExtOrInner z}) =
      ⟨stackDartEquiv eA eB x, (stackDartEquiv_isExtOrInner eA eB x).mpr hx⟩ from rfl,
      extOrInnerEquiv_stackDartEquiv eA eB ⟨x, hx⟩]
    rcases extOrInnerEquiv ⟨x, hx⟩ with k | (d | d)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (eA.map_rot d)
    · exact congrArg (Sum.inr ∘ Sum.inr) (eB.map_rot d)
  · have hx' : ¬ IsExtOrInner (stackDartEquiv eA eB x) :=
      (stackDartEquiv_isExtOrInner eA eB x).not.mpr hx
    rw [midRibbonGraph_rot_of_not_isExtOrInner A₁ B₁ hx,
      midRibbonGraph_rot_of_not_isExtOrInner A₂ B₂ hx', stackDartEquiv_midSwap]

private def midRibbonGraphIso {n : ℕ} {A₁ A₂ B₁ B₂ : PreDiagram n}
    (eA : A₁.Iso A₂) (eB : B₁.Iso B₂) :
    (midRibbonGraph A₁ B₁).Iso (midRibbonGraph A₂ B₂) where
  dart := stackDartEquiv eA eB
  map_rot x := midRibbonGraphIso_map_rot eA eB x
  map_edgeRev x := stackDartEquiv_edgeRev eA eB x

private theorem reachesExtOrInner_stackDartEquiv_iff {n : ℕ} {A₁ A₂ B₁ B₂ : PreDiagram n}
    (eA : A₁.Iso A₂) (eB : B₁.Iso B₂) (x : StackDart n A₁ B₁) :
    ReachesExtOrInner A₁ B₁ x ↔ ReachesExtOrInner A₂ B₂ (stackDartEquiv eA eB x) := by
  let fM := midRibbonGraphIso eA eB
  simp only [reachesExtOrInner_iff]
  refine ⟨fun ⟨y, hy, hc⟩ ↦ ⟨stackDartEquiv eA eB y,
      (stackDartEquiv_isExtOrInner eA eB y).mpr hy, (iso_componentOf_iff fM x y).mp hc⟩,
    fun ⟨y', hy', hc⟩ ↦ ⟨(stackDartEquiv eA eB).symm y',
      (stackDartEquiv_isExtOrInner eA eB _).mp (by simpa using hy'),
      (iso_componentOf_iff fM x ((stackDartEquiv eA eB).symm y')).mpr (by
        change (midRibbonGraph A₂ B₂).componentOf (stackDartEquiv eA eB x) =
          (midRibbonGraph A₂ B₂).componentOf
            (stackDartEquiv eA eB ((stackDartEquiv eA eB).symm y'))
        simpa using hc)⟩⟩

/-- Vertical stacking respects isotopy of chromatic pre-diagrams. -/
noncomputable def PreDiagram.Iso.vcomp {n : ℕ} {A₁ A₂ B₁ B₂ : PreDiagram n}
    (eA : A₁.Iso A₂) (eB : B₁.Iso B₂) : (A₁.vcomp B₁).Iso (A₂.vcomp B₂) where
  dartEquiv := eA.dartEquiv.sumCongr eB.dartEquiv
  isolatedEquiv := eA.isolatedEquiv.sumCongr eB.isolatedEquiv
  circleEquiv := (eA.circleEquiv.sumCongr eB.circleEquiv).sumCongr <| by
    let fM := midRibbonGraphIso eA eB
    exact isoConnectedComponentEquiv (N₁ := @PaperLib.RibbonGraph.restrict (midRibbonGraph A₁ B₁)
      (fun x ↦ ¬ ReachesExtOrInner A₁ B₁ x)
      (fun x ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner A₁ B₁ x))
      (fun x ↦ (reachesExtOrInner_rot_iff A₁ B₁ x).not)
      (fun x ↦ (reachesExtOrInner_edgeRev_iff A₁ B₁ x).not))
      (N₂ := @PaperLib.RibbonGraph.restrict (midRibbonGraph A₂ B₂)
        (fun x ↦ ¬ ReachesExtOrInner A₂ B₂ x)
        (fun x ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner A₂ B₂ x))
        (fun x ↦ (reachesExtOrInner_rot_iff A₂ B₂ x).not)
        (fun x ↦ (reachesExtOrInner_edgeRev_iff A₂ B₂ x).not))
      { dart := (stackDartEquiv eA eB).subtypeEquiv
          fun x ↦ (reachesExtOrInner_stackDartEquiv_iff eA eB x).not
        map_rot x := Subtype.ext (fM.map_rot x.1)
        map_edgeRev x := Subtype.ext (fM.map_edgeRev x.1) }
  map_rot d := by
    rcases d with d | d
    · exact congrArg Sum.inl (eA.map_rot d)
    · exact congrArg Sum.inr (eB.map_rot d)
  map_edgeRev x := by
    let φ := stackDartEquiv eA eB
    let ψ := (Equiv.refl (Fin (2 * n))).sumCongr (eA.dartEquiv.sumCongr eB.dartEquiv)
    let y : Fin (2 * n) ⊕ (A₁.D ⊕ B₁.D) := x
    have hst : φ.permCongr (stackStep A₁ B₁) = stackStep A₂ B₂ := by
      ext z; rw [Equiv.permCongr_apply, stackStep_def, stackStep_def, Perm.mul_apply,
        Perm.mul_apply, stackDartEquiv_edgeRev, stackDartEquiv_midSwap, Equiv.apply_symm_apply]
    have hfr := Perm.permCongr_firstReturn φ (stackStep A₁ B₁) IsExtOrInner IsExtOrInner
      fun z ↦ (stackDartEquiv_isExtOrInner eA eB z).symm
    rw [hst] at hfr
    have hcomp : (φ.subtypeEquiv fun z ↦ (stackDartEquiv_isExtOrInner eA eB z).symm).trans
        extOrInnerEquiv = extOrInnerEquiv.trans ψ :=
      Equiv.ext fun z ↦ extOrInnerEquiv_stackDartEquiv eA eB z
    change ψ (vcompEdgeRev A₁ B₁ y) = vcompEdgeRev A₂ B₂ (ψ y)
    rw [vcompEdgeRev_def, vcompEdgeRev_def]
    have h1 : ψ (extOrInnerEquiv.permCongr ((stackStep A₁ B₁).firstReturn IsExtOrInner) y) =
        (extOrInnerEquiv.trans ψ).permCongr ((stackStep A₁ B₁).firstReturn IsExtOrInner) (ψ y) := by
      simp [Equiv.permCongr_apply]
    rw [h1, ← hcomp, permCongr_trans_eq, hfr]

/-! ### 3. Vertical Identity Laws -/

private instance isEmpty_verticalIdentity_D (n : ℕ) :
    IsEmpty (PreDiagram.verticalIdentity n).D :=
  ⟨fun d ↦ by
    obtain ⟨k, hk⟩ := (PreDiagram.not_isInnerDart_iff _ d).mp
      (((PreDiagram.isBasisPreDiagram_iff _).mp
        (PreDiagram.isBasisPreDiagram_verticalIdentity n)).1 d)
    obtain ⟨i | i, hi⟩ := (boundarySideEquiv n).surjective k
    · rw [boundarySideEquiv_inl] at hi
      have hrev := PreDiagram.verticalIdentity_edgeRev_topPt n i; rw [hi, ← hk] at hrev
      exact absurd ((PreDiagram.verticalIdentity n).edgeRev.injective hrev) (by simp)
    · rw [boundarySideEquiv_inr] at hi
      have hrev := PreDiagram.verticalIdentity_edgeRev_bottomPt n i; rw [hi, ← hk] at hrev
      exact absurd ((PreDiagram.verticalIdentity n).edgeRev.injective hrev) (by simp)⟩

private instance isEmpty_verticalIdentity_isolated (n : ℕ) :
    IsEmpty (PreDiagram.verticalIdentity n).isolatedVertices :=
  ((PreDiagram.isBasisPreDiagram_iff _).mp (PreDiagram.isBasisPreDiagram_verticalIdentity n)).2.1

private instance isEmpty_verticalIdentity_circles (n : ℕ) :
    IsEmpty (PreDiagram.verticalIdentity n).circles :=
  ((PreDiagram.isBasisPreDiagram_iff _).mp
    (PreDiagram.isBasisPreDiagram_verticalIdentity n)).2.2.1

private theorem verticalIdentity_edgeRev_inl (n : ℕ) (k : Fin (2 * n)) :
    (PreDiagram.verticalIdentity n).edgeRev (Sum.inl k) =
      Sum.inl ⟨2 * n - 1 - k.val, by omega⟩ := by
  by_cases hk : k.val < n
  · rw [show k = bottomPt n ⟨k.val, hk⟩ from Fin.ext (by simp),
      PreDiagram.verticalIdentity_edgeRev_bottomPt]; congr 1; ext; simp
  · rw [show k = topPt n ⟨2 * n - 1 - k.val, by omega⟩ from Fin.ext (by simp; omega),
      PreDiagram.verticalIdentity_edgeRev_topPt]; congr 1; ext; simp; omega

private theorem stackStep_vcomp_verticalIdentity_inl_of_lt {n : ℕ} (A : PreDiagram n)
    {k : Fin (2 * n)} (hk : k.val < n) :
    stackStep A (PreDiagram.verticalIdentity n) (Sum.inl (Sum.inl k)) = Sum.inr (Sum.inl k) := by
  rw [stackStep_def, Perm.mul_apply, midSwap_inl_inl_of_lt hk]
  change Sum.inr ((PreDiagram.verticalIdentity n).edgeRev (Sum.inl ⟨2 * n - 1 - k.val, _⟩)) = _
  rw [verticalIdentity_edgeRev_inl]; congr 2; ext; simp; omega

private theorem stackStep_vcomp_verticalIdentity_inr {n : ℕ} (A : PreDiagram n)
    (k : Fin (2 * n)) :
    stackStep A (PreDiagram.verticalIdentity n) (Sum.inr (Sum.inl k)) =
      if k.val < n then Sum.inr (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩)
      else Sum.inl (A.edgeRev (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩)) := by
  rw [stackStep_def, Perm.mul_apply]; split_ifs with hk
  · rw [midSwap_inr_inl_of_lt hk]; exact congrArg Sum.inr (verticalIdentity_edgeRev_inl n k)
  · rw [midSwap_inr_inl_of_le (Nat.le_of_not_lt hk)]; rfl

private theorem stackStep_vcomp_verticalIdentity_inl_ext {n : ℕ} (A : PreDiagram n)
    {x : Fin (2 * n) ⊕ A.D} (hx : IsExtOrInner (A := A) (B := PreDiagram.verticalIdentity n)
      (Sum.inl x)) :
    stackStep A (PreDiagram.verticalIdentity n) (Sum.inl x) = Sum.inl (A.edgeRev x) := by
  rw [stackStep_def, Perm.mul_apply, (midSwap_eq_self_iff _).mpr hx]; rfl

private instance isEmpty_midCircle_vcomp_verticalIdentity {n : ℕ} (A : PreDiagram n) :
    IsEmpty (MidCircle A (PreDiagram.verticalIdentity n)) := by
  let M := midRibbonGraph A (PreDiagram.verticalIdentity n)
  have hreach : ∀ x : StackDart n A (PreDiagram.verticalIdentity n),
      ReachesExtOrInner A (PreDiagram.verticalIdentity n) x := fun x ↦ by
    rw [reachesExtOrInner_iff]
    rcases x with (k | d) | (k | d)
    · by_cases hk : k.val < n
      · refine ⟨Sum.inr (Sum.inl k), hk, ?_⟩
        have hrot : M.rot (Sum.inl (Sum.inl k)) =
            Sum.inr (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) := by
          rw [midRibbonGraph_rot_of_not_isExtOrInner _ _ (by change ¬ (n ≤ k.val); omega),
            midSwap_inl_inl_of_lt hk]
        have hedge : M.edgeRev (Sum.inr (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩)) =
            Sum.inr (Sum.inl k) := by
          change Sum.inr ((PreDiagram.verticalIdentity n).edgeRev _) = _
          rw [verticalIdentity_edgeRev_inl]; congr 2; ext; simp; omega
        rw [← M.componentOf_rot (Sum.inl (Sum.inl k) : M.D), hrot,
          ← M.componentOf_edgeRev (Sum.inr (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) : M.D), hedge]
      · exact ⟨Sum.inl (Sum.inl k), Nat.le_of_not_lt hk, rfl⟩
    · exact ⟨Sum.inl (Sum.inr d), trivial, rfl⟩
    · by_cases hk : k.val < n
      · exact ⟨Sum.inr (Sum.inl k), hk, rfl⟩
      · refine ⟨Sum.inr (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩),
          by change 2 * n - 1 - k.val < n; omega, ?_⟩
        rw [← M.componentOf_edgeRev (Sum.inr (Sum.inl k) : M.D)]
        exact congrArg (M.componentOf ∘ Sum.inr) (verticalIdentity_edgeRev_inl n k)
    · exact (isEmpty_verticalIdentity_D n).elim d
  refine ⟨Quotient.ind fun x ↦ (x.2 (hreach x.1)).elim⟩

private theorem stackStep_verticalIdentity_vcomp_inr_of_le {n : ℕ} (A : PreDiagram n)
    {k : Fin (2 * n)} (hk : n ≤ k.val) :
    stackStep (PreDiagram.verticalIdentity n) A (Sum.inr (Sum.inl k)) = Sum.inl (Sum.inl k) := by
  rw [stackStep_def, Perm.mul_apply, midSwap_inr_inl_of_le hk]
  change Sum.inl ((PreDiagram.verticalIdentity n).edgeRev (Sum.inl ⟨2 * n - 1 - k.val, _⟩)) = _
  rw [verticalIdentity_edgeRev_inl]; congr 2; ext; simp; omega

private theorem stackStep_verticalIdentity_vcomp_inl {n : ℕ} (A : PreDiagram n)
    (k : Fin (2 * n)) :
    stackStep (PreDiagram.verticalIdentity n) A (Sum.inl (Sum.inl k)) =
      if n ≤ k.val then Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩)
      else Sum.inr (A.edgeRev (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩)) := by
  rw [stackStep_def, Perm.mul_apply]; split_ifs with hk
  · rw [midSwap_inl_inl_of_le hk]; exact congrArg Sum.inl (verticalIdentity_edgeRev_inl n k)
  · rw [midSwap_inl_inl_of_lt (Nat.lt_of_not_le hk)]; rfl

private theorem stackStep_verticalIdentity_vcomp_inr_ext {n : ℕ} (A : PreDiagram n)
    {x : Fin (2 * n) ⊕ A.D} (hx : IsExtOrInner (A := PreDiagram.verticalIdentity n) (B := A)
      (Sum.inr x)) :
    stackStep (PreDiagram.verticalIdentity n) A (Sum.inr x) = Sum.inr (A.edgeRev x) := by
  rw [stackStep_def, Perm.mul_apply, (midSwap_eq_self_iff _).mpr hx]; rfl

private instance isEmpty_midCircle_verticalIdentity_vcomp {n : ℕ} (A : PreDiagram n) :
    IsEmpty (MidCircle (PreDiagram.verticalIdentity n) A) := by
  let M := midRibbonGraph (PreDiagram.verticalIdentity n) A
  have hreach : ∀ x : StackDart n (PreDiagram.verticalIdentity n) A,
      ReachesExtOrInner (PreDiagram.verticalIdentity n) A x := fun x ↦ by
    rw [reachesExtOrInner_iff]
    rcases x with (k | d) | (k | d)
    · by_cases hk : n ≤ k.val
      · exact ⟨Sum.inl (Sum.inl k), hk, rfl⟩
      · refine ⟨Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩),
          by change n ≤ 2 * n - 1 - k.val; omega, ?_⟩
        rw [← M.componentOf_edgeRev (Sum.inl (Sum.inl k) : M.D)]
        exact congrArg (M.componentOf ∘ Sum.inl) (verticalIdentity_edgeRev_inl n k)
    · exact (isEmpty_verticalIdentity_D n).elim d
    · by_cases hk : n ≤ k.val
      · refine ⟨Sum.inl (Sum.inl k), hk, ?_⟩
        have hrot : M.rot (Sum.inr (Sum.inl k)) =
            Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) := by
          rw [midRibbonGraph_rot_of_not_isExtOrInner _ _ (by change ¬ (k.val < n); omega),
            midSwap_inr_inl_of_le hk]
        have hedge : M.edgeRev (Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩)) =
            Sum.inl (Sum.inl k) := by
          change Sum.inl ((PreDiagram.verticalIdentity n).edgeRev _) = _
          rw [verticalIdentity_edgeRev_inl]; congr 2; ext; simp; omega
        rw [← M.componentOf_rot (Sum.inr (Sum.inl k) : M.D), hrot,
          ← M.componentOf_edgeRev (Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) : M.D), hedge]
      · exact ⟨Sum.inr (Sum.inl k), Nat.lt_of_not_le hk, rfl⟩
    · exact ⟨Sum.inr (Sum.inr d), trivial, rfl⟩
  refine ⟨Quotient.ind fun x ↦ (x.2 (hreach x.1)).elim⟩

/-- Right vertical identity isomorphism `(A.vcomp (verticalIdentity n)).Iso A`. -/
noncomputable def PreDiagram.vcompVerticalIdentityIso {n : ℕ} (A : PreDiagram n) :
    (A.vcomp (PreDiagram.verticalIdentity n)).Iso A :=
  let φ : A.D ⊕ (PreDiagram.verticalIdentity n).D ≃ A.D := Equiv.sumEmpty _ _
  { dartEquiv := φ
    isolatedEquiv := Equiv.sumEmpty _ _
    circleEquiv :=
      ((Equiv.sumEmpty A.circles (PreDiagram.verticalIdentity n).circles).sumCongr
        (Equiv.refl (MidCircle A (PreDiagram.verticalIdentity n)))).trans
        (Equiv.sumEmpty A.circles (MidCircle A (PreDiagram.verticalIdentity n)))
    map_rot := fun | Sum.inl _ => rfl | Sum.inr d => (isEmpty_verticalIdentity_D n).elim d
    map_edgeRev := fun x ↦ by
      let σ := stackStep A (PreDiagram.verticalIdentity n)
      let p : StackDart n A (PreDiagram.verticalIdentity n) → Prop := IsExtOrInner
      let ψ : Fin (2 * n) ⊕ (A.D ⊕ (PreDiagram.verticalIdentity n).D) ≃ Fin (2 * n) ⊕ A.D :=
        (Equiv.refl (Fin (2 * n))).sumCongr φ
      let y : Fin (2 * n) ⊕ (A.D ⊕ (PreDiagram.verticalIdentity n).D) := x
      change ψ (vcompEdgeRev A (PreDiagram.verticalIdentity n) y) = A.edgeRev (ψ y)
      have hland : ∀ (z0 : {a : StackDart n A (PreDiagram.verticalIdentity n) // p a})
          (m : ℕ) (hm : 0 < m) (hnot : ∀ j, 0 < j → j < m → ¬ p ((σ ^ j) z0.1))
          (u : Fin (2 * n) ⊕ A.D) (hAu : (σ ^ m) z0.1 = Sum.inl (A.edgeRev u)),
          ψ (extOrInnerEquiv (σ.firstReturn p z0)) = A.edgeRev u := by
        intro z0 m hm hnot u hAu
        rcases hval : A.edgeRev u with k' | d'
        · by_cases hk' : n ≤ k'.val
          · have hfr : σ.firstReturn p z0 = ⟨Sum.inl (Sum.inl k'), hk'⟩ := Subtype.ext <|
              (coe_firstReturn_eq_of_pow σ p z0 hm (by rw [hAu, hval]; exact hk') hnot).trans
                (hAu.trans (congrArg Sum.inl hval))
            rw [hfr, extOrInnerEquiv_inl_inl k' hk']; rfl
          · have hk'_lt : k'.val < n := Nat.lt_of_not_le hk'
            have hm1 : (σ ^ (m + 1)) z0.1 = Sum.inr (Sum.inl k') := by
              rw [pow_succ', Perm.mul_apply, hAu, hval,
                stackStep_vcomp_verticalIdentity_inl_of_lt A hk'_lt]
            have hfr : σ.firstReturn p z0 = ⟨Sum.inr (Sum.inl k'), hk'_lt⟩ := Subtype.ext <|
              (coe_firstReturn_eq_of_pow σ p z0 (by omega) (by rw [hm1]; exact hk'_lt)
                fun j hj0 hj1 ↦ by
                  rcases Nat.lt_trichotomy j m with hlt | rfl | hgt
                  · exact hnot j hj0 hlt
                  · rw [hAu, hval]; exact hk'
                  · omega).trans hm1
            rw [hfr, extOrInnerEquiv_inr_inl k' hk'_lt]; rfl
        · have hfr : σ.firstReturn p z0 = ⟨Sum.inl (Sum.inr d'), trivial⟩ := Subtype.ext <|
            (coe_firstReturn_eq_of_pow σ p z0 hm (by rw [hAu, hval]; trivial) hnot).trans
              (hAu.trans (congrArg Sum.inl hval))
          rw [hfr, extOrInnerEquiv_inl_inr d']; rfl
      rw [vcompEdgeRev_def, Equiv.permCongr_apply]
      rcases y with k | (d | d)
      · by_cases hk : k.val < n
        · rw [extOrInnerEquiv_symm_inl_of_lt hk]
          have h1 : σ (Sum.inr (Sum.inl k)) = Sum.inr (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) :=
            by rw [stackStep_vcomp_verticalIdentity_inr]; simp [hk]
          have h2 : (σ ^ 2) (Sum.inr (Sum.inl k)) = Sum.inl (A.edgeRev (Sum.inl k)) := by
            rw [pow_two, Perm.mul_apply, h1, stackStep_vcomp_verticalIdentity_inr,
              ite_eq_right_iff.mpr (by dsimp; omega)]
            congr 3; ext; simp; omega
          exact hland ⟨Sum.inr (Sum.inl k), hk⟩ 2 (by omega) (fun j hj0 hj2 ↦ by
            obtain rfl : j = 1 := by omega
            rw [pow_one, h1]; change ¬ (2 * n - 1 - k.val < n); omega) (Sum.inl k) h2
        · have hle : n ≤ k.val := Nat.le_of_not_lt hk
          rw [extOrInnerEquiv_symm_inl_of_le hle]
          exact hland ⟨Sum.inl (Sum.inl k), hle⟩ 1 (by omega) (fun _ _ _ ↦ by omega)
            (Sum.inl k) (by rw [pow_one]; exact stackStep_vcomp_verticalIdentity_inl_ext A hle)
      · rw [extOrInnerEquiv_symm_inr_inl d]
        exact hland ⟨Sum.inl (Sum.inr d), trivial⟩ 1 (by omega) (fun _ _ _ ↦ by omega)
          (Sum.inr d) (by rw [pow_one]; exact stackStep_vcomp_verticalIdentity_inl_ext A trivial)
      · exact (isEmpty_verticalIdentity_D n).elim d }

/-- Right vertical identity law in `PreDiagram n`. -/
theorem PreDiagram.vcomp_verticalIdentity {n : ℕ} (A : PreDiagram n) :
    Nonempty ((A.vcomp (PreDiagram.verticalIdentity n)).Iso A) :=
  ⟨PreDiagram.vcompVerticalIdentityIso A⟩

/-- Left vertical identity isomorphism `((verticalIdentity n).vcomp A).Iso A`. -/
noncomputable def PreDiagram.verticalIdentityVcompIso {n : ℕ} (A : PreDiagram n) :
    ((PreDiagram.verticalIdentity n).vcomp A).Iso A :=
  let φ : (PreDiagram.verticalIdentity n).D ⊕ A.D ≃ A.D := Equiv.emptySum _ _
  { dartEquiv := φ
    isolatedEquiv := Equiv.emptySum _ _
    circleEquiv :=
      ((Equiv.emptySum (PreDiagram.verticalIdentity n).circles A.circles).sumCongr
        (Equiv.refl (MidCircle (PreDiagram.verticalIdentity n) A))).trans
        (Equiv.sumEmpty A.circles (MidCircle (PreDiagram.verticalIdentity n) A))
    map_rot := fun | Sum.inl d => (isEmpty_verticalIdentity_D n).elim d | Sum.inr _ => rfl
    map_edgeRev := fun x ↦ by
      let σ := stackStep (PreDiagram.verticalIdentity n) A
      let p : StackDart n (PreDiagram.verticalIdentity n) A → Prop := IsExtOrInner
      let ψ : Fin (2 * n) ⊕ ((PreDiagram.verticalIdentity n).D ⊕ A.D) ≃ Fin (2 * n) ⊕ A.D :=
        (Equiv.refl (Fin (2 * n))).sumCongr φ
      let y : Fin (2 * n) ⊕ ((PreDiagram.verticalIdentity n).D ⊕ A.D) := x
      change ψ (vcompEdgeRev (PreDiagram.verticalIdentity n) A y) = A.edgeRev (ψ y)
      have hland : ∀ (z0 : {a : StackDart n (PreDiagram.verticalIdentity n) A // p a})
          (m : ℕ) (hm : 0 < m) (hnot : ∀ j, 0 < j → j < m → ¬ p ((σ ^ j) z0.1))
          (u : Fin (2 * n) ⊕ A.D) (hAu : (σ ^ m) z0.1 = Sum.inr (A.edgeRev u)),
          ψ (extOrInnerEquiv (σ.firstReturn p z0)) = A.edgeRev u := by
        intro z0 m hm hnot u hAu
        rcases hval : A.edgeRev u with k' | d'
        · by_cases hk' : k'.val < n
          · have hfr : σ.firstReturn p z0 = ⟨Sum.inr (Sum.inl k'), hk'⟩ := Subtype.ext <|
              (coe_firstReturn_eq_of_pow σ p z0 hm (by rw [hAu, hval]; exact hk') hnot).trans
                (hAu.trans (congrArg Sum.inr hval))
            rw [hfr, extOrInnerEquiv_inr_inl k' hk']; rfl
          · have hk'_le : n ≤ k'.val := Nat.le_of_not_lt hk'
            have hm1 : (σ ^ (m + 1)) z0.1 = Sum.inl (Sum.inl k') := by
              rw [pow_succ', Perm.mul_apply, hAu, hval,
                stackStep_verticalIdentity_vcomp_inr_of_le A hk'_le]
            have hfr : σ.firstReturn p z0 = ⟨Sum.inl (Sum.inl k'), hk'_le⟩ := Subtype.ext <|
              (coe_firstReturn_eq_of_pow σ p z0 (by omega) (by rw [hm1]; exact hk'_le)
                fun j hj0 hj1 ↦ by
                  rcases Nat.lt_trichotomy j m with hlt | rfl | hgt
                  · exact hnot j hj0 hlt
                  · rw [hAu, hval]; exact hk'
                  · omega).trans hm1
            rw [hfr, extOrInnerEquiv_inl_inl k' hk'_le]; rfl
        · have hfr : σ.firstReturn p z0 = ⟨Sum.inr (Sum.inr d'), trivial⟩ := Subtype.ext <|
            (coe_firstReturn_eq_of_pow σ p z0 hm (by rw [hAu, hval]; trivial) hnot).trans
              (hAu.trans (congrArg Sum.inr hval))
          rw [hfr, extOrInnerEquiv_inr_inr d']; rfl
      rw [vcompEdgeRev_def, Equiv.permCongr_apply]
      rcases y with k | (d | d)
      · by_cases hk : n ≤ k.val
        · rw [extOrInnerEquiv_symm_inl_of_le hk]
          have h1 : σ (Sum.inl (Sum.inl k)) = Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) :=
            by rw [stackStep_verticalIdentity_vcomp_inl]; simp [hk]
          have h2 : (σ ^ 2) (Sum.inl (Sum.inl k)) = Sum.inr (A.edgeRev (Sum.inl k)) := by
            rw [pow_two, Perm.mul_apply, h1, stackStep_verticalIdentity_vcomp_inl,
              ite_eq_right_iff.mpr (by dsimp; omega)]
            congr 3; ext; simp; omega
          exact hland ⟨Sum.inl (Sum.inl k), hk⟩ 2 (by omega) (fun j hj0 hj2 ↦ by
            obtain rfl : j = 1 := by omega
            rw [pow_one, h1]; change ¬ (n ≤ 2 * n - 1 - k.val); omega) (Sum.inl k) h2
        · have hlt : k.val < n := Nat.lt_of_not_le hk
          rw [extOrInnerEquiv_symm_inl_of_lt hlt]
          exact hland ⟨Sum.inr (Sum.inl k), hlt⟩ 1 (by omega) (fun _ _ _ ↦ by omega)
            (Sum.inl k) (by rw [pow_one]; exact stackStep_verticalIdentity_vcomp_inr_ext A hlt)
      · exact (isEmpty_verticalIdentity_D n).elim d
      · rw [extOrInnerEquiv_symm_inr_inr d]
        exact hland ⟨Sum.inr (Sum.inr d), trivial⟩ 1 (by omega) (fun _ _ _ ↦ by omega)
          (Sum.inr d) (by rw [pow_one]; exact stackStep_verticalIdentity_vcomp_inr_ext A trivial) }

/-- Left vertical identity law in `PreDiagram n`. -/
theorem PreDiagram.verticalIdentity_vcomp {n : ℕ} (A : PreDiagram n) :
    Nonempty (((PreDiagram.verticalIdentity n).vcomp A).Iso A) :=
  ⟨PreDiagram.verticalIdentityVcompIso A⟩


end Papers.arxiv_2401_06095
