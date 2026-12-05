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

public import Papers.arxiv_2401_06095.Diagram
public import Papers.arxiv_2401_06095.PlanarRibbon

/-!
# Planar Pre-Diagram Surgeries for the Chromatic Relations

This module constructs concrete planar pre-diagram surgeries for inner-edge contraction,
inner-edge deletion, two-valent vertex smoothing, edge subdivision, and circle addition for Ethan
Yi-Heng Liu, *On the Structure and Generators of the $n$th-order Chromatic Algebra*
(`arXiv:2401.06095v1`), proved under standard Lean axioms.

## Main declarations

* `PreDiagram.addCircle` and `ChromaticDiagram.addCircle`: adjoining one closed vertexless circle.
* `PreDiagram.deleteNonLoopInnerEdge`, `PreDiagram.contractNonLoopInnerEdge`, and
  `PreDiagram.deleteLoopInnerEdge`: planar deletion and contraction of inner edges preserving disk
  planarity and tracking newly isolated zero-valent inner vertices.
* `PreDiagram.smoothTwoValentLoop`, `PreDiagram.smoothTwoValentEdge`, `PreDiagram.subdivideEdge`,
  and `PreDiagram.smoothSubdivideEdgeIso`: deleting $2$-valent inner vertices and subdividing
  edges up to isotopy.

## Source correspondence

* `arXiv:2401.06095v1`, Section 3.1: planar contraction,
  deletion, and two-valent vertex smoothing on chromatic diagrams.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. Adjoining Closed Vertexless Circles -/

@[simp]
theorem PreDiagram.edgeRev_edgeRev {n : ℕ} (G : PreDiagram n) (z : Fin (2 * n) ⊕ G.D) :
    G.edgeRev (G.edgeRev z) = z :=
  (TauCeti.isPerfectMatching_iff.mp G.isPerfectMatching_edgeRev).1 z

theorem PreDiagram.edgeRev_ne_self {n : ℕ} (G : PreDiagram n) (z : Fin (2 * n) ⊕ G.D) :
    G.edgeRev z ≠ z :=
  (TauCeti.isPerfectMatching_iff.mp G.isPerfectMatching_edgeRev).2 z

/-- Adjoining one closed vertexless circle to a pre-diagram. -/
@[expose] def PreDiagram.addCircle {n : ℕ} (G : PreDiagram n) : PreDiagram n where
  D := G.D
  fintypeD := G.fintypeD
  decidableEqD := G.decidableEqD
  rot := G.rot
  edgeRev := G.edgeRev
  isPerfectMatching_edgeRev := G.isPerfectMatching_edgeRev
  isolatedVertices := G.isolatedVertices
  fintypeIsolated := G.fintypeIsolated
  decidableEqIsolated := G.decidableEqIsolated
  circles := G.circles ⊕ Unit
  fintypeCircles := inferInstance
  decidableEqCircles := inferInstance
  isPlanar := G.isPlanar

/-- Adjoining one closed vertexless circle to a chromatic diagram. -/
def ChromaticDiagram.addCircle {n : ℕ} : ChromaticDiagram n → ChromaticDiagram n :=
  ChromaticDiagram.lift (fun G ↦ ChromaticDiagram.mk G.addCircle) fun _ _ e ↦
    ChromaticDiagram.sound ⟨e.dartEquiv, e.isolatedEquiv,
      e.circleEquiv.sumCongr (Equiv.refl Unit), e.map_rot, e.map_edgeRev⟩

@[simp]
theorem ChromaticDiagram.addCircle_mk {n : ℕ} (G : PreDiagram n) :
    (ChromaticDiagram.mk G).addCircle = ChromaticDiagram.mk G.addCircle :=
  ChromaticDiagram.lift_mk _ _ G

@[simp]
theorem ChromaticDiagram.circleCount_addCircle {n : ℕ} (G : ChromaticDiagram n) :
    G.addCircle.circleCount = G.circleCount + 1 := by
  induction G using ChromaticDiagram.ind with
  | h G => simp [PreDiagram.addCircle, Fintype.card_sum]

/-! ### 2. Inner-Edge Deletion and Contraction -/

/-- Embedding of boundary and surviving interior darts `{x : G.D // x ≠ d₁ ∧ x ≠ d₂}` into
`Fin (2 * n) ⊕ G.D`. -/
@[expose] def embedSurviving {n : ℕ} {D : Type} {d₁ d₂ : D} :
    Fin (2 * n) ⊕ {x : D // x ≠ d₁ ∧ x ≠ d₂} → Fin (2 * n) ⊕ D :=
  Sum.map id Subtype.val

theorem embedSurviving_injective {n : ℕ} {D : Type} {d₁ d₂ : D} :
    Function.Injective (@embedSurviving n D d₁ d₂) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩

@[simp]
theorem embedSurviving_inl {n : ℕ} {D : Type} {d₁ d₂ : D} (k : Fin (2 * n)) :
    embedSurviving (d₁ := d₁) (d₂ := d₂) (Sum.inl k) = Sum.inl k := by rfl

@[simp]
theorem embedSurviving_inr {n : ℕ} {D : Type} {d₁ d₂ : D}
    (x : {x : D // x ≠ d₁ ∧ x ≠ d₂}) :
    embedSurviving (n := n) (Sum.inr x) = Sum.inr x.1 := by rfl

/-- Predicate on `Fin (2 * n) ⊕ D` retaining all boundary darts and interior darts `x ≠ d₁, d₂`. -/
@[expose] def keepAugPair {n : ℕ} {D : Type} (d₁ d₂ : D) : Fin (2 * n) ⊕ D → Prop
  | Sum.inl _ => True
  | Sum.inr x => x ≠ d₁ ∧ x ≠ d₂

instance instDecidableKeepAugPair {n : ℕ} {D : Type} [DecidableEq D] (d₁ d₂ : D) :
    DecidablePred (@keepAugPair n D d₁ d₂)
  | Sum.inl _ => isTrue trivial
  | Sum.inr x => inferInstanceAs (Decidable (x ≠ d₁ ∧ x ≠ d₂))

/-- Equivalence splitting `{z : Fin (2 * n) ⊕ D // keepAugPair d₁ d₂ z}` as a disjoint sum. -/
def keepAugEquiv {n : ℕ} {D : Type} (d₁ d₂ : D) :
    {z : Fin (2 * n) ⊕ D // keepAugPair d₁ d₂ z} ≃
      Fin (2 * n) ⊕ {x : D // x ≠ d₁ ∧ x ≠ d₂} where
  toFun
    | ⟨Sum.inl k, _⟩ => Sum.inl k
    | ⟨Sum.inr x, hx⟩ => Sum.inr ⟨x, hx⟩
  invFun
    | Sum.inl k => ⟨Sum.inl k, trivial⟩
    | Sum.inr x => ⟨Sum.inr x.1, x.2⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, _⟩ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

theorem embedSurviving_keepAugEquiv {n : ℕ} {D : Type} (d₁ d₂ : D)
    (z : {w : Fin (2 * n) ⊕ D // keepAugPair d₁ d₂ w}) :
    embedSurviving (keepAugEquiv d₁ d₂ z) = z.1 := by
  rcases z with ⟨k | x, _⟩ <;> rfl

theorem edgeRev_inr_symm {n : ℕ} (G : PreDiagram n) {d d' : G.D}
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') :
    G.edgeRev (Sum.inr d') = Sum.inr d := by
  rw [← hrev, G.edgeRev_edgeRev]

theorem keepAugPair_edgeRev_iff {n : ℕ} (G : PreDiagram n) {d d' : G.D}
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (z : Fin (2 * n) ⊕ G.D) :
    keepAugPair d d' (G.edgeRev z) ↔ keepAugPair d d' z := by
  have hrev' := edgeRev_inr_symm G hrev
  have hiff : ∀ w : Fin (2 * n) ⊕ G.D, keepAugPair d d' w ↔ w ≠ Sum.inr d ∧ w ≠ Sum.inr d' := by
    rintro (k | x) <;> simp [keepAugPair]
  rw [hiff, hiff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (h ▸ hrev), fun h ↦ h1 (h ▸ hrev')⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by rw [← G.edgeRev_edgeRev z, h, hrev]),
      fun h ↦ h1 (by rw [← G.edgeRev_edgeRev z, h, hrev'])⟩⟩

/-- Restricted edge-reversal permutation on boundary and surviving interior darts after removing an
inner edge `{d, d'}`. -/
def PreDiagram.innerDeleteEdgeRev {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') :
    Perm (Fin (2 * n) ⊕ {x : G.D // x ≠ d ∧ x ≠ d'}) :=
  (keepAugEquiv d d').permCongr (G.edgeRev.subtypePerm (keepAugPair_edgeRev_iff G hrev))

@[simp]
theorem PreDiagram.embedSurviving_innerDeleteEdgeRev {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d')
    (y : Fin (2 * n) ⊕ {x : G.D // x ≠ d ∧ x ≠ d'}) :
    embedSurviving (G.innerDeleteEdgeRev d d' hrev y) = G.edgeRev (embedSurviving y) := by
  dsimp only [PreDiagram.innerDeleteEdgeRev, Equiv.permCongr_apply]
  rw [embedSurviving_keepAugEquiv]
  rcases y with k | x <;> rfl

theorem isPerfectMatching_innerDeleteEdgeRev {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') :
    TauCeti.IsPerfectMatching (G.innerDeleteEdgeRev d d' hrev) := by
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun y ↦ embedSurviving_injective ?_, fun y hy ↦ ?_⟩
  · rw [G.embedSurviving_innerDeleteEdgeRev, G.embedSurviving_innerDeleteEdgeRev,
      G.edgeRev_edgeRev]
  · have hv := congrArg embedSurviving hy
    rw [G.embedSurviving_innerDeleteEdgeRev] at hv
    exact G.edgeRev_ne_self (embedSurviving y) hv

theorem isPlanar_innerDelete {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') :
    (augRibbonGraphAux n {x : G.D // x ≠ d ∧ x ≠ d'}
      (G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d')) (G.innerDeleteEdgeRev d d' hrev)
      (isPerfectMatching_innerDeleteEdgeRev G d d' hrev)).eulerChar =
    2 * ((augRibbonGraphAux n {x : G.D // x ≠ d ∧ x ≠ d'}
      (G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d')) (G.innerDeleteEdgeRev d d' hrev)
      (isPerfectMatching_innerDeleteEdgeRev G d d' hrev)).componentCount : ℤ) := by
  let keepD : G.D → Prop := fun x ↦ x ≠ d ∧ x ≠ d'
  let hk := keepAugPair_edgeRev_iff G hrev
  let decK : DecidablePred (keepAugPair d d' : G.augRibbonGraph.D → Prop) :=
    instDecidableKeepAugPair d d'
  let delG := @deleteEdges G.augRibbonGraph (keepAugPair d d') decK hk
  let iso : delG.Iso (augRibbonGraphAux n {x : G.D // x ≠ d ∧ x ≠ d'}
      (G.rot.firstReturn keepD) (G.innerDeleteEdgeRev d d' hrev)
      (isPerfectMatching_innerDeleteEdgeRev G d d' hrev)) :=
    { dart := keepAugEquiv (n := n) d d'
      map_rot := fun z ↦ by
        let z' : {w : Fin (2 * n) ⊕ G.D // keepAugPair d d' w} := z
        let σAug : Perm (Fin (2 * n) ⊕ G.D) := (finRotate (2 * n))⁻¹.sumCongr G.rot
        change keepAugEquiv (n := n) d d'
          (@Perm.firstReturn _ _ σAug (keepAugPair d d') (instDecidableKeepAugPair d d') z') =
          ((finRotate (2 * n))⁻¹.sumCongr (G.rot.firstReturn keepD))
            (keepAugEquiv (n := n) d d' z')
        rcases z' with ⟨k | x, hx⟩
        · have hstep : σAug (Sum.inl k) = Sum.inl ((finRotate (2 * n))⁻¹ k) := rfl
          have hfr := σAug.firstReturn_apply_of_apply (keepAugPair d d')
            (x := ⟨Sum.inl k, trivial⟩) (by rw [hstep]; trivial)
          have hsub : σAug.firstReturn (keepAugPair d d') ⟨Sum.inl k, trivial⟩ =
              ⟨Sum.inl ((finRotate (2 * n))⁻¹ k), trivial⟩ :=
            Subtype.ext ((congrArg Subtype.val hfr).trans hstep)
          rw [hsub]; rfl
        · let r := G.rot.firstReturnTime keepD ⟨x, hx⟩
          have hpow : ∀ m : ℕ, (σAug ^ m) (Sum.inr x) = Sum.inr ((G.rot ^ m) x) := fun m ↦ by
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [pow_succ' σAug m, Perm.mul_apply, ih, pow_succ' G.rot m, Perm.mul_apply]; rfl
          have hrt : σAug.firstReturnTime (keepAugPair d d') ⟨Sum.inr x, hx⟩ = r :=
            (σAug.firstReturnTime_eq_iff (keepAugPair d d') ⟨Sum.inr x, hx⟩).mpr
              ⟨G.rot.firstReturnTime_pos _ _, by
                rw [hpow]; exact G.rot.pow_firstReturnTime_apply_prop keepD ⟨x, hx⟩,
               fun m hm0 hmr ↦ by
                rw [hpow]
                exact G.rot.not_prop_pow_apply_of_lt_firstReturnTime _ ⟨x, hx⟩ hm0 hmr⟩
          have hval : (σAug.firstReturn (keepAugPair d d') ⟨Sum.inr x, hx⟩).1 =
              Sum.inr (G.rot.firstReturn keepD ⟨x, hx⟩).1 := by
            rw [Perm.coe_firstReturn_apply, hrt, hpow, Perm.coe_firstReturn_apply]
          have hsub : σAug.firstReturn (keepAugPair d d') ⟨Sum.inr x, hx⟩ =
              ⟨Sum.inr (G.rot.firstReturn keepD ⟨x, hx⟩).1,
                (G.rot.firstReturn keepD ⟨x, hx⟩).2⟩ := Subtype.ext hval
          rw [hsub]; rfl
      map_edgeRev := fun z ↦ by
        let z' : {w : Fin (2 * n) ⊕ G.D // keepAugPair d d' w} := z
        change keepAugEquiv (n := n) d d' (G.edgeRev.subtypePerm hk z') =
          G.innerDeleteEdgeRev d d' hrev (keepAugEquiv (n := n) d d' z')
        dsimp only [PreDiagram.innerDeleteEdgeRev, Equiv.permCongr_apply]
        rw [Equiv.symm_apply_apply] }
  exact (@IsComponentPlanar.deleteEdges G.augRibbonGraph G.isPlanar
    (keepAugPair d d') decK hk).of_iso iso

theorem isPlanar_innerContract {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') :
    (augRibbonGraphAux n {x : G.D // x ≠ d ∧ x ≠ d'}
      ((Equiv.swap d d' * G.rot).firstReturn (fun x ↦ x ≠ d ∧ x ≠ d'))
      (G.innerDeleteEdgeRev d d' hrev)
      (isPerfectMatching_innerDeleteEdgeRev G d d' hrev)).eulerChar =
    2 * ((augRibbonGraphAux n {x : G.D // x ≠ d ∧ x ≠ d'}
      ((Equiv.swap d d' * G.rot).firstReturn (fun x ↦ x ≠ d ∧ x ≠ d'))
      (G.innerDeleteEdgeRev d d' hrev)
      (isPerfectMatching_innerDeleteEdgeRev G d d' hrev)).componentCount : ℤ) := by
  classical
  let keepD : G.D → Prop := fun x ↦ x ≠ d ∧ x ≠ d'
  let conG := contractEdge G.augRibbonGraph (Sum.inr d)
  let keepCon : Fin (2 * n) ⊕ G.D → Prop :=
    fun z ↦ z ≠ Sum.inr d ∧ z ≠ G.edgeRev (Sum.inr d)
  have hkeep_iff : ∀ z : Fin (2 * n) ⊕ G.D, keepCon z ↔ keepAugPair d d' z := by
    rintro (k | x)
    · change (Sum.inl k ≠ Sum.inr d ∧ Sum.inl k ≠ G.edgeRev (Sum.inr d)) ↔ True
      rw [hrev]; simp
    · change (Sum.inr x ≠ Sum.inr d ∧ Sum.inr x ≠ G.edgeRev (Sum.inr d)) ↔ (x ≠ d ∧ x ≠ d')
      rw [hrev]; simp
  let dartEq : conG.D ≃ Fin (2 * n) ⊕ {x : G.D // x ≠ d ∧ x ≠ d'} :=
    (Equiv.subtypeEquivRight hkeep_iff).trans (keepAugEquiv (n := n) d d')
  let σCon : Perm (Fin (2 * n) ⊕ G.D) :=
    Equiv.swap (Sum.inr d) (G.edgeRev (Sum.inr d)) * ((finRotate (2 * n))⁻¹.sumCongr G.rot)
  let σIn : Perm G.D := Equiv.swap d d' * G.rot
  have hσ_inl : ∀ k : Fin (2 * n),
      σCon (Sum.inl k) = Sum.inl ((finRotate (2 * n))⁻¹ k) := fun k ↦ by
    dsimp only [σCon]; rw [Perm.mul_apply, hrev]
    change Equiv.swap (Sum.inr d) (Sum.inr d') (Sum.inl ((finRotate (2 * n))⁻¹ k)) = _
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hσ_inr : ∀ x : G.D, σCon (Sum.inr x) = Sum.inr (σIn x) := fun x ↦ by
    dsimp only [σCon, σIn]; rw [Perm.mul_apply, Perm.mul_apply, hrev]
    change Equiv.swap (Sum.inr d) (Sum.inr d') (Sum.inr (G.rot x)) = Sum.inr _
    rcases eq_or_ne (G.rot x) d with h | h1
    · rw [h, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · rcases eq_or_ne (G.rot x) d' with h | h2
      · rw [h, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2]),
          Equiv.swap_apply_of_ne_of_ne h1 h2]
  let iso : conG.Iso (augRibbonGraphAux n {x : G.D // x ≠ d ∧ x ≠ d'}
      (σIn.firstReturn keepD) (G.innerDeleteEdgeRev d d' hrev)
      (isPerfectMatching_innerDeleteEdgeRev G d d' hrev)) :=
    { dart := dartEq
      map_rot := fun z ↦ by
        let z' : {w : Fin (2 * n) ⊕ G.D // keepCon w} := z
        change dartEq (σCon.firstReturn keepCon z') =
          ((finRotate (2 * n))⁻¹.sumCongr (σIn.firstReturn keepD)) (dartEq z')
        rcases z' with ⟨k | x, hz⟩
        · have hfr := σCon.firstReturn_apply_of_apply keepCon (x := ⟨Sum.inl k, hz⟩)
            (by rw [hσ_inl]; exact (hkeep_iff _).mpr trivial)
          have hval : (σCon.firstReturn keepCon ⟨Sum.inl k, hz⟩).1 =
              Sum.inl ((finRotate (2 * n))⁻¹ k) := (congrArg Subtype.val hfr).trans (hσ_inl k)
          change keepAugEquiv (n := n) d d' ⟨(σCon.firstReturn keepCon ⟨Sum.inl k, hz⟩).1,
            (hkeep_iff _).mp (σCon.firstReturn keepCon ⟨Sum.inl k, hz⟩).2⟩ =
            Sum.inl ((finRotate (2 * n))⁻¹ k)
          have hsub : (⟨(σCon.firstReturn keepCon ⟨Sum.inl k, hz⟩).1,
              (hkeep_iff _).mp (σCon.firstReturn keepCon ⟨Sum.inl k, hz⟩).2⟩ :
              {w // keepAugPair d d' w}) =
              ⟨Sum.inl ((finRotate (2 * n))⁻¹ k), trivial⟩ := Subtype.ext hval
          rw [hsub]; rfl
        · have hx : keepD x := (hkeep_iff (Sum.inr x)).mp hz
          let r := σIn.firstReturnTime keepD ⟨x, hx⟩
          have hpow : ∀ m : ℕ, (σCon ^ m) (Sum.inr x) = Sum.inr ((σIn ^ m) x) := fun m ↦ by
            induction m with
            | zero => rfl
            | succ m ih =>
              have hrhs : (σIn ^ (m + 1)) x = σIn ((σIn ^ m) x) := by
                rw [pow_succ', Perm.mul_apply]
              rw [pow_succ', Perm.mul_apply, ih, hσ_inr, hrhs]
          have hrt : σCon.firstReturnTime keepCon ⟨Sum.inr x, hz⟩ = r :=
            (σCon.firstReturnTime_eq_iff keepCon ⟨Sum.inr x, hz⟩).mpr
              ⟨σIn.firstReturnTime_pos _ _, by
                rw [hpow, hkeep_iff]
                exact σIn.pow_firstReturnTime_apply_prop keepD ⟨x, hx⟩,
               fun m hm0 hmr ↦ by
                rw [hpow, hkeep_iff]
                exact σIn.not_prop_pow_apply_of_lt_firstReturnTime _ ⟨x, hx⟩ hm0 hmr⟩
          have hval : (σCon.firstReturn keepCon ⟨Sum.inr x, hz⟩).1 =
              Sum.inr (σIn.firstReturn keepD ⟨x, hx⟩).1 := by
            rw [Perm.coe_firstReturn_apply, hrt, hpow, Perm.coe_firstReturn_apply]
          change keepAugEquiv (n := n) d d' ⟨(σCon.firstReturn keepCon ⟨Sum.inr x, hz⟩).1, _⟩ =
            Sum.inr (σIn.firstReturn keepD ⟨x, hx⟩)
          have hsub : (⟨(σCon.firstReturn keepCon ⟨Sum.inr x, hz⟩).1,
              (hkeep_iff _).mp (σCon.firstReturn keepCon ⟨Sum.inr x, hz⟩).2⟩ :
              {w // keepAugPair d d' w}) =
              ⟨Sum.inr (σIn.firstReturn keepD ⟨x, hx⟩).1,
                (σIn.firstReturn keepD ⟨x, hx⟩).2⟩ := Subtype.ext hval
          rw [hsub]; rfl
      map_edgeRev := fun z ↦ by
        let z' : {w : Fin (2 * n) ⊕ G.D // keepCon w} := z
        let w' : {w : Fin (2 * n) ⊕ G.D // keepAugPair d d' w} :=
          ⟨z'.1, (hkeep_iff z'.1).mp z'.2⟩
        change keepAugEquiv (n := n) d d'
          ⟨G.edgeRev z'.1, (keepAugPair_edgeRev_iff G hrev z'.1).mpr w'.2⟩ =
          G.innerDeleteEdgeRev d d' hrev (keepAugEquiv (n := n) d d' w')
        dsimp only [PreDiagram.innerDeleteEdgeRev, Equiv.permCongr_apply]
        rw [Equiv.symm_apply_apply]; rfl }
  exact (IsComponentPlanar.contractEdge G.isPlanar (Sum.inr d)).of_iso iso

/-- Deleting a non-loop inner edge `{d, d'}` from `G`, converting any $1$-valent endpoint into a
zero-valent isolated inner vertex so that total inner-vertex count is preserved. -/
@[expose] def PreDiagram.deleteNonLoopInnerEdge {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') : PreDiagram n where
  D := {x : G.D // x ≠ d ∧ x ≠ d'}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d')
  edgeRev := G.innerDeleteEdgeRev d d' hrev
  isPerfectMatching_edgeRev := isPerfectMatching_innerDeleteEdgeRev G d d' hrev
  isolatedVertices := G.isolatedVertices ⊕ {b : Bool // if b then G.rot d = d else G.rot d' = d'}
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := isPlanar_innerDelete G d d' hrev

/-- Contracting a non-loop inner edge `{d, d'}` in `G`, converting a contracted isolated $K_2$
component (`G.rot d = d ∧ G.rot d' = d'`) into a zero-valent isolated inner vertex. -/
@[expose] def PreDiagram.contractNonLoopInnerEdge {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') : PreDiagram n where
  D := {x : G.D // x ≠ d ∧ x ≠ d'}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := (Equiv.swap d d' * G.rot).firstReturn (fun x ↦ x ≠ d ∧ x ≠ d')
  edgeRev := G.innerDeleteEdgeRev d d' hrev
  isPerfectMatching_edgeRev := isPerfectMatching_innerDeleteEdgeRev G d d' hrev
  isolatedVertices := G.isolatedVertices ⊕ {_u : Unit // G.rot d = d ∧ G.rot d' = d'}
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := isPlanar_innerContract G d d' hrev

/-- Deleting a loop inner edge `{d, d'}` from `G`, converting a $2$-valent isolated loop vertex
(`G.rot d = d' ∧ G.rot d' = d`) into a zero-valent isolated inner vertex. -/
@[expose] def PreDiagram.deleteLoopInnerEdge {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') : PreDiagram n where
  D := {x : G.D // x ≠ d ∧ x ≠ d'}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d')
  edgeRev := G.innerDeleteEdgeRev d d' hrev
  isPerfectMatching_edgeRev := isPerfectMatching_innerDeleteEdgeRev G d d' hrev
  isolatedVertices := G.isolatedVertices ⊕ {_u : Unit // G.rot d = d' ∧ G.rot d' = d}
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := isPlanar_innerDelete G d d' hrev

/-- Smoothing a $2$-valent inner vertex `{d₁, d₂}` whose two darts form a self-loop
(`G.edgeRev (Sum.inr d₁) = Sum.inr d₂`), producing a closed vertexless circle. -/
@[expose] def PreDiagram.smoothTwoValentLoop {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hrev : G.edgeRev (Sum.inr d₁) = Sum.inr d₂) : PreDiagram n where
  D := {x : G.D // x ≠ d₁ ∧ x ≠ d₂}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := G.rot.firstReturn (fun x ↦ x ≠ d₁ ∧ x ≠ d₂)
  edgeRev := G.innerDeleteEdgeRev d₁ d₂ hrev
  isPerfectMatching_edgeRev := isPerfectMatching_innerDeleteEdgeRev G d₁ d₂ hrev
  isolatedVertices := G.isolatedVertices
  fintypeIsolated := G.fintypeIsolated
  decidableEqIsolated := G.decidableEqIsolated
  circles := G.circles ⊕ Unit
  fintypeCircles := inferInstance
  decidableEqCircles := inferInstance
  isPlanar := isPlanar_innerDelete G d₁ d₂ hrev

/-! ### 3. Smoothing Non-Loop Two-Valent Vertices -/

theorem twoValent_rot_keep {D : Type} {rot : Perm D} {d₁ d₂ : D}
    (hr₁ : rot d₁ = d₂) (hr₂ : rot d₂ = d₁) (x : D) :
    (rot x ≠ d₁ ∧ rot x ≠ d₂) ↔ (x ≠ d₁ ∧ x ≠ d₂) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (h ▸ hr₁), fun h ↦ h1 (h ▸ hr₂)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (rot.injective (h.trans hr₂.symm)),
      fun h ↦ h1 (rot.injective (h.trans hr₁.symm))⟩⟩

theorem edgeRev_mem_keepAugPair_of_ne {n : ℕ} (G : PreDiagram n) {d₁ d₂ : G.D}
    (hne : d₁ ≠ d₂) (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) :
    keepAugPair d₁ d₂ (G.edgeRev (Sum.inr d₁)) ∧
      keepAugPair d₁ d₂ (G.edgeRev (Sum.inr d₂)) ∧
      G.edgeRev (Sum.inr d₁) ≠ G.edgeRev (Sum.inr d₂) := by
  have hnloop' : G.edgeRev (Sum.inr d₂) ≠ Sum.inr d₁ := fun h ↦
    hnloop (by rw [← h, G.edgeRev_edgeRev])
  have hkiff : ∀ w : Fin (2 * n) ⊕ G.D, keepAugPair d₁ d₂ w ↔ w ≠ Sum.inr d₁ ∧ w ≠ Sum.inr d₂ := by
    rintro (k | x) <;> simp [keepAugPair]
  exact ⟨(hkiff _).mpr ⟨G.edgeRev_ne_self _, hnloop⟩,
    (hkiff _).mpr ⟨hnloop', G.edgeRev_ne_self _⟩,
    fun h ↦ hne (Sum.inr.inj (G.edgeRev.injective h))⟩

/-- Rewired half-edge reversal map obtained by smoothing the $2$-valent vertex `{d₁, d₂}`. -/
def smoothEdgeRevSubFun {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂)
    (z : {w : Fin (2 * n) ⊕ G.D // keepAugPair d₁ d₂ w}) :
    {w : Fin (2 * n) ⊕ G.D // keepAugPair d₁ d₂ w} :=
  let h := edgeRev_mem_keepAugPair_of_ne G hne hnloop
  if h1 : z.1 = G.edgeRev (Sum.inr d₁) then ⟨G.edgeRev (Sum.inr d₂), h.2.1⟩
  else if h2 : z.1 = G.edgeRev (Sum.inr d₂) then ⟨G.edgeRev (Sum.inr d₁), h.1⟩
  else ⟨G.edgeRev z.1, by
    rcases hp : G.edgeRev z.1 with k | x
    · trivial
    · refine ⟨fun hx1 ↦ h1 ?_, fun hx2 ↦ h2 ?_⟩
      · exact (G.edgeRev_edgeRev z.1).symm.trans
          (congrArg G.edgeRev (hp.trans (congrArg Sum.inr hx1)))
      · exact (G.edgeRev_edgeRev z.1).symm.trans
          (congrArg G.edgeRev (hp.trans (congrArg Sum.inr hx2)))⟩

theorem involutive_smoothEdgeRevSubFun {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) :
    Function.Involutive (smoothEdgeRevSubFun G d₁ d₂ hne hnloop) ∧
      ∀ z, smoothEdgeRevSubFun G d₁ d₂ hne hnloop z ≠ z := by
  have hmem := edgeRev_mem_keepAugPair_of_ne G hne hnloop
  refine ⟨fun z ↦ Subtype.ext ?_, fun z hz ↦ ?_⟩
  · dsimp only [smoothEdgeRevSubFun]
    by_cases h1 : z.1 = G.edgeRev (Sum.inr d₁)
    · simp [h1, hmem.2.2.symm]
    · by_cases h2 : z.1 = G.edgeRev (Sum.inr d₂)
      · simp [h2, hmem.2.2.symm]
      · simp only [h1, h2, ↓reduceDIte]
        have hn1 : G.edgeRev z.1 ≠ G.edgeRev (Sum.inr d₁) := fun h ↦ by
          have hk : keepAugPair d₁ d₂ (Sum.inr d₁) := (G.edgeRev.injective h) ▸ z.2
          exact hk.1 rfl
        have hn2 : G.edgeRev z.1 ≠ G.edgeRev (Sum.inr d₂) := fun h ↦ by
          have hk : keepAugPair d₁ d₂ (Sum.inr d₂) := (G.edgeRev.injective h) ▸ z.2
          exact hk.2 rfl
        simp only [hn1, hn2, ↓reduceDIte]
        exact G.edgeRev_edgeRev z.1
  · have hv := congrArg Subtype.val hz
    dsimp only [smoothEdgeRevSubFun] at hv
    by_cases h1 : z.1 = G.edgeRev (Sum.inr d₁)
    · simp only [h1, ↓reduceDIte] at hv; exact hmem.2.2 hv.symm
    · by_cases h2 : z.1 = G.edgeRev (Sum.inr d₂)
      · simp only [h1, ↓reduceDIte] at hv
        simp only [h2, ↓reduceDIte] at hv
        exact hmem.2.2 hv
      · simp only [h1, h2, ↓reduceDIte] at hv; exact G.edgeRev_ne_self z.1 hv

/-- Merged edge-reversal permutation obtained when smoothing a non-loop $2$-valent inner vertex
`{d₁, d₂}`. -/
def PreDiagram.smoothEdgeRev {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) :
    Perm (Fin (2 * n) ⊕ {x : G.D // x ≠ d₁ ∧ x ≠ d₂}) :=
  (keepAugEquiv d₁ d₂).permCongr
    (involutive_smoothEdgeRevSubFun G d₁ d₂ hne hnloop).1.toPerm

theorem PreDiagram.embedSurviving_smoothEdgeRev {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂)
    (y : Fin (2 * n) ⊕ {x : G.D // x ≠ d₁ ∧ x ≠ d₂}) :
    embedSurviving (G.smoothEdgeRev d₁ d₂ hne hnloop y) =
      if embedSurviving y = G.edgeRev (Sum.inr d₁) then G.edgeRev (Sum.inr d₂)
      else if embedSurviving y = G.edgeRev (Sum.inr d₂) then G.edgeRev (Sum.inr d₁)
      else G.edgeRev (embedSurviving y) := by
  have hsymm : ((keepAugEquiv d₁ d₂).symm y).1 = embedSurviving y := by
    rcases y with k | x <;> rfl
  dsimp only [PreDiagram.smoothEdgeRev, Equiv.permCongr_apply]
  change embedSurviving (keepAugEquiv d₁ d₂
    (smoothEdgeRevSubFun G d₁ d₂ hne hnloop ((keepAugEquiv d₁ d₂).symm y))) = _
  rw [embedSurviving_keepAugEquiv]; dsimp only [smoothEdgeRevSubFun]
  by_cases h1 : embedSurviving y = G.edgeRev (Sum.inr d₁)
  · simp [hsymm, h1]
  · by_cases h2 : embedSurviving y = G.edgeRev (Sum.inr d₂)
    · simp [hsymm, h2, (edgeRev_mem_keepAugPair_of_ne G hne hnloop).2.2.symm]
    · simp [hsymm, h1, h2]

theorem isPerfectMatching_smoothEdgeRev {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) :
    TauCeti.IsPerfectMatching (G.smoothEdgeRev d₁ d₂ hne hnloop) := by
  obtain ⟨hinv, hfp⟩ := involutive_smoothEdgeRevSubFun G d₁ d₂ hne hnloop
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun y ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only [PreDiagram.smoothEdgeRev]
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change keepAugEquiv d₁ d₂ (smoothEdgeRevSubFun G d₁ d₂ hne hnloop
      (smoothEdgeRevSubFun G d₁ d₂ hne hnloop ((keepAugEquiv d₁ d₂).symm y))) = y
    rw [hinv, Equiv.apply_symm_apply]
  · dsimp only [PreDiagram.smoothEdgeRev] at hy
    rw [Equiv.permCongr_apply] at hy
    exact hfp ((keepAugEquiv d₁ d₂).symm y)
      ((keepAugEquiv d₁ d₂).injective (hy.trans ((keepAugEquiv d₁ d₂).apply_symm_apply y).symm))

theorem augIso_smooth_contractEdge {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) :
    Nonempty ((augRibbonGraphAux n {x : G.D // x ≠ d₁ ∧ x ≠ d₂}
      (G.rot.subtypePerm (twoValent_rot_keep hr₁ hr₂))
      (G.smoothEdgeRev d₁ d₂ hne hnloop)
      (isPerfectMatching_smoothEdgeRev G d₁ d₂ hne hnloop)).Iso
      (contractEdge G.augRibbonGraph (Sum.inr d₁))) := by
  classical
  let M := G.augRibbonGraph
  let u₁ : Fin (2 * n) ⊕ G.D := G.edgeRev (Sum.inr d₁)
  let u₂ : Fin (2 * n) ⊕ G.D := G.edgeRev (Sum.inr d₂)
  let rotM : Perm (Fin (2 * n) ⊕ G.D) := (finRotate (2 * n))⁻¹.sumCongr G.rot
  have hmem := edgeRev_mem_keepAugPair_of_ne G hne hnloop
  let keepC : Fin (2 * n) ⊕ G.D → Prop := fun w ↦ w ≠ Sum.inr d₁ ∧ w ≠ u₁
  have hd₂_con : keepC (Sum.inr d₂) :=
    ⟨fun h ↦ hne (Sum.inr.inj h).symm, fun h ↦ hnloop h.symm⟩
  have hrot_d₁ : rotM (Sum.inr d₁) = Sum.inr d₂ := congrArg Sum.inr hr₁
  have hrot_d₂ : rotM (Sum.inr d₂) = Sum.inr d₁ := congrArg Sum.inr hr₂
  have hrot_not_d₁₂ : ∀ w : Fin (2 * n) ⊕ G.D,
      keepAugPair d₁ d₂ w → keepAugPair d₁ d₂ (rotM w) := by
    rintro (k | x) hw
    · trivial
    · exact (twoValent_rot_keep hr₁ hr₂ x).mpr hw
  have hrot_ne_d₁₂ : ∀ w : Fin (2 * n) ⊕ G.D, keepAugPair d₁ d₂ w →
      rotM w ≠ Sum.inr d₁ ∧ rotM w ≠ Sum.inr d₂ := by
    intro w hw; have hmw := hrot_not_d₁₂ w hw
    rcases h : rotM w with k | x
    · exact ⟨by simp, by simp⟩
    · rw [h] at hmw
      exact ⟨fun e ↦ hmw.1 (Sum.inr.inj e), fun e ↦ hmw.2 (Sum.inr.inj e)⟩
  have hz_ne1 : ∀ z : {w : Fin (2 * n) ⊕ G.D // keepAugPair d₁ d₂ w}, z.1 ≠ Sum.inr d₁ := by
    rintro ⟨k | x, hx⟩
    · simp
    · exact fun e ↦ hx.1 (Sum.inr.inj e)
  have hz_ne2 : ∀ z : {w : Fin (2 * n) ⊕ G.D // keepAugPair d₁ d₂ w}, z.1 ≠ Sum.inr d₂ := by
    rintro ⟨k | x, hx⟩
    · simp
    · exact fun e ↦ hx.2 (Sum.inr.inj e)
  let toCon : {w : Fin (2 * n) ⊕ G.D // keepAugPair d₁ d₂ w} → {w // keepC w} :=
    fun z ↦ if hz : z.1 = u₁ then ⟨Sum.inr d₂, hd₂_con⟩
      else ⟨z.1, ⟨hz_ne1 z, hz⟩⟩
  have toCon_pos : ∀ z : {w : Fin (2 * n) ⊕ G.D // keepAugPair d₁ d₂ w},
      z.1 = u₁ → toCon z = ⟨Sum.inr d₂, hd₂_con⟩ :=
    fun _ hz ↦ dite_eq_left_of_eq_true (eq_true hz)
  have toCon_neg : ∀ z : {w : Fin (2 * n) ⊕ G.D // keepAugPair d₁ d₂ w},
      (hz : z.1 ≠ u₁) → toCon z = ⟨z.1, ⟨hz_ne1 z, hz⟩⟩ :=
    fun _ hz ↦ dite_eq_right_of_eq_false (eq_false hz)
  let fromCon : {w // keepC w} → {w : Fin (2 * n) ⊕ G.D // keepAugPair d₁ d₂ w} :=
    fun w ↦ if hw : w.1 = Sum.inr d₂ then ⟨u₁, hmem.1⟩
      else ⟨w.1, by
        rcases w with ⟨k | x, hx⟩
        · trivial
        · exact ⟨fun e ↦ hx.1 (congrArg Sum.inr e), fun e ↦ hw (congrArg Sum.inr e)⟩⟩
  let φSub : {w : Fin (2 * n) ⊕ G.D // keepAugPair d₁ d₂ w} ≃ {w // keepC w} :=
    { toFun := toCon, invFun := fromCon
      left_inv := fun z ↦ Subtype.ext <| by
        by_cases hz : z.1 = u₁
        · rw [toCon_pos z hz]; dsimp only [fromCon]
          rw [dite_eq_left_of_eq_true (eq_true rfl)]; exact hz.symm
        · rw [toCon_neg z hz]; dsimp only [fromCon]
          rw [dite_eq_right_of_eq_false (eq_false (hz_ne2 z))]
      right_inv := fun w ↦ Subtype.ext <| by
        by_cases hw : w.1 = Sum.inr d₂
        · change (toCon (if hw' : w.1 = Sum.inr d₂ then ⟨u₁, hmem.1⟩ else _)).1 = w.1
          rw [dite_eq_left_of_eq_true (eq_true hw), toCon_pos _ rfl]; exact hw.symm
        · change (toCon (if hw' : w.1 = Sum.inr d₂ then ⟨u₁, hmem.1⟩ else _)).1 = w.1
          rw [dite_eq_right_of_eq_false (eq_false hw), toCon_neg _ w.2.2] }
  refine ⟨{
    dart := (keepAugEquiv (n := n) d₁ d₂).symm.trans φSub
    map_rot := fun y ↦ Subtype.ext <| by
      let z := (keepAugEquiv (n := n) d₁ d₂).symm y
      have hz_eq : keepAugEquiv (n := n) d₁ d₂ z = y := Equiv.apply_symm_apply _ y
      have hrot_z : (keepAugEquiv (n := n) d₁ d₂).symm
          (((finRotate (2 * n))⁻¹.sumCongr (G.rot.subtypePerm (twoValent_rot_keep hr₁ hr₂))) y) =
          ⟨rotM z.1, hrot_not_d₁₂ z.1 z.2⟩ := by
        rw [← hz_eq]; rcases z with ⟨k | x, hx⟩ <;> rfl
      let σ : Perm (Fin (2 * n) ⊕ G.D) := Equiv.swap (Sum.inr d₁) u₁ * rotM
      change (φSub ((keepAugEquiv (n := n) d₁ d₂).symm
        (((finRotate (2 * n))⁻¹.sumCongr (G.rot.subtypePerm (twoValent_rot_keep hr₁ hr₂))) y))).1 =
        (σ.firstReturn keepC (toCon z)).1
      rw [hrot_z]
      change (toCon ⟨rotM z.1, _⟩).1 = (σ.firstReturn keepC (toCon z)).1
      by_cases hz1 : z.1 = u₁
      · rw [toCon_pos z hz1]
        have hs1 : σ (Sum.inr d₂) = u₁ := by
          dsimp only [σ]; rw [Perm.mul_apply, hrot_d₂, Equiv.swap_apply_left]
        by_cases hru1 : rotM u₁ = u₁
        · have hs2 : (σ ^ 2) (Sum.inr d₂) = Sum.inr d₁ := by
            rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σ]
            rw [Perm.mul_apply, hru1, Equiv.swap_apply_right]
          have hs3 : (σ ^ 3) (Sum.inr d₂) = Sum.inr d₂ := by
            rw [pow_succ', Perm.mul_apply, hs2]; dsimp only [σ]; rw [Perm.mul_apply, hrot_d₁]
            exact Equiv.swap_apply_of_ne_of_ne hd₂_con.1 hd₂_con.2
          have hfr : (σ.firstReturn keepC ⟨Sum.inr d₂, hd₂_con⟩).1 = Sum.inr d₂ := by
            rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff keepC _).mpr
              ⟨by omega, hs3 ▸ hd₂_con, fun m hm0 hm3 ↦ by
                rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
                · rw [pow_one, hs1]; exact fun h ↦ h.2 rfl
                · rw [hs2]; exact fun h ↦ h.1 rfl⟩, hs3]
          rw [hfr, toCon_pos ⟨rotM z.1, _⟩ (by change rotM z.1 = u₁; rwa [hz1])]
        · have hm_ne := hrot_ne_d₁₂ u₁ hmem.1
          have hs2 : (σ ^ 2) (Sum.inr d₂) = rotM u₁ := by
            rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σ]
            rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hm_ne.1 hru1]
          have hkc : keepC (rotM u₁) := ⟨hm_ne.1, hru1⟩
          have hfr : (σ.firstReturn keepC ⟨Sum.inr d₂, hd₂_con⟩).1 = rotM u₁ := by
            rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff keepC _).mpr
              ⟨by omega, hs2.symm ▸ hkc, fun m hm0 hm2 ↦ by
                obtain rfl : m = 1 := by omega
                rw [pow_one, hs1]; exact fun h ↦ h.2 rfl⟩, hs2]
          rw [hfr, toCon_neg ⟨rotM z.1, _⟩ (by change rotM z.1 ≠ u₁; rwa [hz1])]
          exact congrArg rotM hz1
      · rw [toCon_neg z hz1]
        have hm_ne := hrot_ne_d₁₂ z.1 z.2
        by_cases hrz : rotM z.1 = u₁
        · have hs1 : σ z.1 = Sum.inr d₁ := by
            dsimp only [σ]; rw [Perm.mul_apply, hrz, Equiv.swap_apply_right]
          have hs2 : (σ ^ 2) z.1 = Sum.inr d₂ := by
            rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σ]
            rw [Perm.mul_apply, hrot_d₁, Equiv.swap_apply_of_ne_of_ne hd₂_con.1 hd₂_con.2]
          have hfr : (σ.firstReturn keepC ⟨z.1, ⟨hz_ne1 z, hz1⟩⟩).1 = Sum.inr d₂ := by
            rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff keepC _).mpr
              ⟨by omega, hs2.symm ▸ hd₂_con, fun m hm0 hm2 ↦ by
                obtain rfl : m = 1 := by omega
                rw [pow_one, hs1]; exact fun h ↦ h.1 rfl⟩, hs2]
          rw [hfr, toCon_pos ⟨rotM z.1, _⟩ hrz]
        · have hs1 : σ z.1 = rotM z.1 := by
            dsimp only [σ]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hm_ne.1 hrz]
          have hfr := σ.firstReturn_apply_of_apply keepC (x := ⟨z.1, ⟨hz_ne1 z, hz1⟩⟩)
            (by rw [hs1]; exact ⟨hm_ne.1, hrz⟩)
          have hv := (congrArg Subtype.val hfr).trans hs1
          rw [hv, toCon_neg ⟨rotM z.1, _⟩ hrz]
    map_edgeRev := fun y ↦ Subtype.ext <| by
      let y' : Fin (2 * n) ⊕ {x : G.D // x ≠ d₁ ∧ x ≠ d₂} := y
      let z := (keepAugEquiv (n := n) d₁ d₂).symm y'
      have hsm : (keepAugEquiv (n := n) d₁ d₂).symm (G.smoothEdgeRev d₁ d₂ hne hnloop y') =
          smoothEdgeRevSubFun G d₁ d₂ hne hnloop z := by
        rw [PreDiagram.smoothEdgeRev, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
      change (toCon ((keepAugEquiv (n := n) d₁ d₂).symm (G.smoothEdgeRev d₁ d₂ hne hnloop y'))).1 =
        G.edgeRev (toCon z).1
      rw [hsm]; dsimp only [smoothEdgeRevSubFun]
      by_cases hz1 : z.1 = u₁
      · rw [dite_eq_left_of_eq_true (eq_true hz1), toCon_pos z hz1,
          toCon_neg ⟨u₂, hmem.2.1⟩ hmem.2.2.symm]
      · rw [dite_eq_right_of_eq_false (eq_false hz1)]
        by_cases hz2 : z.1 = u₂
        · rw [dite_eq_left_of_eq_true (eq_true hz2), toCon_neg z hz1, hz2,
            toCon_pos ⟨u₁, hmem.1⟩ rfl]
          exact (G.edgeRev_edgeRev (Sum.inr d₂)).symm
        · have hne_ez : G.edgeRev z.1 ≠ u₁ := fun h ↦ hz_ne1 z (G.edgeRev.injective h)
          rw [dite_eq_right_of_eq_false (eq_false hz2), toCon_neg z hz1,
            toCon_neg ⟨G.edgeRev z.1, _⟩ hne_ez] }⟩

/-- Smoothing a $2$-valent inner vertex `{d₁, d₂}` whose two darts do not form a self-loop
(`G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂`), merging its two incident edges into one edge. -/
@[expose] def PreDiagram.smoothTwoValentEdge {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) : PreDiagram n where
  D := {x : G.D // x ≠ d₁ ∧ x ≠ d₂}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := G.rot.subtypePerm (twoValent_rot_keep hr₁ hr₂)
  edgeRev := G.smoothEdgeRev d₁ d₂ hne hnloop
  isPerfectMatching_edgeRev := isPerfectMatching_smoothEdgeRev G d₁ d₂ hne hnloop
  isolatedVertices := G.isolatedVertices
  fintypeIsolated := G.fintypeIsolated
  decidableEqIsolated := G.decidableEqIsolated
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := by
    obtain ⟨iso⟩ := augIso_smooth_contractEdge G d₁ d₂ hne hr₁ hr₂ hnloop
    exact (IsComponentPlanar.contractEdge G.isPlanar (Sum.inr d₁)).of_iso iso.symm

@[simp]
theorem PreDiagram.coe_smoothTwoValentEdge_rot {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂)
    (z : {x : G.D // x ≠ d₁ ∧ x ≠ d₂}) :
    ((G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop).rot z).1 = G.rot z.1 := by rfl

/-! ### 4. Edge Subdivision -/

/-- Half-edge reversal map obtained by subdividing the edge containing `u` with a $2$-valent
vertex. -/
@[expose] def subdivideRevFun {n : ℕ} (G : PreDiagram n) (u : Fin (2 * n) ⊕ G.D) :
    Fin (2 * n) ⊕ (G.D ⊕ Bool) → Fin (2 * n) ⊕ (G.D ⊕ Bool) :=
  let e := Equiv.sumAssoc (Fin (2 * n)) G.D Bool
  fun y ↦ e <| match e.symm y with
    | Sum.inl z =>
      if z = u then Sum.inr false
      else if z = G.edgeRev u then Sum.inr true
      else Sum.inl (G.edgeRev z)
    | Sum.inr false => Sum.inl u
    | Sum.inr true => Sum.inl (G.edgeRev u)

theorem involutive_subdivideRevFun {n : ℕ} (G : PreDiagram n) (u : Fin (2 * n) ⊕ G.D) :
    Function.Involutive (subdivideRevFun G u) ∧ ∀ y, subdivideRevFun G u y ≠ y := by
  let e := Equiv.sumAssoc (Fin (2 * n)) G.D Bool
  have hne_u : G.edgeRev u ≠ u := G.edgeRev_ne_self u
  refine ⟨fun y ↦ ?_, fun y hy ↦ ?_⟩
  · apply e.symm.injective
    dsimp only [subdivideRevFun]; rw [Equiv.symm_apply_apply]
    rcases hx : e.symm y with z | b
    · by_cases h1 : z = u
      · simp [h1]
      · by_cases h2 : z = G.edgeRev u
        · simp [h2, hne_u]
        · simp only [h1, h2, ↓reduceIte, Equiv.symm_apply_apply]
          have hn1 : G.edgeRev z ≠ u := fun h ↦ h2 (by rw [← h, G.edgeRev_edgeRev])
          have hn2 : G.edgeRev z ≠ G.edgeRev u := fun h ↦ h1 (G.edgeRev.injective h)
          simp only [hn1, hn2, ↓reduceIte]
          exact congrArg Sum.inl (G.edgeRev_edgeRev z)
    · cases b <;> simp [hne_u]
  · have hs := congrArg e.symm hy
    dsimp only [subdivideRevFun] at hs; rw [Equiv.symm_apply_apply] at hs
    rcases hx : e.symm y with z | (_ | _) <;> rw [hx] at hs
    · change (if z = u then Sum.inr false else if z = G.edgeRev u then Sum.inr true
        else Sum.inl (G.edgeRev z)) = Sum.inl z at hs
      by_cases h1 : z = u
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hs; cases hs
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hs
        by_cases h2 : z = G.edgeRev u
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hs; cases hs
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hs
          exact G.edgeRev_ne_self z (Sum.inl.inj hs)
    · dsimp only at hs; cases hs
    · dsimp only at hs; cases hs

/-- Edge-reversal permutation on `Fin (2 * n) ⊕ (G.D ⊕ Bool)` obtained by subdividing the edge at
`u : Fin (2 * n) ⊕ G.D`. -/
@[expose] def PreDiagram.subdivideEdgeRev {n : ℕ} (G : PreDiagram n) (u : Fin (2 * n) ⊕ G.D) :
    Perm (Fin (2 * n) ⊕ (G.D ⊕ Bool)) :=
  (involutive_subdivideRevFun G u).1.toPerm

theorem PreDiagram.subdivideEdgeRev_inl_or_inr_inl {n : ℕ} (G : PreDiagram n)
    (u w : Fin (2 * n) ⊕ G.D) :
    G.subdivideEdgeRev u (Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl w)) =
      if w = u then Sum.inr (Sum.inr false)
      else if w = G.edgeRev u then Sum.inr (Sum.inr true)
      else Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl (G.edgeRev w)) := by
  change subdivideRevFun G u (Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl w)) = _
  dsimp only [subdivideRevFun]; rw [Equiv.symm_apply_apply]; dsimp only
  split_ifs <;> rfl

@[simp]
theorem PreDiagram.subdivideEdgeRev_inr_false {n : ℕ} (G : PreDiagram n)
    (u : Fin (2 * n) ⊕ G.D) :
    G.subdivideEdgeRev u (Sum.inr (Sum.inr false)) =
      Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl u) := by rfl

@[simp]
theorem PreDiagram.subdivideEdgeRev_inr_true {n : ℕ} (G : PreDiagram n)
    (u : Fin (2 * n) ⊕ G.D) :
    G.subdivideEdgeRev u (Sum.inr (Sum.inr true)) =
      Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl (G.edgeRev u)) := by rfl

/-- Subdividing the edge incident to `u : Fin (2 * n) ⊕ G.D` by inserting a $2$-valent interior
vertex `Bool` (`false` paired with `u`, `true` paired with `G.edgeRev u`). -/
@[expose] def PreDiagram.subdivideEdge {n : ℕ} (G : PreDiagram n) (u : Fin (2 * n) ⊕ G.D) :
    PreDiagram n where
  D := G.D ⊕ Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := G.rot.sumCongr (Equiv.swap true false)
  edgeRev := G.subdivideEdgeRev u
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr (involutive_subdivideRevFun G u)
  isolatedVertices := G.isolatedVertices
  fintypeIsolated := G.fintypeIsolated
  decidableEqIsolated := G.decidableEqIsolated
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := by
    classical
    let N := augRibbonGraphAux n (G.D ⊕ Bool) (G.rot.sumCongr (Equiv.swap true false))
      (G.subdivideEdgeRev u)
      (TauCeti.isPerfectMatching_iff.mpr (involutive_subdivideRevFun G u))
    let d₁ : G.D ⊕ Bool := Sum.inr false
    let d₂ : G.D ⊕ Bool := Sum.inr true
    let r₀ : N.D := Sum.inr d₁
    let r₁ : N.D := Sum.inr d₂
    let rotN : Perm (Fin (2 * n) ⊕ (G.D ⊕ Bool)) :=
      (finRotate (2 * n))⁻¹.sumCongr (G.rot.sumCongr (Equiv.swap true false))
    have hrev_d₁ : G.subdivideEdgeRev u (Sum.inr d₁) =
        Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl u) := rfl
    have hnloop : G.subdivideEdgeRev u (Sum.inr d₁) ≠ Sum.inr d₂ := by
      rw [hrev_d₁]; rcases u with k | x <;> simp
    have hnl : ¬ N.rot.SameCycle r₀ (N.edgeRev r₀) := by
      intro ⟨m, hm⟩
      have hpow : ∀ k : ℤ, (rotN ^ k) (Sum.inr d₁) = Sum.inr d₁ ∨
          (rotN ^ k) (Sum.inr d₁) = Sum.inr d₂ := fun k ↦ by
        induction k using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
          exact ih.elim (fun h ↦ Or.inr (by rw [h]; rfl)) (fun h ↦ Or.inl (by rw [h]; rfl))
        | pred k ih =>
          rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
          exact ih.elim
            (fun h ↦ Or.inr (rotN.injective
              (by rw [show rotN⁻¹ = rotN.symm from rfl, rotN.apply_symm_apply, h]; rfl)))
            (fun h ↦ Or.inl (rotN.injective
              (by rw [show rotN⁻¹ = rotN.symm from rfl, rotN.apply_symm_apply, h]; rfl)))
      have hm' : (rotN ^ m) (Sum.inr d₁) = Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl u) := hm
      rcases hpow m with h | h <;> rw [h] at hm' <;> (rcases u with k | x <;> simp [d₁, d₂] at hm')
    have hdeg : N.rot r₀ ≠ r₀ ∨ N.rot (N.edgeRev r₀) ≠ N.edgeRev r₀ :=
      Or.inl (fun h ↦ Bool.noConfusion (Sum.inr.inj (Sum.inr.inj h)))
    have hχ := eulerChar_contractEdge_of_not_sameCycle N hnl hdeg
    let eA := Equiv.sumAssoc (Fin (2 * n)) G.D Bool
    let keepC : Fin (2 * n) ⊕ (G.D ⊕ Bool) → Prop :=
      fun w ↦ w ≠ Sum.inr d₁ ∧ w ≠ G.subdivideEdgeRev u (Sum.inr d₁)
    have hd₂_con : keepC (Sum.inr d₂) :=
      ⟨fun h ↦ Bool.noConfusion (Sum.inr.inj (Sum.inr.inj h)), hnloop.symm⟩
    have hne_inl : ∀ w : Fin (2 * n) ⊕ G.D, eA (Sum.inl w) ≠ Sum.inr d₁ := by
      rintro (k | x) <;> simp [eA, d₁]
    let toCon : (Fin (2 * n) ⊕ G.D) → {w // keepC w} :=
      fun z ↦ if hz : z = u then ⟨Sum.inr d₂, hd₂_con⟩
        else ⟨eA (Sum.inl z), ⟨hne_inl z, fun h ↦ hz (Sum.inl.inj (eA.injective h))⟩⟩
    have toCon_pos : ∀ z : Fin (2 * n) ⊕ G.D, z = u → toCon z = ⟨Sum.inr d₂, hd₂_con⟩ :=
      fun _ hz ↦ dite_eq_left_of_eq_true (eq_true hz)
    have toCon_neg : ∀ z : Fin (2 * n) ⊕ G.D, (hz : z ≠ u) →
        toCon z = ⟨eA (Sum.inl z), ⟨hne_inl z, fun h ↦ hz (Sum.inl.inj (eA.injective h))⟩⟩ :=
      fun _ hz ↦ dite_eq_right_of_eq_false (eq_false hz)
    let fromCon : {w // keepC w} → Fin (2 * n) ⊕ G.D := fun
      | ⟨Sum.inl k, _⟩ => Sum.inl k
      | ⟨Sum.inr (Sum.inl x), _⟩ => Sum.inr x
      | ⟨Sum.inr (Sum.inr false), hw⟩ => (hw.1 rfl).elim
      | ⟨Sum.inr (Sum.inr true), _⟩ => u
    let φIso : G.augRibbonGraph.Iso (contractEdge N r₀) :=
      { dart :=
          { toFun := toCon, invFun := fromCon
            left_inv := fun z ↦ by
              let z' : Fin (2 * n) ⊕ G.D := z
              change fromCon (toCon z') = z'
              by_cases hz : z' = u
              · rw [toCon_pos z' hz]; exact hz.symm
              · rw [toCon_neg z' hz]; rcases z' with k | x <;> rfl
            right_inv := fun
              | ⟨Sum.inl k, hw⟩ => Subtype.ext <| by
                have hk : (Sum.inl k : Fin (2 * n) ⊕ G.D) ≠ u :=
                  fun h ↦ hw.2 (congrArg (eA ∘ Sum.inl) h)
                change (toCon (Sum.inl k)).1 = Sum.inl k; rw [toCon_neg _ hk]; rfl
              | ⟨Sum.inr (Sum.inl x), hw⟩ => Subtype.ext <| by
                have hx : (Sum.inr x : Fin (2 * n) ⊕ G.D) ≠ u :=
                  fun h ↦ hw.2 (congrArg (eA ∘ Sum.inl) h)
                change (toCon (Sum.inr x)).1 = Sum.inr (Sum.inl x); rw [toCon_neg _ hx]; rfl
              | ⟨Sum.inr (Sum.inr false), hw⟩ => (hw.1 rfl).elim
              | ⟨Sum.inr (Sum.inr true), _⟩ => Subtype.ext <| by
                change (toCon u).1 = Sum.inr d₂; rw [toCon_pos u rfl] }
        map_rot := fun z ↦ Subtype.ext <| by
          let z' : Fin (2 * n) ⊕ G.D := z
          let rotG : Perm (Fin (2 * n) ⊕ G.D) := (finRotate (2 * n))⁻¹.sumCongr G.rot
          let σ : Perm (Fin (2 * n) ⊕ (G.D ⊕ Bool)) :=
            Equiv.swap (Sum.inr d₁) (G.subdivideEdgeRev u (Sum.inr d₁)) * rotN
          have hrot_inl : ∀ w : Fin (2 * n) ⊕ G.D,
              rotN (eA (Sum.inl w)) = eA (Sum.inl (rotG w)) := by
            rintro (k | x) <;> rfl
          change (toCon (rotG z')).1 = (σ.firstReturn keepC (toCon z')).1
          by_cases hz : z' = u
          · rw [toCon_pos z' hz]
            have hs1 : σ (Sum.inr d₂) = eA (Sum.inl u) := by
              dsimp only [σ]; rw [Perm.mul_apply]; change Equiv.swap _ _ (Sum.inr d₁) = _
              rw [Equiv.swap_apply_left]; rfl
            by_cases hru : rotG u = u
            · have hs2 : (σ ^ 2) (Sum.inr d₂) = Sum.inr d₁ := by
                rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σ]
                rw [Perm.mul_apply, hrot_inl, hru]; exact Equiv.swap_apply_right _ _
              have hs3 : (σ ^ 3) (Sum.inr d₂) = Sum.inr d₂ := by
                rw [pow_succ', Perm.mul_apply, hs2]; dsimp only [σ]; rw [Perm.mul_apply]
                change Equiv.swap _ _ (Sum.inr d₂) = _
                exact Equiv.swap_apply_of_ne_of_ne hd₂_con.1 hd₂_con.2
              have hfr : (σ.firstReturn keepC ⟨Sum.inr d₂, hd₂_con⟩).1 = Sum.inr d₂ := by
                rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff keepC _).mpr
                  ⟨by omega, hs3 ▸ hd₂_con, fun m hm0 hm3 ↦ by
                    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
                    · rw [pow_one, hs1]; exact fun h ↦ h.2 rfl
                    · rw [hs2]; exact fun h ↦ h.1 rfl⟩, hs3]
              rw [hfr, hz, toCon_pos (rotG u) hru]
            · have hs2 : (σ ^ 2) (Sum.inr d₂) = eA (Sum.inl (rotG u)) := by
                rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σ]; rw [Perm.mul_apply, hrot_inl]
                exact Equiv.swap_apply_of_ne_of_ne (hne_inl _)
                  fun h ↦ hru (Sum.inl.inj (eA.injective h))
              have hkc : keepC (eA (Sum.inl (rotG u))) :=
                ⟨hne_inl _, fun h ↦ hru (Sum.inl.inj (eA.injective h))⟩
              have hfr : (σ.firstReturn keepC ⟨Sum.inr d₂, hd₂_con⟩).1 = eA (Sum.inl (rotG u)) := by
                rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff keepC _).mpr
                  ⟨by omega, hs2.symm ▸ hkc, fun m hm0 hm2 ↦ by
                    obtain rfl : m = 1 := by omega
                    rw [pow_one, hs1]; exact fun h ↦ h.2 rfl⟩, hs2]
              rw [hfr, hz, toCon_neg (rotG u) hru]
          · rw [toCon_neg z' hz]
            by_cases hrz : rotG z' = u
            · have hs1 : σ (eA (Sum.inl z')) = Sum.inr d₁ := by
                dsimp only [σ]; rw [Perm.mul_apply, hrot_inl, hrz]; exact Equiv.swap_apply_right _ _
              have hs2 : (σ ^ 2) (eA (Sum.inl z')) = Sum.inr d₂ := by
                rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σ]; rw [Perm.mul_apply]
                exact Equiv.swap_apply_of_ne_of_ne hd₂_con.1 hd₂_con.2
              have hfr : (σ.firstReturn keepC
                  ⟨eA (Sum.inl z'), ⟨hne_inl z', fun h ↦ hz (Sum.inl.inj (eA.injective h))⟩⟩).1 =
                  Sum.inr d₂ := by
                rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff keepC _).mpr
                  ⟨by omega, hs2.symm ▸ hd₂_con, fun m hm0 hm2 ↦ by
                    obtain rfl : m = 1 := by omega
                    rw [pow_one, hs1]; exact fun h ↦ h.1 rfl⟩, hs2]
              rw [hfr, toCon_pos (rotG z') hrz]
            · have hs1 : σ (eA (Sum.inl z')) = eA (Sum.inl (rotG z')) := by
                dsimp only [σ]; rw [Perm.mul_apply, hrot_inl]
                exact Equiv.swap_apply_of_ne_of_ne (hne_inl _)
                  fun h ↦ hrz (Sum.inl.inj (eA.injective h))
              have hfr := σ.firstReturn_apply_of_apply keepC
                (x := ⟨eA (Sum.inl z'), ⟨hne_inl z', fun h ↦ hz (Sum.inl.inj (eA.injective h))⟩⟩)
                (by rw [hs1]; exact ⟨hne_inl _, fun h ↦ hrz (Sum.inl.inj (eA.injective h))⟩)
              have hv := (congrArg Subtype.val hfr).trans hs1
              rw [hv, toCon_neg (rotG z') hrz]
        map_edgeRev := fun z ↦ Subtype.ext <| by
          let z' : Fin (2 * n) ⊕ G.D := z
          have hne_u : G.edgeRev u ≠ u := G.edgeRev_ne_self u
          change (toCon (G.edgeRev z')).1 = G.subdivideEdgeRev u (toCon z').1
          by_cases hz : z' = u
          · rw [hz, toCon_pos u rfl, toCon_neg (G.edgeRev u) hne_u]; rfl
          · by_cases hz2 : z' = G.edgeRev u
            · have hez : G.edgeRev z' = u := by rw [hz2, G.edgeRev_edgeRev]
              rw [toCon_neg z' hz, toCon_pos (G.edgeRev z') hez]; dsimp only [eA]
              rw [G.subdivideEdgeRev_inl_or_inr_inl, ite_eq_right_of_eq_false _ _ (eq_false hz),
                ite_eq_left_of_eq_true _ _ (eq_true hz2)]
            · have hez : G.edgeRev z' ≠ u := fun h ↦ hz2 (by rw [← G.edgeRev_edgeRev z', h])
              rw [toCon_neg z' hz, toCon_neg (G.edgeRev z') hez]; dsimp only [eA]
              rw [G.subdivideEdgeRev_inl_or_inr_inl, ite_eq_right_of_eq_false _ _ (eq_false hz),
                ite_eq_right_of_eq_false _ _ (eq_false hz2)] }
    let C := contractEdge N r₀
    have hr₁_con : r₁ ≠ r₀ ∧ r₁ ≠ N.edgeRev r₀ := hd₂_con
    have hcomp_eq : C.componentCount = N.componentCount := by
      have hd₁_d₂ : N.componentOf r₀ = N.componentOf r₁ := (N.componentOf_rot r₀).symm
      have hu_d₁ : N.componentOf (N.edgeRev r₀) = N.componentOf r₀ := N.componentOf_edgeRev r₀
      let σN : Perm N.D := Equiv.swap r₀ (N.edgeRev r₀) * N.rot
      have hwalk : ∀ (w : N.D) (m : ℕ),
          N.componentOf ((σN ^ m) w) = N.componentOf w := fun w m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ' σN m, Perm.mul_apply]
          dsimp only [σN]; rw [Perm.mul_apply]
          let y : N.D := N.rot ((σN ^ m) w)
          have hy : N.componentOf y = N.componentOf w := (N.componentOf_rot _).trans ih
          change N.componentOf (Equiv.swap r₀ (N.edgeRev r₀) y) = N.componentOf w
          rcases eq_or_ne y r₀ with h | h1
          · rw [h, Equiv.swap_apply_left, hu_d₁, ← h, hy]
          · rcases eq_or_ne y (N.edgeRev r₀) with h | h2
            · rw [h, Equiv.swap_apply_right, ← hu_d₁, ← h, hy]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hy]
      have hiff : ∀ a b : C.D, C.componentOf a = C.componentOf b ↔
          N.componentOf a.1 = N.componentOf b.1 := by
        intro a b; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨g, rfl⟩ := C.componentOf_eq_componentOf_iff.mp h
          have hg_mem : g.1 ∈ Subgroup.closure ({C.rot, C.edgeRev} : Set (Perm C.D)) := by
            rw [← C.monodromyGroup_def]; exact g.2
          refine Subgroup.closure_induction (p := fun (τ : Perm C.D) _ ↦ ∀ z : C.D,
              N.componentOf (τ z).1 = N.componentOf z.1)
            (fun ρ hρ z ↦ by
              rcases hρ with rfl | rfl
              · let pN : N.D → Prop := fun w ↦ w ≠ r₀ ∧ w ≠ N.edgeRev r₀
                change N.componentOf (σN.firstReturn pN z).1 = _
                rw [Perm.coe_firstReturn_apply σN pN z]; exact hwalk z.1 _
              · exact N.componentOf_edgeRev z.1)
            (fun _ ↦ rfl) (fun _ _ _ _ i₁ i₂ z ↦ (i₁ _).trans (i₂ z))
            (fun ρ _ ih z ↦ by simpa using (ih (ρ⁻¹ z)).symm) hg_mem b
        · obtain ⟨g, hg⟩ := N.componentOf_eq_componentOf_iff.mp h
          let proj : N.D → C.D := fun w ↦
            if h1 : w = r₀ then ⟨r₁, hr₁_con⟩
            else if h2 : w = N.edgeRev r₀ then ⟨r₁, hr₁_con⟩
            else ⟨w, ⟨h1, h2⟩⟩
          have proj_r₀ : proj r₀ = ⟨r₁, hr₁_con⟩ := dite_eq_left_of_eq_true (eq_true rfl)
          have proj_rev : proj (N.edgeRev r₀) = ⟨r₁, hr₁_con⟩ :=
            (dite_eq_right_of_eq_false (eq_false (N.edgeRev_ne r₀))).trans
              (dite_eq_left_of_eq_true (eq_true rfl))
          have proj_other : ∀ (w : N.D) (h1 : w ≠ r₀) (h2 : w ≠ N.edgeRev r₀),
              proj w = ⟨w, ⟨h1, h2⟩⟩ := fun _ h1 h2 ↦
            (dite_eq_right_of_eq_false (eq_false h1)).trans
              (dite_eq_right_of_eq_false (eq_false h2))
          have hproj_val : ∀ z : C.D, proj z.1 = z := fun z ↦ proj_other z.1 z.2.1 z.2.2
          have hproj_rot : ∀ w : N.D, C.componentOf (proj (N.rot w)) = C.componentOf (proj w) := by
            intro w
            by_cases hw1 : w = r₀
            · rw [hw1, show N.rot r₀ = r₁ from rfl, proj_other r₁ hr₁_con.1 hr₁_con.2, proj_r₀]
            · by_cases hw2 : w = N.edgeRev r₀
              · rw [hw2, proj_rev]
                have hne1 : N.rot (N.edgeRev r₀) ≠ r₀ := fun h ↦
                  hnl ⟨-1, by rw [zpow_neg_one]; exact Perm.inv_eq_iff_eq.mpr h.symm⟩
                by_cases hrw : N.rot (N.edgeRev r₀) = N.edgeRev r₀
                · rw [hrw, proj_rev]
                · rw [proj_other _ hne1 hrw]
                  have hrotC : C.rot ⟨r₁, hr₁_con⟩ =
                      ⟨N.rot (N.edgeRev r₀), ⟨hne1, hrw⟩⟩ := Subtype.ext <| by
                    have hs1 : σN r₁ = N.edgeRev r₀ := by
                      dsimp only [σN]; rw [Perm.mul_apply]; exact Equiv.swap_apply_left _ _
                    have hs2 : (σN ^ 2) r₁ = N.rot (N.edgeRev r₀) := by
                      rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σN]; rw [Perm.mul_apply]
                      exact Equiv.swap_apply_of_ne_of_ne hne1 hrw
                    have hkc : N.rot (N.edgeRev r₀) ≠ r₀ ∧
                        N.rot (N.edgeRev r₀) ≠ N.edgeRev r₀ := ⟨hne1, hrw⟩
                    change (σN.firstReturn (fun x ↦ x ≠ r₀ ∧ x ≠ N.edgeRev r₀)
                      ⟨r₁, hr₁_con⟩).1 = _
                    rw [Perm.coe_firstReturn_apply,
                      (σN.firstReturnTime_eq_iff _ _).mpr ⟨by omega, hs2.symm ▸ hkc,
                        fun m hm0 hm2 ↦ by
                          obtain rfl : m = 1 := by omega
                          rw [pow_one, hs1]; exact fun hc ↦ hc.2 rfl⟩, hs2]
                  rw [← hrotC]; exact C.componentOf_rot _
              · rw [proj_other w hw1 hw2]
                by_cases hr1 : N.rot w = r₀
                · have hw_d₂ : w = r₁ := N.rot.injective hr1
                  rw [hr1, proj_r₀]; exact congrArg C.componentOf (Subtype.ext hw_d₂.symm)
                · by_cases hr2 : N.rot w = N.edgeRev r₀
                  · rw [hr2, proj_rev]
                    have hrotC : C.rot ⟨w, ⟨hw1, hw2⟩⟩ = ⟨r₁, hr₁_con⟩ := Subtype.ext <| by
                      have hs1 : σN w = r₀ := by
                        dsimp only [σN]; rw [Perm.mul_apply, hr2]; exact Equiv.swap_apply_right _ _
                      have hs2 : (σN ^ 2) w = r₁ := by
                        rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σN]; rw [Perm.mul_apply]
                        exact Equiv.swap_apply_of_ne_of_ne hr₁_con.1 hr₁_con.2
                      change (σN.firstReturn (fun x ↦ x ≠ r₀ ∧ x ≠ N.edgeRev r₀)
                        ⟨w, ⟨hw1, hw2⟩⟩).1 = _
                      rw [Perm.coe_firstReturn_apply,
                        (σN.firstReturnTime_eq_iff _ _).mpr ⟨by omega, hs2.symm ▸ hr₁_con,
                          fun m hm0 hm2 ↦ by
                            obtain rfl : m = 1 := by omega
                            rw [pow_one, hs1]; exact fun hc ↦ hc.1 rfl⟩, hs2]
                    rw [← hrotC]; exact C.componentOf_rot _
                  · rw [proj_other _ hr1 hr2]
                    have hrotC : C.rot ⟨w, ⟨hw1, hw2⟩⟩ = ⟨N.rot w, ⟨hr1, hr2⟩⟩ := Subtype.ext <| by
                      have hs1 : σN w = N.rot w := by
                        dsimp only [σN]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr1 hr2]
                      have hkc : N.rot w ≠ r₀ ∧ N.rot w ≠ N.edgeRev r₀ := ⟨hr1, hr2⟩
                      have hfr := σN.firstReturn_apply_of_apply
                        (fun x ↦ x ≠ r₀ ∧ x ≠ N.edgeRev r₀) (x := ⟨w, ⟨hw1, hw2⟩⟩)
                        (hs1.symm ▸ hkc)
                      exact (congrArg Subtype.val hfr).trans hs1
                    rw [← hrotC]; exact C.componentOf_rot _
          have hproj_edge : ∀ w : N.D,
              C.componentOf (proj (N.edgeRev w)) = C.componentOf (proj w) := fun w ↦ by
            have hinvN := N.edgeRev_apply_apply
            by_cases hw1 : w = r₀
            · rw [hw1, proj_rev, proj_r₀]
            · by_cases hw2 : w = N.edgeRev r₀
              · rw [hw2, hinvN, proj_r₀, proj_rev]
              · have he1 : N.edgeRev w ≠ r₀ := fun h ↦ hw2 (by rw [← h, hinvN])
                have he2 : N.edgeRev w ≠ N.edgeRev r₀ := fun h ↦
                  hw1 (N.edgeRev.injective h)
                rw [proj_other w hw1 hw2, proj_other _ he1 he2]
                exact C.componentOf_edgeRev ⟨w, ⟨hw1, hw2⟩⟩
          have hstep : ∀ τ ∈ Subgroup.closure ({N.rot, N.edgeRev} : Set (Perm N.D)),
              ∀ w : N.D, C.componentOf (proj (τ w)) = C.componentOf (proj w) := fun τ hτ ↦
            Subgroup.closure_induction (p := fun (τ : Perm N.D) _ ↦
                ∀ w : N.D, C.componentOf (proj (τ w)) = C.componentOf (proj w))
              (fun ρ hρ w ↦ by
                rcases hρ with rfl | rfl
                · exact hproj_rot w
                · exact hproj_edge w)
              (fun _ ↦ rfl) (fun _ _ _ _ i₁ i₂ w ↦ (i₁ _).trans (i₂ w))
              (fun ρ _ ih w ↦ by simpa using (ih (ρ⁻¹ w)).symm) hτ
          have hg_mem : g.1 ∈ Subgroup.closure ({N.rot, N.edgeRev} : Set (Perm N.D)) := by
            rw [← N.monodromyGroup_def]; exact g.2
          have h1 := hstep g.1 hg_mem b.1
          rwa [hg, hproj_val a, hproj_val b] at h1
      rw [C.componentCount_def, N.componentCount_def]
      refine Fintype.card_congr (Equiv.ofBijective
        (Quotient.map Subtype.val fun x y h ↦
          Quotient.exact ((hiff x y).mp (Quotient.sound h)))
        ⟨Quotient.ind₂ fun x y h ↦ (hiff x y).mpr (Quotient.sound (Quotient.exact h)),
          Quotient.ind fun w ↦ ?_⟩)
      by_cases hw1 : w = r₀
      · exact ⟨C.componentOf ⟨r₁, hr₁_con⟩,
          hd₁_d₂.symm.trans (congrArg N.componentOf hw1.symm)⟩
      · by_cases hw2 : w = N.edgeRev r₀
        · exact ⟨C.componentOf ⟨r₁, hr₁_con⟩,
            hd₁_d₂.symm.trans (hu_d₁.symm.trans (congrArg N.componentOf hw2.symm))⟩
        · exact ⟨C.componentOf ⟨w, ⟨hw1, hw2⟩⟩, rfl⟩
    have hC_planar : C.eulerChar = 2 * (C.componentCount : ℤ) :=
      IsComponentPlanar.of_iso φIso G.isPlanar
    rw [hχ, hcomp_eq] at hC_planar
    exact hC_planar

private def smoothSubdivideDartEquiv {n : ℕ} (G : PreDiagram n) (u : Fin (2 * n) ⊕ G.D) :
    {x : (G.subdivideEdge u).D // x ≠ Sum.inr false ∧ x ≠ Sum.inr true} ≃ G.D where
  toFun
    | ⟨Sum.inl x, _⟩ => x
    | ⟨Sum.inr false, hz⟩ => (hz.1 rfl).elim
    | ⟨Sum.inr true, hz⟩ => (hz.2 rfl).elim
  invFun x := ⟨Sum.inl x,
    ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
     fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h)⟩⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr false, hz⟩ => (hz.1 rfl).elim
    | ⟨Sum.inr true, hz⟩ => (hz.2 rfl).elim
  right_inv _ := rfl

/-- Smoothing the newly inserted $2$-valent vertex of `G.subdivideEdge u` recovers `G` up to
canonical isotopy. -/
def PreDiagram.smoothSubdivideEdgeIso {n : ℕ} (G : PreDiagram n) (u : Fin (2 * n) ⊕ G.D) :
    ((G.subdivideEdge u).smoothTwoValentEdge (Sum.inr false) (Sum.inr true)
      (fun h ↦ Bool.noConfusion (Sum.inr.inj h)) rfl rfl (by
        rw [show (G.subdivideEdge u).edgeRev (Sum.inr (Sum.inr false)) =
          Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl u) from rfl]
        rcases u with k | x <;> intro h <;> cases h)).Iso G where
  dartEquiv := smoothSubdivideDartEquiv G u
  isolatedEquiv := Equiv.refl _
  circleEquiv := Equiv.refl _
  map_rot := fun
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr false, hz⟩ => (hz.1 rfl).elim
    | ⟨Sum.inr true, hz⟩ => (hz.2 rfl).elim
  map_edgeRev := fun y ↦ by
    let Gsub := G.subdivideEdge u
    let d₁ : Gsub.D := Sum.inr false
    let d₂ : Gsub.D := Sum.inr true
    let eA := Equiv.sumAssoc (Fin (2 * n)) G.D Bool
    have hnloop : Gsub.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂ := by
      change eA (Sum.inl u) ≠ Sum.inr (Sum.inr true)
      rcases u with k | x <;> intro h <;> cases h
    let proj := (Equiv.refl (Fin (2 * n))).sumCongr (smoothSubdivideDartEquiv G u)
    have hem_proj : ∀ z : Fin (2 * n) ⊕ {x : Gsub.D // x ≠ d₁ ∧ x ≠ d₂},
        eA (Sum.inl (proj z)) = embedSurviving z := by
      rintro (k | ⟨x | b, hb⟩)
      · rfl
      · rfl
      · cases b
        · exact (hb.1 rfl).elim
        · exact (hb.2 rfl).elim
    apply (fun a b (h : eA (Sum.inl a) = eA (Sum.inl b)) ↦ Sum.inl.inj (eA.injective h))
    let y' : Fin (2 * n) ⊕ {x : Gsub.D // x ≠ d₁ ∧ x ≠ d₂} := y
    change eA (Sum.inl (proj (Gsub.smoothEdgeRev d₁ d₂
        (fun h ↦ Bool.noConfusion (Sum.inr.inj h)) hnloop y'))) =
      eA (Sum.inl (G.edgeRev (proj y')))
    rw [hem_proj, Gsub.embedSurviving_smoothEdgeRev d₁ d₂
      (fun h ↦ Bool.noConfusion (Sum.inr.inj h)) hnloop y', ← hem_proj]
    have hu₁ : Gsub.edgeRev (Sum.inr d₁) = eA (Sum.inl u) := rfl
    have hu₂ : Gsub.edgeRev (Sum.inr d₂) = eA (Sum.inl (G.edgeRev u)) := rfl
    rw [hu₁, hu₂]
    by_cases h1 : proj y' = u
    · rw [h1]; exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
    · have he1 : eA (Sum.inl (proj y')) ≠ eA (Sum.inl u) :=
        fun h ↦ h1 (Sum.inl.inj (eA.injective h))
      refine (ite_eq_right_of_eq_false _ _ (eq_false he1)).trans ?_
      by_cases h2 : proj y' = G.edgeRev u
      · rw [h2, G.edgeRev_edgeRev]; exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
      · have he2 : eA (Sum.inl (proj y')) ≠ eA (Sum.inl (G.edgeRev u)) :=
          fun h ↦ h2 (Sum.inl.inj (eA.injective h))
        refine (ite_eq_right_of_eq_false _ _ (eq_false he2)).trans ?_
        change G.subdivideEdgeRev u (eA (Sum.inl (proj y'))) = _
        rw [G.subdivideEdgeRev_inl_or_inr_inl]
        exact (ite_eq_right_of_eq_false _ _ (eq_false h1)).trans
          (ite_eq_right_of_eq_false _ _ (eq_false h2))

end Papers.arxiv_2401_06095
