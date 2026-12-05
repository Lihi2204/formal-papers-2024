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

public import Papers.arxiv_2401_06095.VerticalReflection

/-!
# Multi-Edge Contraction-Deletion Reduction

This module formalizes zero-valent isolated-vertex clearing, outer-only two-valent smoothing to
canonical basis diagrams, and the linear-combination reduction for parallel inner multi-edges in
Ethan Yi-Heng Liu, *On the Structure and Generators of the $n$th-order Chromatic Algebra*
(`arXiv:2401.06095v1`), proved under standard Lean axioms.

## Main declarations

* `PreDiagram.clearIsolated`, `diagramClass_clearIsolated`, `diagramClass_eq_of_dartCircleEquiv`,
  `part_boundaryPartition_of_outerDarts`, and `diagramClass_eq_beta_of_noInner_two_le`: clearing
  zero-valent isolated vertices for $n \ge 1$ and evaluating circle-free outer-only pre-diagrams
  with interior valencies $\ge 2$ to canonical basis elements `basisElem n (beta n π)`.
* `multiEdgeCoeff`, `PreDiagram.deleteMultiEdge`, `PreDiagram.contractMultiEdge`,
  `diagramClass_multiEdge`, and `diagramClass_deleteMultiEdge`: expressing a planar diagram with an
  $(m + 1)$-fold parallel inner multi-edge between two distinct active inner vertices as an explicit
  linear combination of its multi-edge contraction and multi-edge deletion.

## Source correspondence

* `arXiv:2401.06095v1`, Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. Zero-Valent Clearing and Outer-Only Reduction to `beta` -/

/-- Planar pre-diagram obtained from `G` by discarding all zero-valent isolated inner vertices. -/
@[expose] def PreDiagram.clearIsolated {n : ℕ} (G : PreDiagram n) : PreDiagram n where
  D := G.D
  fintypeD := G.fintypeD
  decidableEqD := G.decidableEqD
  rot := G.rot
  edgeRev := G.edgeRev
  isPerfectMatching_edgeRev := G.isPerfectMatching_edgeRev
  isolatedVertices := PEmpty
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := G.isPlanar

/-- For `1 ≤ n`, discarding all zero-valent isolated inner vertices preserves the class in
`ChromaticAlgebra n`. -/
theorem diagramClass_clearIsolated {n : ℕ} (hn : 1 ≤ n) (G : PreDiagram n) :
    diagramClass n (ChromaticDiagram.mk G.clearIsolated) =
      diagramClass n (ChromaticDiagram.mk G) := by
  suffices ∀ (k : ℕ) (P : PreDiagram n), Fintype.card P.isolatedVertices = k →
      diagramClass n (ChromaticDiagram.mk P.clearIsolated) =
        diagramClass n (ChromaticDiagram.mk P) from
    this (Fintype.card G.isolatedVertices) G rfl
  intro k
  induction k with
  | zero =>
    intro P hk
    have hemp : IsEmpty P.isolatedVertices := Fintype.card_eq_zero_iff.mp hk
    have hid : ∀ w : Fin (2 * n) ⊕ P.D,
        ((Equiv.refl (Fin (2 * n))).sumCongr (Equiv.refl P.D)) w = w := fun
      | Sum.inl _ | Sum.inr _ => rfl
    exact congrArg (diagramClass n) (ChromaticDiagram.sound
      { dartEquiv := Equiv.refl P.D
        isolatedEquiv := Equiv.equivOfIsEmpty PEmpty P.isolatedVertices
        circleEquiv := Equiv.refl P.circles
        map_rot := fun _ ↦ rfl
        map_edgeRev := fun w ↦ (hid _).trans (congrArg P.edgeRev (hid w).symm) })
  | succ k ih =>
    intro P hk
    obtain ⟨v₀⟩ : Nonempty P.isolatedVertices := Fintype.card_pos_iff.mp (by omega)
    let P' : PreDiagram n :=
      { D := P.D
        fintypeD := P.fintypeD
        decidableEqD := P.decidableEqD
        rot := P.rot
        edgeRev := P.edgeRev
        isPerfectMatching_edgeRev := P.isPerfectMatching_edgeRev
        isolatedVertices := {v : P.isolatedVertices // v ≠ v₀}
        fintypeIsolated := inferInstance
        decidableEqIsolated := inferInstance
        circles := P.circles
        fintypeCircles := P.fintypeCircles
        decidableEqCircles := P.decidableEqCircles
        isPlanar := P.isPlanar }
    let isoIso : {v : P.isolatedVertices // v ≠ v₀} ⊕ Unit ≃ P.isolatedVertices :=
      { toFun := fun | Sum.inl x => x.1 | Sum.inr () => v₀
        invFun := fun v ↦ if hv : v = v₀ then Sum.inr () else Sum.inl ⟨v, hv⟩
        left_inv := fun
          | Sum.inl ⟨x, hx⟩ => by dsimp only; split_ifs with hv; exacts [(hx hv).elim, rfl]
          | Sum.inr () => by dsimp only; split_ifs with hv; exacts [rfl, (hv rfl).elim]
        right_inv := fun v ↦ by dsimp only; split_ifs with hv; exacts [hv.symm, rfl] }
    have hcard : Fintype.card P'.isolatedVertices = k := by
      have hc := Fintype.card_congr isoIso
      rw [Fintype.card_sum, Fintype.card_unit, hk] at hc
      change Fintype.card {v : P.isolatedVertices // v ≠ v₀} = k
      omega
    have hid : ∀ w : Fin (2 * n) ⊕ P.D,
        ((Equiv.refl (Fin (2 * n))).sumCongr (Equiv.refl P.D)) w = w := fun
      | Sum.inl _ | Sum.inr _ => rfl
    let isoAdd : P'.addIsolatedVertex.Iso P :=
      { dartEquiv := Equiv.refl P.D
        isolatedEquiv := isoIso
        circleEquiv := Equiv.refl P.circles
        map_rot := fun _ ↦ rfl
        map_edgeRev := fun w ↦ (hid _).trans (congrArg P.edgeRev (hid w).symm) }
    exact (ih P' hcard).trans
      (((diagramClass_addIsolatedVertex hn (ChromaticDiagram.mk P')).symm.trans
        (congrArg (diagramClass n) (ChromaticDiagram.addIsolatedVertex_mk P'))).trans
        (congrArg (diagramClass n) (ChromaticDiagram.sound isoAdd)))

/-- For `1 ≤ n`, two pre-diagrams whose interior darts and vertexless circles correspond
compatibly with `rot` and `edgeRev` represent the same element of `ChromaticAlgebra n` regardless of
zero-valent isolated inner vertices. -/
theorem diagramClass_eq_of_dartCircleEquiv {n : ℕ} (hn : 1 ≤ n) {G₁ G₂ : PreDiagram n}
    (eD : G₁.D ≃ G₂.D) (eC : G₁.circles ≃ G₂.circles)
    (hrot : ∀ d, eD (G₁.rot d) = G₂.rot (eD d))
    (hrev : ∀ x, ((Equiv.refl (Fin (2 * n))).sumCongr eD) (G₁.edgeRev x) =
      G₂.edgeRev (((Equiv.refl (Fin (2 * n))).sumCongr eD) x)) :
    diagramClass n (ChromaticDiagram.mk G₁) = diagramClass n (ChromaticDiagram.mk G₂) := by
  let iso : G₁.clearIsolated.Iso G₂.clearIsolated :=
    { dartEquiv := eD
      isolatedEquiv := Equiv.refl PEmpty
      circleEquiv := eC
      map_rot := hrot
      map_edgeRev := hrev }
  exact (diagramClass_clearIsolated hn G₁).symm.trans
    ((congrArg (diagramClass n) (ChromaticDiagram.sound iso)).trans
      (diagramClass_clearIsolated hn G₂))

private theorem monodromy_preserve_aux {M : PaperLib.RibbonGraph.{0}} (Q : M.D → Prop)
    (hrot : ∀ z, Q (M.rot z) ↔ Q z) (hrev : ∀ z, Q (M.edgeRev z) ↔ Q z)
    {x y : M.D} (hc : M.componentOf x = M.componentOf y) : Q x ↔ Q y := by
  obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp hc
  suffices ∀ τ ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)), ∀ z, Q (τ z) ↔ Q z by
    rw [← hg]; exact this g.1 (M.monodromyGroup_def ▸ g.2) y
  intro τ hτ
  refine Subgroup.closure_induction (fun ρ hρ z ↦ ?_) (fun _ ↦ Iff.rfl)
    (fun _ _ _ _ ih₁ ih₂ z ↦ (ih₁ _).trans (ih₂ z))
    (fun ρ _ ih z ↦ by simpa using (ih (ρ⁻¹ z)).symm) hτ
  rcases hρ with rfl | rfl <;> [exact hrot z; exact hrev z]

/-- In any pre-diagram `G` whose interior darts attach exclusively to boundary points via `bdry`,
the boundary block of `bdry d₀` is the `bdry`-image of `G.rot.permOrbit d₀`. -/
theorem part_boundaryPartition_of_outerDarts {n : ℕ} (G : PreDiagram n)
    (bdry : G.D → Fin (2 * n)) (hbdry : ∀ d, G.edgeRev (Sum.inr d) = Sum.inl (bdry d))
    (d₀ : G.D) :
    G.boundaryPartition.part (bdry d₀) = (G.rot.permOrbit d₀).image bdry := by
  have hbdry_inl : ∀ d, G.edgeRev (Sum.inl (bdry d)) = Sum.inr d := fun d ↦
    hbdry d ▸ G.edgeRev_edgeRev (Sum.inr d)
  have hbdry_inj : Function.Injective bdry := fun d₁ d₂ h ↦
    Sum.inr.inj
      ((hbdry_inl d₁).symm.trans ((congrArg (G.edgeRev ∘ Sum.inl) h).trans (hbdry_inl d₂)))
  ext k
  rw [G.mem_part_boundaryPartition_iff, Finset.mem_image]
  refine ⟨fun hc ↦ ?_, fun ⟨d, hd, hdk⟩ ↦ ?_⟩
  · let Q : G.innerRibbonGraph.D → Prop := fun
      | Sum.inl l => ∃ d ∈ G.rot.permOrbit d₀, bdry d = l
      | Sum.inr d => d ∈ G.rot.permOrbit d₀
    have hrot : ∀ z, Q (G.innerRibbonGraph.rot z) ↔ Q z := fun
      | Sum.inl _ => Iff.rfl
      | Sum.inr d => G.rot.apply_mem_permOrbit_iff d₀ d
    have hrev : ∀ z, Q (G.innerRibbonGraph.edgeRev z) ↔ Q z := by
      rintro (l | d)
      · change Q (G.edgeRev (Sum.inl l)) ↔ _
        cases h : G.edgeRev (Sum.inl l) with
        | inl l' =>
          refine ⟨fun ⟨d, _, hbd⟩ ↦ ?_, fun ⟨d, _, hbd⟩ ↦ ?_⟩
          · have h1 : G.edgeRev (Sum.inl l') = Sum.inl l := h ▸ G.edgeRev_edgeRev (Sum.inl l)
            rw [← hbd, hbdry_inl d] at h1; cases h1
          · rw [← hbd, hbdry_inl d] at h; cases h
        | inr d =>
          have hbd : bdry d = l := Sum.inl.inj ((hbdry d).symm.trans (h ▸ G.edgeRev_edgeRev _))
          exact ⟨fun hd ↦ ⟨d, hd, hbd⟩, fun ⟨d', hd', hbd'⟩ ↦
            hbdry_inj (hbd.trans hbd'.symm) ▸ hd'⟩
      · change Q (G.edgeRev (Sum.inr d)) ↔ d ∈ G.rot.permOrbit d₀
        rw [hbdry d]
        exact ⟨fun ⟨d', hd', hbd⟩ ↦ hbdry_inj hbd ▸ hd', fun hd ↦ ⟨d, hd, rfl⟩⟩
    exact (monodromy_preserve_aux Q hrot hrev hc).mpr ⟨d₀, G.rot.self_mem_permOrbit d₀, rfl⟩
  · subst hdk
    obtain ⟨m, hm⟩ := G.rot.mem_permOrbit.mp hd
    let rotI : Perm (Fin (2 * n) ⊕ G.D) := (1 : Perm (Fin (2 * n))).sumCongr G.rot
    have hpow : ∀ (t : ℤ) (x : G.D),
        (rotI ^ t) (Sum.inr x) = Sum.inr ((G.rot ^ t) x) := fun t ↦ by
      induction t using Int.induction_on with
      | zero => intro _; rfl
      | succ t ih =>
        intro x
        rw [add_comm (t : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one, Perm.mul_apply, ih]
        rfl
      | pred t ih =>
        intro x
        rw [sub_eq_add_neg, add_comm (-t : ℤ) (-1), zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
          Perm.mul_apply, ih]
        exact rotI.injective (by simp [rotI])
    have hc_inr : G.innerRibbonGraph.componentOf (Sum.inr d) =
        G.innerRibbonGraph.componentOf (Sum.inr d₀) :=
      G.innerRibbonGraph.componentOf_eq_componentOf_iff.mpr
        ⟨⟨G.innerRibbonGraph.rot ^ m,
          Subgroup.zpow_mem _ G.innerRibbonGraph.rot_mem_monodromyGroup m⟩,
         (hpow m d₀).trans (congrArg Sum.inr hm)⟩
    have hc₁ := hbdry d ▸ G.innerRibbonGraph.componentOf_edgeRev (Sum.inr d)
    have hc₀ := hbdry d₀ ▸ G.innerRibbonGraph.componentOf_edgeRev (Sum.inr d₀)
    exact (hc₁.trans hc_inr).trans hc₀.symm

private theorem boundaryPartition_smoothTwoValentEdge {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    {k₁ k₂ : Fin (2 * n)} (hk₁ : G.edgeRev (Sum.inr d₁) = Sum.inl k₁)
    (hk₂ : G.edgeRev (Sum.inr d₂) = Sum.inl k₂) :
    have hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂ := by rw [hk₁]; simp
    (G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop).boundaryPartition = G.boundaryPartition := by
  intro hnloop
  let G' := G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop
  have hk₁_inl : G.edgeRev (Sum.inl k₁) = Sum.inr d₁ := hk₁ ▸ G.edgeRev_edgeRev (Sum.inr d₁)
  have hk₂_inl : G.edgeRev (Sum.inl k₂) = Sum.inr d₂ := hk₂ ▸ G.edgeRev_edgeRev (Sum.inr d₂)
  have hsm_k₁ : G'.edgeRev (Sum.inl k₁) = Sum.inl k₂ := by
    apply embedSurviving_injective (d₁ := d₁) (d₂ := d₂)
    have he := G.embedSurviving_smoothEdgeRev d₁ d₂ hne hnloop (Sum.inl k₁)
    rw [embedSurviving_inl, hk₁, hk₂, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at he
    exact he
  have hconn_G : G.innerRibbonGraph.componentOf (Sum.inl k₁) =
      G.innerRibbonGraph.componentOf (Sum.inl k₂) := by
    have c1 := hk₁ ▸ G.innerRibbonGraph.componentOf_edgeRev (Sum.inr d₁)
    have c2 : G.innerRibbonGraph.componentOf (Sum.inr d₂) =
        G.innerRibbonGraph.componentOf (Sum.inr d₁) := by
      have cr := G.innerRibbonGraph.componentOf_rot (Sum.inr d₁)
      rwa [show G.innerRibbonGraph.rot (Sum.inr d₁) = Sum.inr d₂ from congrArg Sum.inr hr₁] at cr
    have c3 := hk₂ ▸ G.innerRibbonGraph.componentOf_edgeRev (Sum.inr d₂)
    exact c1.trans (c2.symm.trans c3.symm)
  have hconn_G' : G'.innerRibbonGraph.componentOf (Sum.inl k₁) =
      G'.innerRibbonGraph.componentOf (Sum.inl k₂) := by
    have c1 := G'.innerRibbonGraph.componentOf_edgeRev (Sum.inl k₁)
    change G'.innerRibbonGraph.componentOf (G'.edgeRev (Sum.inl k₁)) = _ at c1
    rwa [hsm_k₁, eq_comm] at c1
  apply Finpartition.ext_of_part; intro b _; ext a
  rw [G'.mem_part_boundaryPartition_iff, G.mem_part_boundaryPartition_iff]
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨g, hg⟩ := G'.innerRibbonGraph.componentOf_eq_componentOf_iff.mp hc
    have hstep : ∀ τ ∈ Subgroup.closure
        ({G'.innerRibbonGraph.rot, G'.innerRibbonGraph.edgeRev} : Set (Perm G'.innerRibbonGraph.D)),
        ∀ w : G'.innerRibbonGraph.D,
          G.innerRibbonGraph.componentOf (embedSurviving (d₁ := d₁) (d₂ := d₂) (τ w)) =
            G.innerRibbonGraph.componentOf (embedSurviving (d₁ := d₁) (d₂ := d₂) w) := by
      intro τ hτ
      refine Subgroup.closure_induction (fun ρ hρ w ↦ ?_) (fun _ ↦ rfl)
        (fun _ _ _ _ ih₁ ih₂ w ↦ (ih₁ _).trans (ih₂ w))
        (fun ρ _ ih w ↦ by simpa using (ih (ρ⁻¹ w)).symm) hτ
      rcases hρ with rfl | rfl
      · have hrw : embedSurviving (d₁ := d₁) (d₂ := d₂) (G'.innerRibbonGraph.rot w) =
            G.innerRibbonGraph.rot (embedSurviving w) := by rcases w with _ | _ <;> rfl
        rw [hrw]; exact G.innerRibbonGraph.componentOf_rot _
      · change G.innerRibbonGraph.componentOf
            (embedSurviving (G.smoothEdgeRev d₁ d₂ hne hnloop w)) = _
        rw [G.embedSurviving_smoothEdgeRev d₁ d₂ hne hnloop w]
        by_cases h1 : embedSurviving (d₁ := d₁) (d₂ := d₂) w = G.edgeRev (Sum.inr d₁)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), h1, hk₁, hk₂]; exact hconn_G.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
          by_cases h2 : embedSurviving (d₁ := d₁) (d₂ := d₂) w = G.edgeRev (Sum.inr d₂)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), h2, hk₁, hk₂]; exact hconn_G
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
            exact G.innerRibbonGraph.componentOf_edgeRev _
    have happ := hstep g.1 (G'.innerRibbonGraph.monodromyGroup_def ▸ g.2) (Sum.inl b)
    rwa [hg] at happ
  · let proj : G.innerRibbonGraph.D → G'.innerRibbonGraph.D := fun
      | Sum.inl k => Sum.inl k
      | Sum.inr x =>
        if hx : x ≠ d₁ ∧ x ≠ d₂ then (Sum.inr (⟨x, hx⟩ : G'.D) : G'.innerRibbonGraph.D)
        else Sum.inl k₁
    have hp_pos : ∀ (x : G.D) (hx : x ≠ d₁ ∧ x ≠ d₂),
        proj (Sum.inr x) = Sum.inr (⟨x, hx⟩ : G'.D) :=
      fun _ hx ↦ dite_eq_left_of_eq_true (eq_true hx)
    have hp_neg : ∀ (x : G.D), ¬ (x ≠ d₁ ∧ x ≠ d₂) → proj (Sum.inr x) = Sum.inl k₁ :=
      fun _ hx ↦ dite_eq_right_of_eq_false (eq_false hx)
    obtain ⟨g, hg⟩ := G.innerRibbonGraph.componentOf_eq_componentOf_iff.mp hc
    have hstep : ∀ τ ∈ Subgroup.closure
        ({G.innerRibbonGraph.rot, G.innerRibbonGraph.edgeRev} : Set (Perm G.innerRibbonGraph.D)),
        ∀ z : G.innerRibbonGraph.D,
          G'.innerRibbonGraph.componentOf (proj (τ z)) =
            G'.innerRibbonGraph.componentOf (proj z) := by
      intro τ hτ
      refine Subgroup.closure_induction (fun ρ hρ z ↦ ?_) (fun _ ↦ rfl)
        (fun _ _ _ _ ih₁ ih₂ z ↦ (ih₁ _).trans (ih₂ z))
        (fun ρ _ ih z ↦ by simpa using (ih (ρ⁻¹ z)).symm) hτ
      rcases hρ with rfl | rfl
      · rcases z with k | x
        · rfl
        · change G'.innerRibbonGraph.componentOf (proj (Sum.inr (G.rot x))) =
            G'.innerRibbonGraph.componentOf (proj (Sum.inr x))
          by_cases h2 : x ≠ d₁ ∧ x ≠ d₂
          · have h1 : G.rot x ≠ d₁ ∧ G.rot x ≠ d₂ := (twoValent_rot_keep hr₁ hr₂ x).mpr h2
            rw [hp_pos _ h1, hp_pos _ h2]
            exact G'.innerRibbonGraph.componentOf_rot (Sum.inr (⟨x, h2⟩ : G'.D))
          · have h1 : ¬ (G.rot x ≠ d₁ ∧ G.rot x ≠ d₂) :=
              fun h ↦ h2 ((twoValent_rot_keep hr₁ hr₂ x).mp h)
            rw [hp_neg _ h1, hp_neg _ h2]
      · change G'.innerRibbonGraph.componentOf (proj (G.edgeRev z)) = _
        by_cases hz1 : z = Sum.inr d₁
        · subst hz1; rw [hk₁, hp_neg d₁ (by simp)]
        · by_cases hz2 : z = Sum.inr d₂
          · subst hz2; rw [hk₂, hp_neg d₂ (by simp)]; exact hconn_G'.symm
          · by_cases hzk1 : z = Sum.inl k₁
            · subst hzk1; rw [hk₁_inl, hp_neg d₁ (by simp)]
            · by_cases hzk2 : z = Sum.inl k₂
              · subst hzk2; rw [hk₂_inl, hp_neg d₂ (by simp)]; exact hconn_G'
              · have hpz : embedSurviving (d₁ := d₁) (d₂ := d₂) (proj z) = z := by
                  rcases z with k | x
                  · rfl
                  · have hx : x ≠ d₁ ∧ x ≠ d₂ :=
                      ⟨fun e ↦ hz1 (congrArg Sum.inr e), fun e ↦ hz2 (congrArg Sum.inr e)⟩
                    rw [hp_pos x hx]; rfl
                have hprz : embedSurviving (d₁ := d₁) (d₂ := d₂) (proj (G.edgeRev z)) =
                    G.edgeRev z := by
                  rcases hr : G.edgeRev z with k | x
                  · rfl
                  · have hx : x ≠ d₁ ∧ x ≠ d₂ := by
                      refine ⟨fun e ↦ hzk1 ?_, fun e ↦ hzk2 ?_⟩
                      · exact (G.edgeRev_edgeRev z).symm.trans
                          ((congrArg G.edgeRev (hr.trans (congrArg Sum.inr e))).trans hk₁)
                      · exact (G.edgeRev_edgeRev z).symm.trans
                          ((congrArg G.edgeRev (hr.trans (congrArg Sum.inr e))).trans hk₂)
                    rw [hp_pos x hx]; rfl
                have hsm_eq : G'.edgeRev (proj z) = proj (G.edgeRev z) := by
                  apply embedSurviving_injective (d₁ := d₁) (d₂ := d₂)
                  change embedSurviving (G.smoothEdgeRev d₁ d₂ hne hnloop (proj z)) = _
                  rw [G.embedSurviving_smoothEdgeRev d₁ d₂ hne hnloop (proj z), hpz, hprz,
                    hk₁, hk₂]
                  split_ifs with h1 h2
                  · exact absurd h1 hzk1
                  · exact absurd h2 hzk2
                  · rfl
                rw [← hsm_eq]
                exact G'.innerRibbonGraph.componentOf_edgeRev (proj z)
    have happ := hstep g.1 (G.innerRibbonGraph.monodromyGroup_def ▸ g.2) (Sum.inl b)
    rwa [hg] at happ

/-- For `1 ≤ n`, any circle-free planar pre-diagram `G` without inner edges whose active inner
vertices all have valency at least `2` and whose boundary partition equals `π.1.1` represents
`basisElem n (beta n π)` in `ChromaticAlgebra n`. -/
theorem diagramClass_eq_beta_of_noInner_two_le {n : ℕ} (hn : 1 ≤ n) (G : PreDiagram n)
    (π : SingletonFreeNoncrossingPartition (2 * n))
    (hno : ∀ d : G.D, ¬ G.IsInnerDart d) (hcir : IsEmpty G.circles)
    (hdeg : ∀ d : G.D, 2 ≤ (G.rot.permOrbit d).card)
    (hpart : G.boundaryPartition = π.1.1) :
    diagramClass n (ChromaticDiagram.mk G) = basisElem n (beta n π) := by
  suffices ∀ (c : ℕ) (P : PreDiagram n), Fintype.card P.D = c →
      (∀ d : P.D, ¬ P.IsInnerDart d) → IsEmpty P.circles →
      (∀ d : P.D, 2 ≤ (P.rot.permOrbit d).card) → P.boundaryPartition = π.1.1 →
      diagramClass n (ChromaticDiagram.mk P) = basisElem n (beta n π) from
    this (Fintype.card G.D) G rfl hno hcir hdeg hpart
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro P hc hnoP hcirP hdegP hpartP
    by_cases h3 : ∀ d : P.D, 3 ≤ (P.rot.permOrbit d).card
    · rw [← diagramClass_clearIsolated hn P]
      let P₀ := P.clearIsolated
      have hno₀ : ∀ d : P₀.D, ¬ P₀.IsInnerDart d := fun d hd ↦
        let ⟨d', hd'⟩ := (P₀.isInnerDart_iff d).mp hd
        hnoP d ((P.isInnerDart_iff d).mpr ⟨d', hd'⟩)
      have hpart₀ : P₀.boundaryPartition = π.1.1 :=
        (Finpartition.ext_of_part fun k₂ _ ↦ Finset.ext fun k₁ ↦ by
          rw [P₀.mem_part_boundaryPartition_iff, P.mem_part_boundaryPartition_iff]; rfl).trans
          hpartP
      have hbasis : P₀.IsBasisPreDiagram :=
        (PreDiagram.isBasisPreDiagram_iff P₀).mpr
          ⟨hno₀, ⟨fun x ↦ PEmpty.elim x⟩, hcirP, h3⟩
      let b₀ : ChromaticBasisDiagram n :=
        ⟨ChromaticDiagram.mk P₀, (ChromaticDiagram.isBasisDiagram_mk_iff P₀).mpr hbasis⟩
      have hb_eq : b₀ = beta n π := by
        apply alpha_injective n
        rw [alpha_beta]
        apply SingletonFreeNoncrossingPartition.ext
        rw [coe_alpha, show b₀.1 = ChromaticDiagram.mk P₀ from rfl,
          ChromaticDiagram.boundaryPartition_mk]
        exact hpart₀
      rw [basisElem_apply, ← hb_eq]
    · push Not at h3
      obtain ⟨d₁, hd₁_lt⟩ := h3
      have hd₁_card : (P.rot.permOrbit d₁).card = 2 := by have := hdegP d₁; omega
      let d₂ := P.rot d₁
      have hne : d₁ ≠ d₂ := fun h ↦ by
        have hns : d₁ ∉ P.rot.support := Perm.notMem_support.mpr h.symm
        have hs := Perm.permOrbit_eq_singleton_of_notMem_support hns
        rw [hs, Finset.card_singleton] at hd₁_card
        omega
      have hd₂_mem : d₂ ∈ P.rot.permOrbit d₁ :=
        (P.rot.apply_mem_permOrbit_iff d₁ d₁).mpr (P.rot.self_mem_permOrbit d₁)
      have horb_pair : P.rot.permOrbit d₁ = {d₁, d₂} := (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with hxd₁ | hx'
          · rw [hxd₁]; exact P.rot.self_mem_permOrbit d₁
          · rw [Finset.mem_singleton.mp hx']; exact hd₂_mem)
        (by rw [hd₁_card, Finset.card_pair hne])).symm
      have hr₁ : P.rot d₁ = d₂ := rfl
      have hr₂ : P.rot d₂ = d₁ := by
        have hmem : P.rot d₂ ∈ ({d₁, d₂} : Finset P.D) :=
          horb_pair ▸ (P.rot.apply_mem_permOrbit_iff d₁ d₂).mpr hd₂_mem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · exact absurd (P.rot.injective (Finset.mem_singleton.mp h)) hne.symm
      obtain ⟨k₁, hk₁⟩ := (P.not_isInnerDart_iff d₁).mp (hnoP d₁)
      obtain ⟨k₂, hk₂⟩ := (P.not_isInnerDart_iff d₂).mp (hnoP d₂)
      have hnloop : P.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂ := by rw [hk₁]; simp
      let P' := P.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop
      rw [diagramClass_smoothTwoValentEdge P d₁ d₂ hne hr₁ hr₂ hnloop]
      have hlt : Fintype.card P'.D < c := by
        rw [← hc]
        exact Fintype.card_lt_of_injective_not_surjective
          (Subtype.val : {x : P.D // x ≠ d₁ ∧ x ≠ d₂} → P.D) Subtype.val_injective
          fun hsurj ↦ let ⟨x, hx⟩ := hsurj d₁; x.2.1 hx
      have hno' : ∀ x : P'.D, ¬ P'.IsInnerDart x := fun x hx ↦ by
        obtain ⟨y, hy⟩ := (P'.isInnerDart_iff x).mp hx
        let x' : {w : P.D // w ≠ d₁ ∧ w ≠ d₂} := x
        let y' : {w : P.D // w ≠ d₁ ∧ w ≠ d₂} := y
        have he := P.embedSurviving_smoothEdgeRev d₁ d₂ hne hnloop (Sum.inr x')
        have hy' : P.smoothEdgeRev d₁ d₂ hne hnloop (Sum.inr x') = Sum.inr y' := hy
        rw [hy', embedSurviving_inr, embedSurviving_inr, hk₁, hk₂,
          ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
          ite_eq_right_of_eq_false _ _ (eq_false (by simp))] at he
        exact hnoP x'.1 ((P.isInnerDart_iff x'.1).mpr ⟨y'.1, he.symm⟩)
      have hdeg' : ∀ x : P'.D, 2 ≤ (P'.rot.permOrbit x).card := fun x ↦ by
        let x' : {w : P.D // w ≠ d₁ ∧ w ≠ d₂} := x
        let rot' : Perm {w : P.D // w ≠ d₁ ∧ w ≠ d₂} :=
          P.rot.subtypePerm (twoValent_rot_keep hr₁ hr₂)
        have hpow_sub : ∀ (m : ℤ) (w : {u : P.D // u ≠ d₁ ∧ u ≠ d₂}),
            ((rot' ^ m) w).1 = (P.rot ^ m) w.1 := fun m ↦ by
          induction m using Int.induction_on with
          | zero => intro _; rfl
          | succ m ihm =>
            intro w
            rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
              Perm.mul_apply, Perm.mul_apply]
            exact (show (rot' ((rot' ^ (m : ℤ)) w)).1 = P.rot ((rot' ^ (m : ℤ)) w).1 from rfl).trans
              (congrArg P.rot (ihm w))
          | pred m ihm =>
            intro w
            rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one,
              zpow_add, zpow_neg_one, Perm.mul_apply, Perm.mul_apply]
            apply P.rot.injective
            have hinv : ∀ {α : Type} (σ : Perm α) (y : α), σ (σ⁻¹ y) = y := fun _ _ ↦ by simp
            exact (show P.rot (rot'⁻¹ ((rot' ^ (-m : ℤ)) w)).1 =
                (rot' (rot'⁻¹ ((rot' ^ (-m : ℤ)) w))).1 from rfl).trans
              ((congrArg Subtype.val (hinv rot' _)).trans
                ((ihm w).trans (hinv P.rot _).symm))
        have himg : (rot'.permOrbit x').image Subtype.val = P.rot.permOrbit x'.1 := by
          ext z
          rw [Finset.mem_image, Perm.mem_permOrbit]
          refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ?_⟩
          · obtain ⟨m, hm⟩ := rot'.mem_permOrbit.mp hw
            exact ⟨m, (hpow_sub m x').symm.trans (hm ▸ hwz)⟩
          · have hzne : z ≠ d₁ ∧ z ≠ d₂ := by
              refine ⟨fun hzd₁ ↦ x'.2.1 ?_, fun hzd₂ ↦ ?_⟩
              · rw [hzd₁] at hz
                have hmem : x'.1 ∈ P.rot.permOrbit d₁ := P.rot.mem_permOrbit.mpr hz.symm
                rw [horb_pair] at hmem
                exact (Finset.mem_insert.mp hmem).elim id
                  fun h ↦ absurd (Finset.mem_singleton.mp h) x'.2.2
              · rw [hzd₂] at hz
                have hmem : x'.1 ∈ P.rot.permOrbit d₁ :=
                  P.rot.mem_permOrbit.mpr ((P.rot.mem_permOrbit.mp hd₂_mem).trans hz.symm)
                rw [horb_pair] at hmem
                exact (Finset.mem_insert.mp hmem).elim (fun h ↦ absurd h x'.2.1)
                  (fun h ↦ absurd (Finset.mem_singleton.mp h) x'.2.2)
            obtain ⟨m, hm⟩ := hz
            exact ⟨⟨z, hzne⟩, rot'.mem_permOrbit.mpr ⟨m, Subtype.ext ((hpow_sub m x').trans hm)⟩,
              rfl⟩
        change 2 ≤ (rot'.permOrbit x').card
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
        exact hdegP x'.1
      have hpart' : P'.boundaryPartition = π.1.1 :=
        (boundaryPartition_smoothTwoValentEdge P d₁ d₂ hne hr₁ hr₂ hk₁ hk₂).trans hpartP
      exact ih (Fintype.card P'.D) hlt P' rfl hno' hcirP hdeg' hpart'

/-! ### 2. Multi-Edge Contraction-Deletion Linear Combination -/

/-- Alternating polynomial coefficient $c_k(Q) \in \mathbb{C}((Q))$ in the contraction-deletion
expansion of a $k$-fold parallel inner multi-edge (`c₀ = 0`, `c_{k+1} = (Q - 1)^k - c_k`). -/
@[expose] noncomputable def multiEdgeCoeff : ℕ → ChromaticField
  | 0 => 0
  | k + 1 => (chromaticQ - 1) ^ k - multiEdgeCoeff k

@[simp] theorem multiEdgeCoeff_zero : multiEdgeCoeff 0 = 0 := rfl

@[simp] theorem multiEdgeCoeff_succ (k : ℕ) :
    multiEdgeCoeff (k + 1) = (chromaticQ - 1) ^ k - multiEdgeCoeff k := rfl

theorem multiEdgeCoeff_one : multiEdgeCoeff 1 = 1 := by
  rw [multiEdgeCoeff_succ, pow_zero, multiEdgeCoeff_zero, sub_zero]

/-- Extension of an interior-dart predicate `K : D → Prop` to `Fin (2 * n) ⊕ D`. -/
@[expose] def keepAugOf {n : ℕ} {D : Type} (K : D → Prop) : Fin (2 * n) ⊕ D → Prop
  | Sum.inl _ => True
  | Sum.inr x => K x

instance instDecidableKeepAugOf {n : ℕ} {D : Type} (K : D → Prop) [DecidablePred K] :
    DecidablePred (@keepAugOf n D K)
  | Sum.inl _ => isTrue trivial
  | Sum.inr x => inferInstanceAs (Decidable (K x))

/-- Equivalence identifying `{z : Fin (2 * n) ⊕ D // keepAugOf K z}` with
`Fin (2 * n) ⊕ {x // K x}`. -/
def keepAugOfEquiv {n : ℕ} {D : Type} (K : D → Prop) :
    {z : Fin (2 * n) ⊕ D // keepAugOf K z} ≃ Fin (2 * n) ⊕ {x : D // K x} where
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

/-- Restriction of `G.edgeRev` to an `edgeRev`-invariant subset `K` of interior darts. -/
@[expose] def restrictInnerEdgeRev {n : ℕ} (G : PreDiagram n) (K : G.D → Prop)
    (hK : ∀ z : Fin (2 * n) ⊕ G.D, keepAugOf K (G.edgeRev z) ↔ keepAugOf K z) :
    Perm (Fin (2 * n) ⊕ {x : G.D // K x}) :=
  (keepAugOfEquiv K).permCongr (G.edgeRev.subtypePerm hK)

theorem restrictInnerEdgeRev_val {n : ℕ} (G : PreDiagram n) (K : G.D → Prop)
    (hK : ∀ z : Fin (2 * n) ⊕ G.D, keepAugOf K (G.edgeRev z) ↔ keepAugOf K z)
    (y : Fin (2 * n) ⊕ {x : G.D // K x}) :
    Sum.map id Subtype.val (restrictInnerEdgeRev G K hK y) =
      G.edgeRev (Sum.map id Subtype.val y) := by
  have h1 : ∀ z : {w : Fin (2 * n) ⊕ G.D // keepAugOf K w},
      Sum.map id Subtype.val (keepAugOfEquiv K z) = z.1 := by
    rintro ⟨_ | _, _⟩ <;> rfl
  dsimp only [restrictInnerEdgeRev, Equiv.permCongr_apply]
  rw [h1]
  rcases y with _ | _ <;> rfl

theorem isPerfectMatching_restrictInnerEdgeRev {n : ℕ} (G : PreDiagram n) (K : G.D → Prop)
    (hK : ∀ z : Fin (2 * n) ⊕ G.D, keepAugOf K (G.edgeRev z) ↔ keepAugOf K z) :
    TauCeti.IsPerfectMatching (restrictInnerEdgeRev G K hK) := by
  have hinj : Function.Injective (Sum.map (@id (Fin (2 * n))) (Subtype.val : {x // K x} → G.D)) :=
    Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun y ↦ hinj ?_, fun y hy ↦ G.edgeRev_ne_self (Sum.map id Subtype.val y) ?_⟩
  · rw [restrictInnerEdgeRev_val, restrictInnerEdgeRev_val, G.edgeRev_edgeRev]
  · rw [← restrictInnerEdgeRev_val G K hK y, hy]

theorem isPlanar_restrictInnerDarts {n : ℕ} (G : PreDiagram n) (K : G.D → Prop) [DecidablePred K]
    (hK : ∀ z : Fin (2 * n) ⊕ G.D, keepAugOf K (G.edgeRev z) ↔ keepAugOf K z) :
    (augRibbonGraphAux n {x : G.D // K x} (G.rot.firstReturn K)
      (restrictInnerEdgeRev G K hK) (isPerfectMatching_restrictInnerEdgeRev G K hK)).eulerChar =
    2 * ((augRibbonGraphAux n {x : G.D // K x} (G.rot.firstReturn K)
      (restrictInnerEdgeRev G K hK)
      (isPerfectMatching_restrictInnerEdgeRev G K hK)).componentCount : ℤ) := by
  let decK : DecidablePred (keepAugOf K : G.augRibbonGraph.D → Prop) := instDecidableKeepAugOf K
  let delG := @deleteEdges G.augRibbonGraph (keepAugOf K) decK hK
  let σAug : Perm (Fin (2 * n) ⊕ G.D) := (finRotate (2 * n))⁻¹.sumCongr G.rot
  let iso : delG.Iso (augRibbonGraphAux n {x : G.D // K x} (G.rot.firstReturn K)
      (restrictInnerEdgeRev G K hK) (isPerfectMatching_restrictInnerEdgeRev G K hK)) :=
    { dart := keepAugOfEquiv (n := n) K
      map_rot := fun z ↦ by
        let z' : {w : Fin (2 * n) ⊕ G.D // keepAugOf K w} := z
        change keepAugOfEquiv (n := n) K (@Perm.firstReturn _ _ σAug (keepAugOf K) decK z') =
          ((finRotate (2 * n))⁻¹.sumCongr (G.rot.firstReturn K)) (keepAugOfEquiv (n := n) K z')
        rcases z' with ⟨k | x, hx⟩
        · have hstep : σAug (Sum.inl k) = Sum.inl ((finRotate (2 * n))⁻¹ k) := rfl
          have hfr := σAug.firstReturn_apply_of_apply (keepAugOf K)
            (x := ⟨Sum.inl k, trivial⟩) (by rw [hstep]; trivial)
          have hsub : σAug.firstReturn (keepAugOf K) ⟨Sum.inl k, trivial⟩ =
              ⟨Sum.inl ((finRotate (2 * n))⁻¹ k), trivial⟩ :=
            Subtype.ext ((congrArg Subtype.val hfr).trans hstep)
          rw [hsub]; rfl
        · let r := G.rot.firstReturnTime K ⟨x, hx⟩
          have hpow : ∀ m : ℕ, (σAug ^ m) (Sum.inr x) = Sum.inr ((G.rot ^ m) x) := fun m ↦ by
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [pow_succ' σAug m, Perm.mul_apply, ih, pow_succ' G.rot m, Perm.mul_apply]; rfl
          have hrt : σAug.firstReturnTime (keepAugOf K) ⟨Sum.inr x, hx⟩ = r :=
            (σAug.firstReturnTime_eq_iff (keepAugOf K) ⟨Sum.inr x, hx⟩).mpr
              ⟨G.rot.firstReturnTime_pos K ⟨x, hx⟩, by
                rw [hpow]; exact G.rot.pow_firstReturnTime_apply_prop K ⟨x, hx⟩,
               fun m hm0 hmr ↦ by
                rw [hpow]; exact G.rot.not_prop_pow_apply_of_lt_firstReturnTime K ⟨x, hx⟩ hm0 hmr⟩
          have hval : (σAug.firstReturn (keepAugOf K) ⟨Sum.inr x, hx⟩).1 =
              Sum.inr (G.rot.firstReturn K ⟨x, hx⟩).1 := by
            rw [Perm.coe_firstReturn_apply, hrt, hpow, Perm.coe_firstReturn_apply]
          have hsub : σAug.firstReturn (keepAugOf K) ⟨Sum.inr x, hx⟩ =
              ⟨Sum.inr (G.rot.firstReturn K ⟨x, hx⟩).1, (G.rot.firstReturn K ⟨x, hx⟩).2⟩ :=
            Subtype.ext hval
          rw [hsub]; rfl
      map_edgeRev := fun z ↦ by
        let z' : {w : Fin (2 * n) ⊕ G.D // keepAugOf K w} := z
        change keepAugOfEquiv (n := n) K (G.edgeRev.subtypePerm hK z') =
          restrictInnerEdgeRev G K hK (keepAugOfEquiv (n := n) K z')
        dsimp only [restrictInnerEdgeRev, Equiv.permCongr_apply]
        rw [Equiv.symm_apply_apply] }
  exact (@IsComponentPlanar.deleteEdges G.augRibbonGraph G.isPlanar (keepAugOf K) decK hK).of_iso
    iso

/-- Planar pre-diagram obtained by deleting all inner edges outside an `edgeRev`-invariant interior
dart predicate `K` and clearing zero-valent isolated vertices. -/
@[expose] def PreDiagram.restrictInnerDarts {n : ℕ} (G : PreDiagram n) (K : G.D → Prop)
    [DecidablePred K]
    (hK : ∀ z : Fin (2 * n) ⊕ G.D, keepAugOf K (G.edgeRev z) ↔ keepAugOf K z) : PreDiagram n where
  D := {x : G.D // K x}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := G.rot.firstReturn K
  edgeRev := restrictInnerEdgeRev G K hK
  isPerfectMatching_edgeRev := isPerfectMatching_restrictInnerEdgeRev G K hK
  isolatedVertices := PEmpty
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := isPlanar_restrictInnerDarts G K hK

/-- Predicate retaining interior darts outside a bundle `(u, v)` of inner edges. -/
@[expose] def keepMultiDart {D : Type} {k : ℕ} (u v : Fin k ↪ D) (x : D) : Prop :=
  (∀ r, x ≠ u r) ∧ (∀ r, x ≠ v r)

@[simp]
theorem keepMultiDart_iff {D : Type} {k : ℕ} (u v : Fin k ↪ D) (x : D) :
    keepMultiDart u v x ↔ (∀ r, x ≠ u r) ∧ (∀ r, x ≠ v r) := Iff.rfl

instance instDecidableKeepMultiDart {D : Type} [DecidableEq D] {k : ℕ} (u v : Fin k ↪ D) :
    DecidablePred (keepMultiDart u v) :=
  fun x ↦ inferInstanceAs (Decidable ((∀ r, x ≠ u r) ∧ (∀ r, x ≠ v r)))

theorem keepAugOf_keepMultiDart_edgeRev_iff {n k : ℕ} (G : PreDiagram n) (u v : Fin k ↪ G.D)
    (hrev : ∀ r, G.edgeRev (Sum.inr (u r)) = Sum.inr (v r)) (z : Fin (2 * n) ⊕ G.D) :
    keepAugOf (keepMultiDart u v) (G.edgeRev z) ↔ keepAugOf (keepMultiDart u v) z := by
  have hrev_v : ∀ r, G.edgeRev (Sum.inr (v r)) = Sum.inr (u r) := fun r ↦
    hrev r ▸ G.edgeRev_edgeRev (Sum.inr (u r))
  have hiff : ∀ w : Fin (2 * n) ⊕ G.D,
      keepAugOf (keepMultiDart u v) w ↔
        (∀ r, w ≠ Sum.inr (u r)) ∧ (∀ r, w ≠ Sum.inr (v r)) := by
    rintro (l | x) <;> simp [keepAugOf, keepMultiDart]
  rw [hiff, hiff]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨fun r h ↦ h2 r (h ▸ hrev r), fun r h ↦ h1 r (h ▸ hrev_v r)⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨fun r h ↦ h2 r ((G.edgeRev_edgeRev z).symm.trans ((congrArg G.edgeRev h).trans (hrev r))),
       fun r h ↦
         h1 r ((G.edgeRev_edgeRev z).symm.trans ((congrArg G.edgeRev h).trans (hrev_v r)))⟩⟩

private theorem firstReturn_subtype_tower {α : Type} [Finite α]
    (σ : Perm α) {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hqp : q ≤ p)
    (q' : {x : α // p x} → Prop) [DecidablePred q']
    (hq_iff : ∀ x : {x : α // p x}, q' x ↔ q x.1)
    (z : {x : {x : α // p x} // q' x}) :
    let eSub : {x : {x : α // p x} // q' x} ≃ {x : α // q x} :=
      (Equiv.subtypeEquivRight hq_iff).trans
        (Equiv.subtypeSubtypeEquivSubtype (p := p) (q := q) (fun {w} hw ↦ hqp w hw))
    eSub ((σ.firstReturn p).firstReturn q' z) = σ.firstReturn q (eSub z) := by
  intro eSub
  let z₁ : {x : {x : α // p x} // q x.1} := ⟨z.1, (hq_iff z.1).mp z.2⟩
  have hrt : (σ.firstReturn p).firstReturnTime q' z =
      (σ.firstReturn p).firstReturnTime (fun x ↦ q x.1) z₁ := by
    rw [Perm.firstReturnTime_eq_iff]
    exact ⟨(σ.firstReturn p).firstReturnTime_pos _ z₁,
      (hq_iff _).mpr ((σ.firstReturn p).pow_firstReturnTime_apply_prop _ z₁),
      fun t ht0 htl h ↦
        (σ.firstReturn p).not_prop_pow_apply_of_lt_firstReturnTime _ z₁ ht0 htl
          ((hq_iff _).mp h)⟩
  have h1 : ((σ.firstReturn p).firstReturn q' z).1 =
      ((σ.firstReturn p).firstReturn (fun x ↦ q x.1) z₁).1 := by
    rw [Perm.coe_firstReturn_apply, Perm.coe_firstReturn_apply, hrt]
  have hrot_tower := σ.permCongr_firstReturn_firstReturn_of_le (p := p) (q := q) hqp
  have h2 := congrArg (fun ρ : Perm {x : α // q x} ↦ (ρ (eSub z)).1) hrot_tower.symm
  rw [Equiv.permCongr_apply] at h2
  have hsymm : (Equiv.subtypeSubtypeEquivSubtype (p := p) (q := q)
      (fun {w} hw ↦ hqp w hw)).symm (eSub z) = z₁ := rfl
  rw [hsymm] at h2
  exact Subtype.ext ((congrArg Subtype.val h1).trans h2.symm)

private theorem diagramClass_deleteLoopBundle {n k : ℕ} (hn : 1 ≤ n) (P : PreDiagram n)
    (a b : Fin k ↪ P.D) (hab : ∀ r₁ r₂, a r₁ ≠ b r₂)
    (hrev : ∀ r, P.edgeRev (Sum.inr (a r)) = Sum.inr (b r))
    (hloop : ∀ r, P.rot.SameCycle (a r) (b r)) :
    diagramClass n (ChromaticDiagram.mk P) =
      (chromaticQ - 1) ^ k •
        diagramClass n (ChromaticDiagram.mk
          (P.restrictInnerDarts (keepMultiDart a b)
            (keepAugOf_keepMultiDart_edgeRev_iff P a b hrev))) := by
  induction k generalizing P with
  | zero =>
    rw [pow_zero, one_smul]
    have htrue : ∀ x : P.D, keepMultiDart a b x :=
      fun _ ↦ ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
    let P_res := P.restrictInnerDarts (keepMultiDart a b)
      (keepAugOf_keepMultiDart_edgeRev_iff P a b hrev)
    let eD : P_res.D ≃ P.D :=
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, htrue x⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    refine (diagramClass_eq_of_dartCircleEquiv (G₁ := P_res) (G₂ := P) hn eD
      (Equiv.refl P.circles) (fun z ↦ ?_) (fun y ↦ ?_)).symm
    · exact congrArg Subtype.val (P.rot.firstReturn_apply_of_apply (keepMultiDart a b)
        (htrue (P.rot z.1)))
    · have hmap : ∀ w : Fin (2 * n) ⊕ P_res.D,
          ((Equiv.refl (Fin (2 * n))).sumCongr eD) w = Sum.map id Subtype.val w := by
        rintro (_ | _) <;> rfl
      rw [hmap, hmap]
      exact restrictInnerEdgeRev_val P (keepMultiDart a b) _ y
  | succ k ih =>
    rw [diagramClass_loopInnerEdge P (a 0) (b 0) (hrev 0) (hloop 0)]
    let K₀ : P.D → Prop := fun x ↦ x ≠ a 0 ∧ x ≠ b 0
    let P' := P.deleteLoopInnerEdge (a 0) (b 0) (hrev 0)
    let a' : Fin k ↪ P'.D :=
      ⟨fun r ↦ ⟨a r.succ, fun h ↦ Fin.succ_ne_zero r (a.injective h), hab r.succ 0⟩,
       fun r₁ r₂ h ↦ Fin.succ_inj.mp (a.injective (congrArg Subtype.val h))⟩
    let b' : Fin k ↪ P'.D :=
      ⟨fun r ↦ ⟨b r.succ, (hab 0 r.succ).symm, fun h ↦ Fin.succ_ne_zero r (b.injective h)⟩,
       fun r₁ r₂ h ↦ Fin.succ_inj.mp (b.injective (congrArg Subtype.val h))⟩
    have hab' : ∀ r₁ r₂, a' r₁ ≠ b' r₂ := fun r₁ r₂ h ↦
      hab r₁.succ r₂.succ (congrArg Subtype.val h)
    have hrev' : ∀ r, P'.edgeRev (Sum.inr (a' r)) = Sum.inr (b' r) := fun r ↦ by
      apply embedSurviving_injective (d₁ := a 0) (d₂ := b 0)
      exact (P.embedSurviving_innerDeleteEdgeRev (a 0) (b 0) (hrev 0) (Sum.inr (a' r))).trans
        (hrev r.succ)
    have hloop' : ∀ r, P'.rot.SameCycle (a' r) (b' r) := fun r ↦
      (P.rot.sameCycle_firstReturn_iff K₀).mpr (hloop r.succ)
    rw [ih P' a' b' hab' hrev' hloop', smul_smul, ← pow_succ']
    congr 1
    have hle : keepMultiDart a b ≤ K₀ := fun x hx ↦ ⟨hx.1 0, hx.2 0⟩
    have hq_iff : ∀ x : P'.D, keepMultiDart a' b' x ↔ keepMultiDart a b x.1 :=
      fun x ↦ ⟨fun ⟨h1, h2⟩ ↦
          ⟨fun r ↦ Fin.cases x.2.1 (fun i h ↦ h1 i (Subtype.ext h)) r,
           fun r ↦ Fin.cases x.2.2 (fun i h ↦ h2 i (Subtype.ext h)) r⟩,
        fun ⟨h1, h2⟩ ↦
          ⟨fun r h ↦ h1 r.succ (congrArg Subtype.val h),
           fun r h ↦ h2 r.succ (congrArg Subtype.val h)⟩⟩
    let P'_res := P'.restrictInnerDarts (keepMultiDart a' b')
      (keepAugOf_keepMultiDart_edgeRev_iff P' a' b' hrev')
    let P_res := P.restrictInnerDarts (keepMultiDart a b)
      (keepAugOf_keepMultiDart_edgeRev_iff P a b hrev)
    let eSub : P'_res.D ≃ P_res.D :=
      (Equiv.subtypeEquivRight hq_iff).trans
        (Equiv.subtypeSubtypeEquivSubtype (p := K₀) (q := keepMultiDart a b)
          (fun {z} hz ↦ hle z hz))
    refine diagramClass_eq_of_dartCircleEquiv (G₁ := P'_res) (G₂ := P_res) hn eSub
      (Equiv.refl P.circles)
      (fun z ↦ @firstReturn_subtype_tower P.D _ P.rot K₀ (keepMultiDart a b) _ _ hle
        (keepMultiDart a' b') (instDecidableKeepMultiDart a' b') hq_iff z) (fun y ↦ ?_)
    have hinj : Function.Injective
        (Sum.map (@id (Fin (2 * n))) (Subtype.val : P_res.D → P.D)) :=
      Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
    apply hinj
    let val₁ : Fin (2 * n) ⊕ P'_res.D → Fin (2 * n) ⊕ P.D :=
      fun w ↦ embedSurviving (d₁ := a 0) (d₂ := b 0)
        (Sum.map id (Subtype.val : P'_res.D → P'.D) w)
    have hcomm : ∀ w : Fin (2 * n) ⊕ P'_res.D,
        Sum.map id (Subtype.val : P_res.D → P.D) (((Equiv.refl (Fin (2 * n))).sumCongr eSub) w) =
          val₁ w := by rintro (_ | _) <;> rfl
    have hv₁ : val₁ (P'_res.edgeRev y) = P.edgeRev (val₁ y) :=
      (congrArg (embedSurviving (d₁ := a 0) (d₂ := b 0))
        (restrictInnerEdgeRev_val P' (keepMultiDart a' b')
          (keepAugOf_keepMultiDart_edgeRev_iff P' a' b' hrev') y)).trans
        (P.embedSurviving_innerDeleteEdgeRev (a 0) (b 0) (hrev 0) _)
    have hv₂ := restrictInnerEdgeRev_val P (keepMultiDart a b)
      (keepAugOf_keepMultiDart_edgeRev_iff P a b hrev)
      (((Equiv.refl (Fin (2 * n))).sumCongr eSub) y)
    exact (hcomm (P'_res.edgeRev y)).trans
      (hv₁.trans ((congrArg P.edgeRev (hcomm y).symm).trans hv₂.symm))

/-- Planar pre-diagram obtained by deleting all `m + 1` edges of a parallel inner multi-edge
`(u, v)` (and clearing zero-valent isolated vertices). -/
@[expose] def PreDiagram.deleteMultiEdge {n m : ℕ} (G : PreDiagram n)
    (u v : Fin (m + 1) ↪ G.D)
    (hrev : ∀ r, G.edgeRev (Sum.inr (u r)) = Sum.inr (v r)) : PreDiagram n :=
  G.restrictInnerDarts (keepMultiDart u v) (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev)

theorem isPlanar_contractMultiEdge {n m : ℕ} (G : PreDiagram n) (u v : Fin (m + 1) ↪ G.D)
    (hrev : ∀ r, G.edgeRev (Sum.inr (u r)) = Sum.inr (v r)) :
    (augRibbonGraphAux n {x : G.D // keepMultiDart u v x}
      ((Equiv.swap (u 0) (v 0) * G.rot).firstReturn (keepMultiDart u v))
      (restrictInnerEdgeRev G (keepMultiDart u v)
        (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev))
      (isPerfectMatching_restrictInnerEdgeRev G (keepMultiDart u v)
        (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev))).eulerChar =
    2 * ((augRibbonGraphAux n {x : G.D // keepMultiDart u v x}
      ((Equiv.swap (u 0) (v 0) * G.rot).firstReturn (keepMultiDart u v))
      (restrictInnerEdgeRev G (keepMultiDart u v)
        (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev))
      (isPerfectMatching_restrictInnerEdgeRev G (keepMultiDart u v)
        (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev))).componentCount : ℤ) := by
  let G₀ := G.contractNonLoopInnerEdge (u 0) (v 0) (hrev 0)
  let K₀ : G.D → Prop := fun x ↦ x ≠ u 0 ∧ x ≠ v 0
  let K' : G₀.D → Prop := fun x ↦ keepMultiDart u v x.1
  have hK' : ∀ z : Fin (2 * n) ⊕ G₀.D, keepAugOf K' (G₀.edgeRev z) ↔ keepAugOf K' z := fun z ↦ by
    have he : embedSurviving (d₁ := u 0) (d₂ := v 0) (G₀.edgeRev z) =
        G.edgeRev (embedSurviving (d₁ := u 0) (d₂ := v 0) z) :=
      G.embedSurviving_innerDeleteEdgeRev (u 0) (v 0) (hrev 0) z
    have hiff : ∀ w : Fin (2 * n) ⊕ G₀.D,
        keepAugOf K' w ↔ keepAugOf (keepMultiDart u v) (embedSurviving w) := by
      rintro (_ | _) <;> rfl
    exact (hiff (G₀.edgeRev z)).trans
      ((he ▸ keepAugOf_keepMultiDart_edgeRev_iff G u v hrev (embedSurviving z)).trans
        (hiff z).symm)
  let P := G₀.restrictInnerDarts K' hK'
  have hle : keepMultiDart u v ≤ K₀ := fun x hx ↦ ⟨hx.1 0, hx.2 0⟩
  let eSub : P.D ≃ {x : G.D // keepMultiDart u v x} :=
    Equiv.subtypeSubtypeEquivSubtype (p := K₀) (q := keepMultiDart u v) (fun {x} hx ↦ hle x hx)
  let iso : P.augRibbonGraph.Iso
      (augRibbonGraphAux n {x : G.D // keepMultiDart u v x}
        ((Equiv.swap (u 0) (v 0) * G.rot).firstReturn (keepMultiDart u v))
        (restrictInnerEdgeRev G (keepMultiDart u v)
          (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev))
        (isPerfectMatching_restrictInnerEdgeRev G (keepMultiDart u v)
          (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev))) :=
    { dart := (Equiv.refl (Fin (2 * n))).sumCongr eSub
      map_rot := fun
        | Sum.inl _ => rfl
        | Sum.inr z => congrArg Sum.inr <|
          firstReturn_subtype_tower (Equiv.swap (u 0) (v 0) * G.rot) hle K' (fun _ ↦ Iff.rfl) z
      map_edgeRev := fun y ↦ by
        let y₀ : Fin (2 * n) ⊕ P.D := y
        have hinj : Function.Injective
            (Sum.map (@id (Fin (2 * n))) (Subtype.val : {x // keepMultiDart u v x} → G.D)) :=
          Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
        apply hinj
        let val₁ : Fin (2 * n) ⊕ P.D → Fin (2 * n) ⊕ G.D :=
          fun w ↦ embedSurviving (d₁ := u 0) (d₂ := v 0)
            (Sum.map id (Subtype.val : P.D → G₀.D) w)
        have hcomm : ∀ w : Fin (2 * n) ⊕ P.D,
            Sum.map id Subtype.val (((Equiv.refl (Fin (2 * n))).sumCongr eSub) w) = val₁ w := by
          rintro (_ | _) <;> rfl
        have hv₁ : val₁ (P.edgeRev y₀) = G.edgeRev (val₁ y₀) :=
          (congrArg (embedSurviving (d₁ := u 0) (d₂ := v 0))
            (restrictInnerEdgeRev_val G₀ K' hK' y₀)).trans
            (G.embedSurviving_innerDeleteEdgeRev (u 0) (v 0) (hrev 0) _)
        have hv₂ := restrictInnerEdgeRev_val G (keepMultiDart u v)
          (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev)
          (((Equiv.refl (Fin (2 * n))).sumCongr eSub) y₀)
        exact (hcomm (P.edgeRev y₀)).trans
          (hv₁.trans ((congrArg G.edgeRev (hcomm y₀).symm).trans hv₂.symm)) }
  exact ((isComponentPlanar_iff P.augRibbonGraph).mpr P.isPlanar).of_iso iso

/-- Planar pre-diagram obtained by contracting an `(m + 1)`-fold parallel inner multi-edge `(u, v)`
between two distinct active inner vertices (contracting `(u 0, v 0)` and deleting the remaining `m`
self-loops, clearing zero-valent isolated vertices). -/
@[expose] def PreDiagram.contractMultiEdge {n m : ℕ} (G : PreDiagram n)
    (u v : Fin (m + 1) ↪ G.D)
    (hrev : ∀ r, G.edgeRev (Sum.inr (u r)) = Sum.inr (v r)) : PreDiagram n where
  D := {x : G.D // keepMultiDart u v x}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := (Equiv.swap (u 0) (v 0) * G.rot).firstReturn (keepMultiDart u v)
  edgeRev := restrictInnerEdgeRev G (keepMultiDart u v)
    (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev)
  isPerfectMatching_edgeRev := isPerfectMatching_restrictInnerEdgeRev G (keepMultiDart u v)
    (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev)
  isolatedVertices := PEmpty
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := isPlanar_contractMultiEdge G u v hrev

private theorem firstReturn_swap_step_eq {α : Type} [Finite α] [DecidableEq α]
    (ρ : Perm α) {u₀ u₁ v₀ v₁ : α}
    (hu_ne : u₀ ≠ u₁) (hv_ne : v₀ ≠ v₁) (hnl : ¬ ρ.SameCycle u₀ v₀)
    (hu : ρ u₀ = u₁) (hv : ρ v₁ = v₀) :
    let K₀ : α → Prop := fun x ↦ x ≠ u₀ ∧ x ≠ v₀
    let Q₀ : {x : α // K₀ x} → Prop := fun x ↦ x.1 ≠ u₁ ∧ x.1 ≠ v₁
    have hu₁_K₀ : K₀ u₁ := ⟨hu_ne.symm, fun h ↦ hnl ⟨1, hu.trans h⟩⟩
    have hv₁_K₀ : K₀ v₁ := ⟨fun h ↦ hnl ⟨1, h ▸ hv⟩, hv_ne.symm⟩
    ((Equiv.swap u₀ v₀ * ρ).firstReturn K₀).firstReturn Q₀ =
      (Equiv.swap (⟨u₁, hu₁_K₀⟩ : {x : α // K₀ x}) ⟨v₁, hv₁_K₀⟩ *
        ρ.firstReturn K₀).firstReturn Q₀ := by
  intro K₀ Q₀ hu₁_K₀ hv₁_K₀
  have hsc_u₁ : ρ.SameCycle u₀ u₁ := ⟨1, hu⟩
  have hsc_v₁ : ρ.SameCycle v₁ v₀ := ⟨1, hv⟩
  have hu₁_ne_v₁ : u₁ ≠ v₁ := fun h ↦ hnl (hsc_u₁.trans (h ▸ hsc_v₁))
  have hd_ne_u₀ : ρ v₀ ≠ u₀ := fun h ↦ hnl ( Perm.SameCycle.symm ⟨1, h⟩ )
  have hd_ne_u₁ : ρ v₀ ≠ u₁ := fun h ↦ hnl (hsc_u₁.trans (Perm.SameCycle.symm ⟨1, h⟩))
  have hd_ne_v₀ : ρ v₀ ≠ v₀ := fun h ↦ hv_ne (ρ.injective (h.trans hv.symm))
  have hd_K₀ : K₀ (ρ v₀) := ⟨hd_ne_u₀, hd_ne_v₀⟩
  let u₁' : {x : α // K₀ x} := ⟨u₁, hu₁_K₀⟩
  let v₁' : {x : α // K₀ x} := ⟨v₁, hv₁_K₀⟩
  let d' : {x : α // K₀ x} := ⟨ρ v₀, hd_K₀⟩
  let a : α := ρ⁻¹ u₀
  have hρa : ρ a = u₀ := ρ.apply_symm_apply u₀
  have ha_ne_u₀ : a ≠ u₀ := fun h ↦ hu_ne ((h ▸ hρa).symm.trans hu)
  have ha_ne_v₀ : a ≠ v₀ := fun h ↦ hnl (Perm.SameCycle.symm ⟨1, h ▸ hρa⟩)
  let a' : {x : α // K₀ x} := ⟨a, ha_ne_u₀, ha_ne_v₀⟩
  let σ₀ : Perm α := Equiv.swap u₀ v₀ * ρ
  let τ : Perm {x : α // K₀ x} := σ₀.firstReturn K₀
  let ρ₁ : Perm {x : α // K₀ x} := ρ.firstReturn K₀
  let μ : Perm {x : α // K₀ x} := Equiv.swap u₁' v₁' * ρ₁
  have hρ₁_a : ρ₁ a' = u₁' := Subtype.ext <| by
    have hs2 : (ρ ^ 2) a = u₁ := by rw [pow_two, Perm.mul_apply, hρa, hu]
    rw [Perm.coe_firstReturn_apply, (ρ.firstReturnTime_eq_iff K₀ a').mpr
      ⟨by omega, hs2.symm ▸ hu₁_K₀, fun k hk0 hk2 ↦ by
        obtain rfl : k = 1 := by omega
        rw [pow_one, hρa]; exact fun hc ↦ hc.1 rfl⟩, hs2]
  have hρ₁_v₁ : ρ₁ v₁' = d' := Subtype.ext <| by
    have hs2 : (ρ ^ 2) v₁ = ρ v₀ := by rw [pow_two, Perm.mul_apply, hv]
    rw [Perm.coe_firstReturn_apply, (ρ.firstReturnTime_eq_iff K₀ v₁').mpr
      ⟨by omega, hs2.symm ▸ hd_K₀, fun k hk0 hk2 ↦ by
        obtain rfl : k = 1 := by omega
        rw [pow_one, hv]; exact fun hc ↦ hc.2 rfl⟩, hs2]
  have hρ₁_other : ∀ w : {x : α // K₀ x}, w ≠ a' → w ≠ v₁' → (ρ₁ w).1 = ρ w.1 := fun w hwa hwv ↦ by
    have hrw : K₀ (ρ w.1) :=
      ⟨fun h ↦ hwa (Subtype.ext (ρ.injective (h.trans hρa.symm))),
       fun h ↦ hwv (Subtype.ext (ρ.injective (h.trans hv.symm)))⟩
    exact congrArg Subtype.val (ρ.firstReturn_apply_of_apply K₀ hrw)
  have hτ_a : τ a' = d' := Subtype.ext <| by
    have hs1 : σ₀ a = v₀ := by
      dsimp only [σ₀]; rw [Perm.mul_apply, hρa, Equiv.swap_apply_left]
    have hs2 : (σ₀ ^ 2) a = ρ v₀ := by
      rw [pow_two, Perm.mul_apply, hs1]
      dsimp only [σ₀]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hd_ne_u₀ hd_ne_v₀]
    rw [Perm.coe_firstReturn_apply, (σ₀.firstReturnTime_eq_iff K₀ a').mpr
      ⟨by omega, hs2.symm ▸ hd_K₀, fun k hk0 hk2 ↦ by
        obtain rfl : k = 1 := by omega
        rw [pow_one, hs1]; exact fun hc ↦ hc.2 rfl⟩, hs2]
  have hτ_v₁ : τ v₁' = u₁' := Subtype.ext <| by
    have hs1 : σ₀ v₁ = u₀ := by
      dsimp only [σ₀]; rw [Perm.mul_apply, hv, Equiv.swap_apply_right]
    have hs2 : (σ₀ ^ 2) v₁ = u₁ := by
      rw [pow_two, Perm.mul_apply, hs1]
      dsimp only [σ₀]; rw [Perm.mul_apply, hu, Equiv.swap_apply_of_ne_of_ne hu₁_K₀.1 hu₁_K₀.2]
    rw [Perm.coe_firstReturn_apply, (σ₀.firstReturnTime_eq_iff K₀ v₁').mpr
      ⟨by omega, hs2.symm ▸ hu₁_K₀, fun k hk0 hk2 ↦ by
        obtain rfl : k = 1 := by omega
        rw [pow_one, hs1]; exact fun hc ↦ hc.1 rfl⟩, hs2]
  have hτ_other : ∀ w : {x : α // K₀ x}, w ≠ a' → w ≠ v₁' → τ w = ρ₁ w := fun w hwa hwv ↦ by
    have hrw : K₀ (ρ w.1) :=
      ⟨fun h ↦ hwa (Subtype.ext (ρ.injective (h.trans hρa.symm))),
       fun h ↦ hwv (Subtype.ext (ρ.injective (h.trans hv.symm)))⟩
    have hs1 : σ₀ w.1 = ρ w.1 := by
      dsimp only [σ₀]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrw.1 hrw.2]
    exact Subtype.ext ((congrArg Subtype.val
      (σ₀.firstReturn_apply_of_apply K₀ (hs1.symm ▸ hrw))).trans
      (hs1.trans (hρ₁_other w hwa hwv).symm))
  have hfr_eq : ∀ (π₀ : Perm {x // K₀ x}) (z : {w // Q₀ w}) (r : ℕ)
      (_hr0 : 0 < r) (hQ : Q₀ ((π₀ ^ r) z.1))
      (_hmin : ∀ k, 0 < k → k < r → ¬ Q₀ ((π₀ ^ k) z.1)),
      π₀.firstReturn Q₀ z = ⟨(π₀ ^ r) z.1, hQ⟩ := fun π₀ z r hr0 hQ hmin ↦
    Subtype.ext <| by
      rw [Perm.coe_firstReturn_apply, (π₀.firstReturnTime_eq_iff Q₀ z).mpr ⟨hr0, hQ, hmin⟩]
  have hu₁'_ne_v₁' : u₁' ≠ v₁' := Subtype.ext_iff.not.mpr hu₁_ne_v₁
  ext z
  by_cases hza : z.1 = a'
  · have ha_ne_u₁ : a' ≠ u₁' := hza ▸ fun h ↦ z.2.1 (congrArg Subtype.val h)
    have hμ_a : μ a' = v₁' := by dsimp only [μ]; rw [Perm.mul_apply, hρ₁_a, Equiv.swap_apply_left]
    by_cases hdv : d' = v₁'
    · have hru₁_ne_u₁ : ρ₁ u₁' ≠ u₁' := fun h ↦ ha_ne_u₁ (ρ₁.injective (hρ₁_a.trans h.symm))
      have hru₁_ne_v₁ : ρ₁ u₁' ≠ v₁' := fun h ↦ by
        have hsc := (ρ.sameCycle_firstReturn_iff K₀).mp ⟨1, h⟩
        exact hnl (hsc_u₁.trans (hsc.trans hsc_v₁))
      have hQ_ru₁ : Q₀ (ρ₁ u₁') :=
        ⟨fun h ↦ hru₁_ne_u₁ (Subtype.ext h), fun h ↦ hru₁_ne_v₁ (Subtype.ext h)⟩
      have hτ_u₁ : τ u₁' = ρ₁ u₁' := hτ_other u₁' ha_ne_u₁.symm hu₁'_ne_v₁'
      have hμ_v₁ : μ v₁' = u₁' := by
        dsimp only [μ]; rw [Perm.mul_apply, hρ₁_v₁, hdv, Equiv.swap_apply_right]
      have hμ_u₁ : μ u₁' = ρ₁ u₁' := by
        dsimp only [μ]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hru₁_ne_u₁ hru₁_ne_v₁]
      have hτ3 : (τ ^ 3) z.1 = ρ₁ u₁' := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one, Perm.mul_apply,
          Perm.mul_apply, hza, hτ_a, hdv, hτ_v₁, hτ_u₁]
      have hμ3 : (μ ^ 3) z.1 = ρ₁ u₁' := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one, Perm.mul_apply,
          Perm.mul_apply, hza, hμ_a, hμ_v₁, hμ_u₁]
      have hl := hfr_eq τ z 3 (by omega) (hτ3.symm ▸ hQ_ru₁) fun k hk0 hk3 ↦ by
        obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
        · rw [pow_one, hza, hτ_a, hdv]; exact fun hc ↦ hc.2 rfl
        · rw [pow_two, Perm.mul_apply, hza, hτ_a, hdv, hτ_v₁]; exact fun hc ↦ hc.1 rfl
      have hr := hfr_eq μ z 3 (by omega) (hμ3.symm ▸ hQ_ru₁) fun k hk0 hk3 ↦ by
        obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
        · rw [pow_one, hza, hμ_a]; exact fun hc ↦ hc.2 rfl
        · rw [pow_two, Perm.mul_apply, hza, hμ_a, hμ_v₁]; exact fun hc ↦ hc.1 rfl
      rw [hl, hr]; exact congrArg Subtype.val (hτ3.trans hμ3.symm)
    · have hQ_d : Q₀ d' := ⟨hd_ne_u₁, fun h ↦ hdv (Subtype.ext h)⟩
      have hμ_v₁ : μ v₁' = d' := by
        dsimp only [μ]; rw [Perm.mul_apply, hρ₁_v₁, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hd_ne_u₁ (congrArg Subtype.val h)) hdv]
      have hτ1 : (τ ^ 1) z.1 = d' := by rw [pow_one, hza, hτ_a]
      have hμ2 : (μ ^ 2) z.1 = d' := by rw [pow_two, Perm.mul_apply, hza, hμ_a, hμ_v₁]
      have hl := hfr_eq τ z 1 (by omega) (hτ1.symm ▸ hQ_d) (fun _ hk0 hk1 ↦ by omega)
      have hr := hfr_eq μ z 2 (by omega) (hμ2.symm ▸ hQ_d) fun k hk0 hk2 ↦ by
        obtain rfl : k = 1 := by omega
        rw [pow_one, hza, hμ_a]; exact fun hc ↦ hc.2 rfl
      rw [hl, hr]; exact congrArg Subtype.val (hτ1.trans hμ2.symm)
  · have hzv : z.1 ≠ v₁' := fun h ↦ z.2.2 (congrArg Subtype.val h)
    have hτ_z : τ z.1 = ρ₁ z.1 := hτ_other z.1 hza hzv
    have hrz_ne_u₁ : ρ₁ z.1 ≠ u₁' := fun h ↦ hza (ρ₁.injective (h.trans hρ₁_a.symm))
    by_cases hzc : ρ₁ z.1 = v₁'
    · have hdv : d' ≠ v₁' := fun h ↦ hzv (ρ₁.injective (hzc.trans (h.symm.trans hρ₁_v₁.symm)))
      have hQ_d : Q₀ d' := ⟨hd_ne_u₁, fun h ↦ hdv (Subtype.ext h)⟩
      have hμ_z : μ z.1 = u₁' := by dsimp only [μ]; rw [Perm.mul_apply, hzc, Equiv.swap_apply_right]
      by_cases hau : a' = u₁'
      · have hρ₁_u₁ : ρ₁ u₁' = u₁' := hau ▸ hρ₁_a
        have hμ_u₁ : μ u₁' = v₁' := by
          dsimp only [μ]; rw [Perm.mul_apply, hρ₁_u₁, Equiv.swap_apply_left]
        have hμ_v₁ : μ v₁' = d' := by
          dsimp only [μ]; rw [Perm.mul_apply, hρ₁_v₁, Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ hd_ne_u₁ (congrArg Subtype.val h)) hdv]
        have hτ3 : (τ ^ 3) z.1 = d' := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one, Perm.mul_apply,
            Perm.mul_apply, hτ_z, hzc, hτ_v₁, ← hau, hτ_a]
        have hμ3 : (μ ^ 3) z.1 = d' := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one, Perm.mul_apply,
            Perm.mul_apply, hμ_z, hμ_u₁, hμ_v₁]
        have hl := hfr_eq τ z 3 (by omega) (hτ3.symm ▸ hQ_d) fun k hk0 hk3 ↦ by
          obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
          · rw [pow_one, hτ_z, hzc]; exact fun hc ↦ hc.2 rfl
          · rw [pow_two, Perm.mul_apply, hτ_z, hzc, hτ_v₁]; exact fun hc ↦ hc.1 rfl
        have hr := hfr_eq μ z 3 (by omega) (hμ3.symm ▸ hQ_d) fun k hk0 hk3 ↦ by
          obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
          · rw [pow_one, hμ_z]; exact fun hc ↦ hc.1 rfl
          · rw [pow_two, Perm.mul_apply, hμ_z, hμ_u₁]; exact fun hc ↦ hc.2 rfl
        rw [hl, hr]; exact congrArg Subtype.val (hτ3.trans hμ3.symm)
      · have hru₁_ne_u₁ : ρ₁ u₁' ≠ u₁' := fun h ↦ hau (ρ₁.injective (hρ₁_a.trans h.symm))
        have hru₁_ne_v₁ : ρ₁ u₁' ≠ v₁' := fun h ↦ by
          have hsc := (ρ.sameCycle_firstReturn_iff K₀).mp ⟨1, h⟩
          exact hnl (hsc_u₁.trans (hsc.trans hsc_v₁))
        have hQ_ru₁ : Q₀ (ρ₁ u₁') :=
          ⟨fun h ↦ hru₁_ne_u₁ (Subtype.ext h), fun h ↦ hru₁_ne_v₁ (Subtype.ext h)⟩
        have hτ_u₁ : τ u₁' = ρ₁ u₁' := hτ_other u₁' (Ne.symm hau) hu₁'_ne_v₁'
        have hμ_u₁ : μ u₁' = ρ₁ u₁' := by
          dsimp only [μ]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hru₁_ne_u₁ hru₁_ne_v₁]
        have hτ3 : (τ ^ 3) z.1 = ρ₁ u₁' := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one, Perm.mul_apply,
            Perm.mul_apply, hτ_z, hzc, hτ_v₁, hτ_u₁]
        have hμ2 : (μ ^ 2) z.1 = ρ₁ u₁' := by rw [pow_two, Perm.mul_apply, hμ_z, hμ_u₁]
        have hl := hfr_eq τ z 3 (by omega) (hτ3.symm ▸ hQ_ru₁) fun k hk0 hk3 ↦ by
          obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
          · rw [pow_one, hτ_z, hzc]; exact fun hc ↦ hc.2 rfl
          · rw [pow_two, Perm.mul_apply, hτ_z, hzc, hτ_v₁]; exact fun hc ↦ hc.1 rfl
        have hr := hfr_eq μ z 2 (by omega) (hμ2.symm ▸ hQ_ru₁) fun k hk0 hk2 ↦ by
          obtain rfl : k = 1 := by omega
          rw [pow_one, hμ_z]; exact fun hc ↦ hc.1 rfl
        rw [hl, hr]; exact congrArg Subtype.val (hτ3.trans hμ2.symm)
    · have hQ_rz : Q₀ (ρ₁ z.1) :=
        ⟨fun h ↦ hrz_ne_u₁ (Subtype.ext h), fun h ↦ hzc (Subtype.ext h)⟩
      have hμ_z : μ z.1 = ρ₁ z.1 := by
        dsimp only [μ]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrz_ne_u₁ hzc]
      have hτ1 : (τ ^ 1) z.1 = ρ₁ z.1 :=
        (congrArg (fun f : Perm _ ↦ f z.1) (pow_one τ)).trans hτ_z
      have hμ1 : (μ ^ 1) z.1 = ρ₁ z.1 :=
        (congrArg (fun f : Perm _ ↦ f z.1) (pow_one μ)).trans hμ_z
      have hl := hfr_eq τ z 1 (by omega) (hτ1.symm ▸ hQ_rz) (by omega)
      have hr := hfr_eq μ z 1 (by omega) (hμ1.symm ▸ hQ_rz) (by omega)
      rw [hl, hr]; exact congrArg Subtype.val (hτ1.trans hμ1.symm)

/-- For `1 ≤ n`, any planar pre-diagram `G` containing an `(m + 1)`-fold parallel inner multi-edge
`(u, v)` between two distinct active inner vertices decomposes in `ChromaticAlgebra n` as a linear
combination of its multi-edge contraction and multi-edge deletion. -/
theorem diagramClass_multiEdge {n m : ℕ} (hn : 1 ≤ n) (G : PreDiagram n)
    (u v : Fin (m + 1) ↪ G.D)
    (huv : ∀ r₁ r₂, u r₁ ≠ v r₂)
    (hrev : ∀ r, G.edgeRev (Sum.inr (u r)) = Sum.inr (v r))
    (hrot_u : ∀ r : Fin m, G.rot (u r.castSucc) = u r.succ)
    (hrot_v : ∀ r : Fin m, G.rot (v r.succ) = v r.castSucc)
    (hnl : ¬ G.rot.SameCycle (u 0) (v 0)) :
    diagramClass n (ChromaticDiagram.mk G) =
      multiEdgeCoeff (m + 1) • diagramClass n (ChromaticDiagram.mk (G.contractMultiEdge u v hrev)) +
        (-1 : ChromaticField) ^ (m + 1) •
          diagramClass n (ChromaticDiagram.mk (G.deleteMultiEdge u v hrev)) := by
  induction m generalizing G with
  | zero =>
    have hneg1 := neg_one_smul ChromaticField
      (diagramClass n (ChromaticDiagram.mk (G.deleteMultiEdge u v hrev)))
    rw [multiEdgeCoeff_one, one_smul, pow_one, hneg1, ← sub_eq_add_neg]
    rw [diagramClass_nonLoopInnerEdge G (u 0) (v 0) (hrev 0) hnl]
    have hk_iff : ∀ x : G.D, (x ≠ u 0 ∧ x ≠ v 0) ↔ keepMultiDart u v x := fun x ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨fun r ↦ Fin.eq_zero r ▸ h1, fun r ↦ Fin.eq_zero r ▸ h2⟩,
       fun ⟨h1, h2⟩ ↦ ⟨h1 0, h2 0⟩⟩
    let eSub : {x : G.D // x ≠ u 0 ∧ x ≠ v 0} ≃ {x : G.D // keepMultiDart u v x} :=
      Equiv.subtypeEquivRight hk_iff
    have hedge_eq : ∀ y : Fin (2 * n) ⊕ {x : G.D // x ≠ u 0 ∧ x ≠ v 0},
        ((Equiv.refl (Fin (2 * n))).sumCongr eSub)
          (G.innerDeleteEdgeRev (u 0) (v 0) (hrev 0) y) =
        restrictInnerEdgeRev G (keepMultiDart u v)
          (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev)
          (((Equiv.refl (Fin (2 * n))).sumCongr eSub) y) := fun y ↦ by
      have hinj : Function.Injective
          (Sum.map (@id (Fin (2 * n))) (Subtype.val : {x // keepMultiDart u v x} → G.D)) :=
        Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
      apply hinj
      have hv : ∀ w : Fin (2 * n) ⊕ {x : G.D // x ≠ u 0 ∧ x ≠ v 0},
          Sum.map id Subtype.val (((Equiv.refl (Fin (2 * n))).sumCongr eSub) w) =
            embedSurviving (d₁ := u 0) (d₂ := v 0) w := by rintro (_ | _) <;> rfl
      rw [hv, G.embedSurviving_innerDeleteEdgeRev (u 0) (v 0) (hrev 0),
        restrictInnerEdgeRev_val G (keepMultiDart u v) _, hv]
    have hfr_eq : ∀ σ : Perm G.D, ∀ z : {x : G.D // x ≠ u 0 ∧ x ≠ v 0},
        eSub (σ.firstReturn (fun x ↦ x ≠ u 0 ∧ x ≠ v 0) z) =
          σ.firstReturn (keepMultiDart u v) (eSub z) := fun σ z ↦ Subtype.ext <| by
      have hrt : σ.firstReturnTime (fun x ↦ x ≠ u 0 ∧ x ≠ v 0) z =
          σ.firstReturnTime (keepMultiDart u v) (eSub z) := by
        rw [Perm.firstReturnTime_eq_iff]
        exact ⟨σ.firstReturnTime_pos _ (eSub z),
          (hk_iff _).mpr (σ.pow_firstReturnTime_apply_prop _ (eSub z)),
          fun t ht0 htl h ↦
            σ.not_prop_pow_apply_of_lt_firstReturnTime _ (eSub z) ht0 htl ((hk_iff _).mp h)⟩
      change (σ.firstReturn (fun x ↦ x ≠ u 0 ∧ x ≠ v 0) z).1 =
        (σ.firstReturn (keepMultiDart u v) (eSub z)).1
      rw [Perm.coe_firstReturn_apply, Perm.coe_firstReturn_apply, hrt]; rfl
    have hcon := diagramClass_eq_of_dartCircleEquiv
      (G₁ := G.contractNonLoopInnerEdge (u 0) (v 0) (hrev 0))
      (G₂ := G.contractMultiEdge u v hrev) hn eSub (Equiv.refl G.circles)
      (hfr_eq (Equiv.swap (u 0) (v 0) * G.rot)) hedge_eq
    have hdel := diagramClass_eq_of_dartCircleEquiv
      (G₁ := G.deleteNonLoopInnerEdge (u 0) (v 0) (hrev 0))
      (G₂ := G.deleteMultiEdge u v hrev) hn eSub (Equiv.refl G.circles)
      (hfr_eq G.rot) hedge_eq
    rw [hcon, hdel]
  | succ m ih =>
    rw [diagramClass_nonLoopInnerEdge G (u 0) (v 0) (hrev 0) hnl]
    let K₀ : G.D → Prop := fun x ↦ x ≠ u 0 ∧ x ≠ v 0
    let G_con := G.contractNonLoopInnerEdge (u 0) (v 0) (hrev 0)
    let G_del := G.deleteNonLoopInnerEdge (u 0) (v 0) (hrev 0)
    let u' : Fin (m + 1) ↪ {x : G.D // K₀ x} :=
      ⟨fun r ↦ ⟨u r.succ, fun h ↦ Fin.succ_ne_zero r (u.injective h), huv r.succ 0⟩,
       fun r₁ r₂ h ↦ Fin.succ_inj.mp (u.injective (congrArg Subtype.val h))⟩
    let v' : Fin (m + 1) ↪ {x : G.D // K₀ x} :=
      ⟨fun r ↦ ⟨v r.succ, (huv 0 r.succ).symm, fun h ↦ Fin.succ_ne_zero r (v.injective h)⟩,
       fun r₁ r₂ h ↦ Fin.succ_inj.mp (v.injective (congrArg Subtype.val h))⟩
    have huv' : ∀ r₁ r₂, u' r₁ ≠ v' r₂ := fun r₁ r₂ h ↦
      huv r₁.succ r₂.succ (congrArg Subtype.val h)
    have hrev_sub : ∀ r, G.innerDeleteEdgeRev (u 0) (v 0) (hrev 0) (Sum.inr (u' r)) =
        Sum.inr (v' r) := fun r ↦ by
      apply embedSurviving_injective (d₁ := u 0) (d₂ := v 0)
      exact (G.embedSurviving_innerDeleteEdgeRev (u 0) (v 0) (hrev 0) (Sum.inr (u' r))).trans
        (hrev r.succ)
    have hle : keepMultiDart u v ≤ K₀ := fun x hx ↦ ⟨hx.1 0, hx.2 0⟩
    have hq_iff : ∀ x : {w : G.D // K₀ w}, keepMultiDart u' v' x ↔ keepMultiDart u v x.1 :=
      fun x ↦ ⟨fun ⟨h1, h2⟩ ↦
          ⟨fun r ↦ Fin.cases x.2.1 (fun i h ↦ h1 i (Subtype.ext h)) r,
           fun r ↦ Fin.cases x.2.2 (fun i h ↦ h2 i (Subtype.ext h)) r⟩,
        fun ⟨h1, h2⟩ ↦
          ⟨fun r h ↦ h1 r.succ (congrArg Subtype.val h),
           fun r h ↦ h2 r.succ (congrArg Subtype.val h)⟩⟩
    let eSub : {x : {w : G.D // K₀ w} // keepMultiDart u' v' x} ≃
        {x : G.D // keepMultiDart u v x} :=
      (Equiv.subtypeEquivRight hq_iff).trans
        (Equiv.subtypeSubtypeEquivSubtype (p := K₀) (q := keepMultiDart u v)
          (fun {w} hw ↦ hle w hw))
    have hedge_sub : ∀ (y : Fin (2 * n) ⊕ {x : {w : G.D // K₀ w} // keepMultiDart u' v' x}),
        ((Equiv.refl (Fin (2 * n))).sumCongr eSub)
          (restrictInnerEdgeRev G_con (keepMultiDart u' v')
            (keepAugOf_keepMultiDart_edgeRev_iff G_con u' v' hrev_sub) y) =
        restrictInnerEdgeRev G (keepMultiDart u v)
          (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev)
          (((Equiv.refl (Fin (2 * n))).sumCongr eSub) y) := fun y ↦ by
      have hinj : Function.Injective
          (Sum.map (@id (Fin (2 * n))) (Subtype.val : {x // keepMultiDart u v x} → G.D)) :=
        Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
      apply hinj
      have hv : ∀ w : Fin (2 * n) ⊕ {x : {w : G.D // K₀ w} // keepMultiDart u' v' x},
          Sum.map id Subtype.val (((Equiv.refl (Fin (2 * n))).sumCongr eSub) w) =
            embedSurviving (d₁ := u 0) (d₂ := v 0) (Sum.map id Subtype.val w) := by
        rintro (_ | _) <;> rfl
      have hv₁ := (congrArg (embedSurviving (d₁ := u 0) (d₂ := v 0))
        (restrictInnerEdgeRev_val G_con (keepMultiDart u' v')
          (keepAugOf_keepMultiDart_edgeRev_iff G_con u' v' hrev_sub) y)).trans
        (G.embedSurviving_innerDeleteEdgeRev (u 0) (v 0) (hrev 0) (Sum.map id Subtype.val y))
      have hv₂ := restrictInnerEdgeRev_val G (keepMultiDart u v)
        (keepAugOf_keepMultiDart_edgeRev_iff G u v hrev)
        (((Equiv.refl (Fin (2 * n))).sumCongr eSub) y)
      exact (hv _).trans (hv₁.trans ((congrArg G.edgeRev (hv y).symm).trans hv₂.symm))
    let σ₀ : Perm G.D := Equiv.swap (u 0) (v 0) * G.rot
    have hσ₀_u : ∀ (k : ℕ) (hk : k ≤ m + 1), (σ₀ ^ k) (u 0) = u ⟨k, by omega⟩ := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [pow_succ', Perm.mul_apply, ihk (by omega)]
        dsimp only [σ₀]
        have hstep := hrot_u ⟨k, by omega⟩
        change G.rot (u ⟨k, _⟩) = u ⟨k + 1, _⟩ at hstep
        rw [Perm.mul_apply, hstep, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ (by omega : k + 1 ≠ 0) (Fin.ext_iff.mp (u.injective h)))
          (huv ⟨k + 1, by omega⟩ 0)]
    have hsc_u' : ∀ (k : ℕ) (hk : k < m + 1), σ₀.SameCycle (u 1) (u ⟨k + 1, by omega⟩) :=
      fun k hk ↦ ⟨k, by
        have h1 := hσ₀_u (k + 1) (by omega)
        have h0 : σ₀ (u 0) = u 1 := hσ₀_u 1 (by omega)
        rwa [pow_succ, Perm.mul_apply, h0] at h1⟩
    have hsc_v' : ∀ (k : ℕ) (hk : k < m + 1), σ₀.SameCycle (v ⟨k + 1, by omega⟩) (v 1) := by
      intro k hk
      induction k with
      | zero => exact Perm.SameCycle.refl _ _
      | succ k ihk =>
        have hstep := hrot_v ⟨k + 1, by omega⟩
        change G.rot (v ⟨k + 2, _⟩) = v ⟨k + 1, _⟩ at hstep
        have hs1 : σ₀ (v ⟨k + 2, by omega⟩) = v ⟨k + 1, by omega⟩ := by
          dsimp only [σ₀]; rw [Perm.mul_apply, hstep,
            Equiv.swap_apply_of_ne_of_ne (huv 0 ⟨k + 1, by omega⟩).symm
              (fun h ↦ (by omega : k + 1 ≠ 0) (Fin.ext_iff.mp (v.injective h)))]
        exact Perm.SameCycle.trans ⟨(1 : ℤ), by simpa using hs1⟩ (ihk (by omega))
    have hsc_1 : σ₀.SameCycle (v 1) (u 1) := ⟨(2 : ℕ), by
      change (σ₀ ^ (2 : ℕ)) (v 1) = u 1
      rw [pow_two, Perm.mul_apply]
      have hv1 : σ₀ (v 1) = u 0 := by
        dsimp only [σ₀]
        have hs := hrot_v ⟨0, by omega⟩
        change G.rot (v 1) = v 0 at hs
        rw [Perm.mul_apply, hs, Equiv.swap_apply_right]
      rw [hv1]; exact hσ₀_u 1 (by omega)⟩
    have hloop_con : ∀ r : Fin (m + 1), G_con.rot.SameCycle (u' r) (v' r) := fun r ↦
      (σ₀.sameCycle_firstReturn_iff K₀).mpr
        ((hsc_u' r.val r.isLt).symm.trans (hsc_1.symm.trans (hsc_v' r.val r.isLt).symm))
    have hcon_cls : diagramClass n (ChromaticDiagram.mk G_con) =
        (chromaticQ - 1) ^ (m + 1) •
          diagramClass n (ChromaticDiagram.mk (G.contractMultiEdge u v hrev)) := by
      rw [diagramClass_deleteLoopBundle hn G_con u' v' huv' hrev_sub hloop_con]
      congr 1
      exact diagramClass_eq_of_dartCircleEquiv
        (G₁ := @PreDiagram.restrictInnerDarts n G_con (keepMultiDart u' v')
          (instDecidableKeepMultiDart u' v') _)
        (G₂ := G.contractMultiEdge u v hrev) hn eSub (Equiv.refl G.circles)
        (fun z ↦ firstReturn_subtype_tower σ₀ hle _ hq_iff z) hedge_sub
    have hrot_u' : ∀ r : Fin m, G_del.rot (u' r.castSucc) = u' r.succ := fun r ↦ Subtype.ext <| by
      have hs := hrot_u r.succ
      have hcast : r.succ.castSucc = r.castSucc.succ := rfl
      rw [hcast] at hs
      exact (congrArg Subtype.val
        (G.rot.firstReturn_apply_of_apply K₀ (x := u' r.castSucc) (hs.symm ▸ (u' r.succ).2))).trans
        hs
    have hrot_v' : ∀ r : Fin m, G_del.rot (v' r.succ) = v' r.castSucc := fun r ↦ Subtype.ext <| by
      have hs := hrot_v r.succ
      have hcast : r.succ.castSucc = r.castSucc.succ := rfl
      rw [hcast] at hs
      exact (congrArg Subtype.val
        (G.rot.firstReturn_apply_of_apply K₀ (x := v' r.succ) (hs.symm ▸ (v' r.castSucc).2))).trans
        hs
    have hnl' : ¬ G_del.rot.SameCycle (u' 0) (v' 0) := fun hsc ↦ by
      have hscG := (G.rot.sameCycle_firstReturn_iff K₀).mp hsc
      have hu01 : G.rot.SameCycle (u 0) (u 1) := ⟨1, hrot_u ⟨0, by omega⟩⟩
      have hv10 : G.rot.SameCycle (v 1) (v 0) := ⟨1, hrot_v ⟨0, by omega⟩⟩
      exact hnl (hu01.trans (hscG.trans hv10))
    have hdel_ih := ih G_del u' v' huv' hrev_sub hrot_u' hrot_v' hnl'
    have hdel_del_eq : diagramClass n (ChromaticDiagram.mk (G_del.deleteMultiEdge u' v' hrev_sub)) =
        diagramClass n (ChromaticDiagram.mk (G.deleteMultiEdge u v hrev)) :=
      diagramClass_eq_of_dartCircleEquiv
        (G₁ := G_del.deleteMultiEdge u' v' hrev_sub)
        (G₂ := G.deleteMultiEdge u v hrev) hn eSub (Equiv.refl G.circles)
        (fun z ↦ firstReturn_subtype_tower G.rot hle _ hq_iff z) hedge_sub
    have hdel_con_eq :
        diagramClass n (ChromaticDiagram.mk (G_del.contractMultiEdge u' v' hrev_sub)) =
          diagramClass n (ChromaticDiagram.mk (G.contractMultiEdge u v hrev)) := by
      let Q₀ : {w : G.D // K₀ w} → Prop := fun x ↦ x.1 ≠ u 1 ∧ x.1 ≠ v 1
      have hstep := firstReturn_swap_step_eq G.rot
        (fun h ↦ Fin.zero_ne_one (u.injective h))
        (fun h ↦ Fin.zero_ne_one (v.injective h))
        hnl (hrot_u ⟨0, by omega⟩) (hrot_v ⟨0, by omega⟩)
      have hle_Q₀ : keepMultiDart u' v' ≤ Q₀ := fun x hx ↦
        ⟨fun h ↦ hx.1 0 (Subtype.ext h), fun h ↦ hx.2 0 (Subtype.ext h)⟩
      let μ : Perm {w : G.D // K₀ w} := Equiv.swap (u' 0) (v' 0) * G.rot.firstReturn K₀
      let τ : Perm {w : G.D // K₀ w} := σ₀.firstReturn K₀
      have hμ_tower := μ.permCongr_firstReturn_firstReturn_of_le (p := Q₀)
        (q := keepMultiDart u' v') hle_Q₀
      have hτ_tower := τ.permCongr_firstReturn_firstReturn_of_le (p := Q₀)
        (q := keepMultiDart u' v') hle_Q₀
      have hμτ : μ.firstReturn (keepMultiDart u' v') = τ.firstReturn (keepMultiDart u' v') := by
        rw [← hμ_tower, ← hτ_tower]
        exact congrArg (fun π₀ : Perm {x // Q₀ x} ↦
          (Equiv.subtypeSubtypeEquivSubtype (p := Q₀) (q := keepMultiDart u' v')
            (fun {w} hw ↦ hle_Q₀ w hw)).permCongr
            (π₀.firstReturn (fun x ↦ keepMultiDart u' v' x.1))) hstep.symm
      refine diagramClass_eq_of_dartCircleEquiv
        (G₁ := G_del.contractMultiEdge u' v' hrev_sub)
        (G₂ := G.contractMultiEdge u v hrev) hn eSub (Equiv.refl G.circles)
        (fun z ↦ ?_) hedge_sub
      have hz_eq : μ.firstReturn (keepMultiDart u' v') z =
          τ.firstReturn (keepMultiDart u' v') z :=
        congrArg (fun ρ : Perm _ ↦ ρ z) hμτ
      exact (congrArg eSub hz_eq).trans (firstReturn_subtype_tower σ₀ hle _ hq_iff z)
    have hsub_c := (sub_smul ((chromaticQ - 1) ^ (m + 1)) (multiEdgeCoeff (m + 1))
      (diagramClass n (ChromaticDiagram.mk (G.contractMultiEdge u v hrev)))).symm
    have hneg_d := neg_smul ((-1 : ChromaticField) ^ (m + 1))
      (diagramClass n (ChromaticDiagram.mk (G.deleteMultiEdge u v hrev)))
    rw [hcon_cls, hdel_ih, hdel_con_eq, hdel_del_eq, sub_add_eq_sub_sub, hsub_c,
      ← multiEdgeCoeff_succ (m + 1), pow_succ' (-1 : ChromaticField) (m + 1), neg_one_mul,
      hneg_d, ← sub_eq_add_neg]

/-- Solved form of `diagramClass_multiEdge` expressing `[G.deleteMultiEdge u v hrev]` as a linear
combination of `[G]` and `[G.contractMultiEdge u v hrev]`. -/
theorem diagramClass_deleteMultiEdge {n m : ℕ} (hn : 1 ≤ n) (G : PreDiagram n)
    (u v : Fin (m + 1) ↪ G.D)
    (huv : ∀ r₁ r₂, u r₁ ≠ v r₂)
    (hrev : ∀ r, G.edgeRev (Sum.inr (u r)) = Sum.inr (v r))
    (hrot_u : ∀ r : Fin m, G.rot (u r.castSucc) = u r.succ)
    (hrot_v : ∀ r : Fin m, G.rot (v r.succ) = v r.castSucc)
    (hnl : ¬ G.rot.SameCycle (u 0) (v 0)) :
    diagramClass n (ChromaticDiagram.mk (G.deleteMultiEdge u v hrev)) =
      (-1 : ChromaticField) ^ (m + 1) •
        (diagramClass n (ChromaticDiagram.mk G) -
          multiEdgeCoeff (m + 1) •
            diagramClass n (ChromaticDiagram.mk (G.contractMultiEdge u v hrev))) := by
  have h1 := diagramClass_multiEdge hn G u v huv hrev hrot_u hrot_v hnl
  have hsq : (-1 : ChromaticField) ^ (m + 1) * (-1 : ChromaticField) ^ (m + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [h1, add_sub_cancel_left, smul_smul, hsq, one_smul]

end Papers.arxiv_2401_06095
