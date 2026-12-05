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

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Papers.arxiv_2401_06095.FlowInvariant

/-!
# The Chromatic Basis $B_n$ and the Dimension Theorem ($\dim \mathcal{C}_n = R_{2n}$)

This module proves that the repaired basis carrier $B_n$ (`ChromaticBasisDiagram n`) spans the
$n$th-order chromatic algebra $\mathcal{C}_n$ over $\mathbb{C}((Q))$ for every $n \ge 1$, combines
spanning with `linearIndependent_basisElem` to establish **Proposition 3.6** (`chromaticBasis`),
and deduces **Theorem 1** (`finrank_chromaticAlgebra`: $\dim_{\mathbb{C}((Q))} \mathcal{C}_n =
R_{2n}$) together with the small-order dimension table (`finrank_chromaticAlgebra_small_orders`,
$1 \le n \le 11$), for Ethan Yi-Heng Liu, *On the Structure and Generators of the $n$th-order
Chromatic Algebra* (`arXiv:2401.06095v1`), proved under standard Lean axioms.

## Main declarations

* `diagramClass_mem_span_basisElem` and `top_le_span_basisElem`: for $n \ge 1$, every chromatic
  diagram class and every element of $\mathcal{C}_n$ lies in the $\mathbb{C}((Q))$-span of $B_n$.
* `chromaticBasis`: **Proposition 3.6**, exhibiting $B_n$ as a $\mathbb{C}((Q))$-linear basis of
  $\mathcal{C}_n$ for $n \ge 1$.
* `finrank_chromaticAlgebra` and `finrank_chromaticAlgebra_small_orders`: **Theorem 1**
  ($\dim_{\mathbb{C}((Q))} \mathcal{C}_n = R_{2n}$ for $n \ge 1$) and Figure 8 ($1 \le n \le 11$).
* `FendleyKrushkalRelStep`, `FendleyKrushkalAlgebra`, `fkDiagramClass`, `fkToChromaticAlgHom`,
  `subdividedVerticalIdentity1`, `fkDiagramClass_subdividedVerticalIdentity1_ne_one`, and
  `not_injective_fkToChromaticAlgHom_one`: Section 3.2 separation between $(1')$–$(3')$ and
  $(1)$–$(3)$.

## Source correspondence

* `arXiv:2401.06095v1`, Section 3.2: differences from Fendley and
  Krushkal's relations $(1')$–$(3')$.
* `arXiv:2401.06095v1`, Section 3.3, Proposition 3.6 (`chromaticBasis`).
* `arXiv:2401.06095v1`, Section 1 & Section 4, Theorem 1 (`\label{thm:dimension}`,
  `finrank_chromaticAlgebra`) and Figure 8 (`\label{fig:dimension}`,
  `finrank_chromaticAlgebra_small_orders`).

## Formalization Notes

* See `Papers/arxiv_2401_06095/ChromaticAlgebra.lean` and `Papers/arxiv_2401_06095/Riordan.lean`
  for the formal analyses of the literal `HasNoInnerEdges` definition in Section 3.3 and the
  1-indexed Riordan recurrence initial values in Section 4.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. Well-Founded Reduction of Diagrams to the Span of $B_n$ -/

private def reductionMeasure {n : ℕ} (G : PreDiagram n) : ℕ :=
  3 * (Finset.univ.filter G.IsInnerDart).card + Fintype.card G.D +
    Fintype.card G.isolatedVertices + Fintype.card G.circles

private lemma card_subtype_ne_pair {α : Type*} [Fintype α] [DecidableEq α] {d₁ d₂ : α}
    (hne : d₁ ≠ d₂) :
    Fintype.card {x : α // x ≠ d₁ ∧ x ≠ d₂} + 2 = Fintype.card α := by
  rw [Fintype.card_subtype]
  have hset : Finset.univ.filter (fun x : α ↦ x ≠ d₁ ∧ x ≠ d₂) =
      (Finset.univ.erase d₁).erase d₂ := by
    ext x
    simp [and_comm]
  have h2 : 2 ≤ Fintype.card α := by
    rw [← Finset.card_univ, ← Finset.card_pair hne]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ d₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ d₁), Finset.card_univ]
  omega

private lemma card_innerDart_delete_add_two_le {n : ℕ} (G : PreDiagram n) {d d' : G.D}
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') :
    (Finset.univ.filter (fun x : {x : G.D // x ≠ d ∧ x ≠ d'} ↦
      ∃ y, G.innerDeleteEdgeRev d d' hrev (Sum.inr x) = Sum.inr y)).card + 2 ≤
      (Finset.univ.filter G.IsInnerDart).card := by
  have hne : d ≠ d' := fun h ↦ G.edgeRev_ne_self (Sum.inr d) (h ▸ hrev)
  have hd : d ∈ Finset.univ.filter G.IsInnerDart :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, (G.isInnerDart_iff d).mpr ⟨d', hrev⟩⟩
  have hd' : d' ∈ Finset.univ.filter G.IsInnerDart :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d',
      (G.isInnerDart_iff d').mpr ⟨d, edgeRev_inr_symm G hrev⟩⟩
  let S := Finset.univ.filter (fun x : {x : G.D // x ≠ d ∧ x ≠ d'} ↦
    ∃ y, G.innerDeleteEdgeRev d d' hrev (Sum.inr x) = Sum.inr y)
  have hsub : S.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      ((Finset.univ.filter G.IsInnerDart).erase d).erase d' := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hx).2
    have hgy : G.edgeRev (Sum.inr x.1) = Sum.inr y.1 := by
      have he := G.embedSurviving_innerDeleteEdgeRev d d' hrev (Sum.inr x)
      rw [hy] at he
      exact he.symm
    exact Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, (G.isInnerDart_iff x.1).mpr ⟨y.1, hgy⟩⟩⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hd'⟩),
    Finset.card_erase_of_mem hd] at hle
  have hge2 : 2 ≤ (Finset.univ.filter G.IsInnerDart).card := by
    rw [← Finset.card_pair hne]
    refine Finset.card_le_card fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hd
    · exact Finset.mem_singleton.mp hz' ▸ hd'
  dsimp only [S] at hle
  omega

private lemma reductionMeasure_deleteLoopInnerEdge_lt {n : ℕ} (G : PreDiagram n) {d d' : G.D}
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') :
    reductionMeasure (G.deleteLoopInnerEdge d d' hrev) < reductionMeasure G := by
  have hne : d ≠ d' := fun h ↦ G.edgeRev_ne_self (Sum.inr d) (h ▸ hrev)
  have hin0 := card_innerDart_delete_add_two_le G hrev
  have hfc : (Finset.univ.filter (G.deleteLoopInnerEdge d d' hrev).IsInnerDart).card =
      (Finset.univ.filter (fun x : {x : G.D // x ≠ d ∧ x ≠ d'} ↦
        ∃ y, G.innerDeleteEdgeRev d d' hrev (Sum.inr x) = Sum.inr y)).card :=
    congrArg Finset.card (Finset.filter_congr fun x _ ↦
      (G.deleteLoopInnerEdge d d' hrev).isInnerDart_iff x)
  rw [← hfc] at hin0
  have hd := card_subtype_ne_pair hne
  have hiso : Fintype.card (G.deleteLoopInnerEdge d d' hrev).isolatedVertices ≤
      Fintype.card G.isolatedVertices + 1 := by
    change Fintype.card (G.isolatedVertices ⊕ {_u : Unit // G.rot d = d' ∧ G.rot d' = d}) ≤ _
    rw [Fintype.card_sum]
    have h1 : Fintype.card {_u : Unit // G.rot d = d' ∧ G.rot d' = d} ≤ Fintype.card Unit :=
      Fintype.card_subtype_le _
    rw [Fintype.card_unit] at h1
    omega
  dsimp only [reductionMeasure]
  change 3 * (Finset.univ.filter (G.deleteLoopInnerEdge d d' hrev).IsInnerDart).card +
      Fintype.card {x : G.D // x ≠ d ∧ x ≠ d'} +
      Fintype.card (G.deleteLoopInnerEdge d d' hrev).isolatedVertices +
      Fintype.card G.circles < _
  omega

private lemma reductionMeasure_contractNonLoopInnerEdge_lt {n : ℕ} (G : PreDiagram n) {d d' : G.D}
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') :
    reductionMeasure (G.contractNonLoopInnerEdge d d' hrev) < reductionMeasure G := by
  have hne : d ≠ d' := fun h ↦ G.edgeRev_ne_self (Sum.inr d) (h ▸ hrev)
  have hin0 := card_innerDart_delete_add_two_le G hrev
  have hfc : (Finset.univ.filter (G.contractNonLoopInnerEdge d d' hrev).IsInnerDart).card =
      (Finset.univ.filter (fun x : {x : G.D // x ≠ d ∧ x ≠ d'} ↦
        ∃ y, G.innerDeleteEdgeRev d d' hrev (Sum.inr x) = Sum.inr y)).card :=
    congrArg Finset.card (Finset.filter_congr fun x _ ↦
      (G.contractNonLoopInnerEdge d d' hrev).isInnerDart_iff x)
  rw [← hfc] at hin0
  have hd := card_subtype_ne_pair hne
  have hiso : Fintype.card (G.contractNonLoopInnerEdge d d' hrev).isolatedVertices ≤
      Fintype.card G.isolatedVertices + 1 := by
    change Fintype.card (G.isolatedVertices ⊕ {_u : Unit // G.rot d = d ∧ G.rot d' = d'}) ≤ _
    rw [Fintype.card_sum]
    have h1 : Fintype.card {_u : Unit // G.rot d = d ∧ G.rot d' = d'} ≤ Fintype.card Unit :=
      Fintype.card_subtype_le _
    rw [Fintype.card_unit] at h1
    omega
  dsimp only [reductionMeasure]
  change 3 * (Finset.univ.filter (G.contractNonLoopInnerEdge d d' hrev).IsInnerDart).card +
      Fintype.card {x : G.D // x ≠ d ∧ x ≠ d'} +
      Fintype.card (G.contractNonLoopInnerEdge d d' hrev).isolatedVertices +
      Fintype.card G.circles < _
  omega

private lemma reductionMeasure_deleteNonLoopInnerEdge_lt {n : ℕ} (G : PreDiagram n) {d d' : G.D}
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') :
    reductionMeasure (G.deleteNonLoopInnerEdge d d' hrev) < reductionMeasure G := by
  have hne : d ≠ d' := fun h ↦ G.edgeRev_ne_self (Sum.inr d) (h ▸ hrev)
  have hin0 := card_innerDart_delete_add_two_le G hrev
  have hfc : (Finset.univ.filter (G.deleteNonLoopInnerEdge d d' hrev).IsInnerDart).card =
      (Finset.univ.filter (fun x : {x : G.D // x ≠ d ∧ x ≠ d'} ↦
        ∃ y, G.innerDeleteEdgeRev d d' hrev (Sum.inr x) = Sum.inr y)).card :=
    congrArg Finset.card (Finset.filter_congr fun x _ ↦
      (G.deleteNonLoopInnerEdge d d' hrev).isInnerDart_iff x)
  rw [← hfc] at hin0
  have hd := card_subtype_ne_pair hne
  have hiso : Fintype.card (G.deleteNonLoopInnerEdge d d' hrev).isolatedVertices ≤
      Fintype.card G.isolatedVertices + 2 := by
    change Fintype.card
      (G.isolatedVertices ⊕ {b : Bool // if b then G.rot d = d else G.rot d' = d'}) ≤ _
    rw [Fintype.card_sum]
    have h2 : Fintype.card {b : Bool // if b then G.rot d = d else G.rot d' = d'} ≤
        Fintype.card Bool := Fintype.card_subtype_le _
    rw [Fintype.card_bool] at h2
    omega
  dsimp only [reductionMeasure]
  change 3 * (Finset.univ.filter (G.deleteNonLoopInnerEdge d d' hrev).IsInnerDart).card +
      Fintype.card {x : G.D // x ≠ d ∧ x ≠ d'} +
      Fintype.card (G.deleteNonLoopInnerEdge d d' hrev).isolatedVertices +
      Fintype.card G.circles < _
  omega

private def eraseIsolatedPreDiagram {n : ℕ} (G : PreDiagram n) (v₀ : G.isolatedVertices) :
    PreDiagram n where
  D := G.D
  fintypeD := G.fintypeD
  decidableEqD := G.decidableEqD
  rot := G.rot
  edgeRev := G.edgeRev
  isPerfectMatching_edgeRev := G.isPerfectMatching_edgeRev
  isolatedVertices := {v : G.isolatedVertices // v ≠ v₀}
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := G.isPlanar

private def eraseCirclePreDiagram {n : ℕ} (G : PreDiagram n) (c₀ : G.circles) :
    PreDiagram n where
  D := G.D
  fintypeD := G.fintypeD
  decidableEqD := G.decidableEqD
  rot := G.rot
  edgeRev := G.edgeRev
  isPerfectMatching_edgeRev := G.isPerfectMatching_edgeRev
  isolatedVertices := G.isolatedVertices
  fintypeIsolated := G.fintypeIsolated
  decidableEqIsolated := G.decidableEqIsolated
  circles := {c : G.circles // c ≠ c₀}
  fintypeCircles := inferInstance
  decidableEqCircles := inferInstance
  isPlanar := G.isPlanar

private def subtypeNeSumUnitEquiv {α : Type*} [DecidableEq α] (a₀ : α) :
    {a : α // a ≠ a₀} ⊕ Unit ≃ α where
  toFun
    | Sum.inl a => a.1
    | Sum.inr () => a₀
  invFun a := if h : a = a₀ then Sum.inr () else Sum.inl ⟨a, h⟩
  left_inv
    | Sum.inl ⟨a, ha⟩ => dite_eq_right_of_eq_false (eq_false ha)
    | Sum.inr () => dite_eq_left_of_eq_true (eq_true rfl)
  right_inv a := by
    dsimp only
    by_cases h : a = a₀
    · rw [dite_eq_left_of_eq_true (eq_true h)]; exact h.symm
    · rw [dite_eq_right_of_eq_false (eq_false h)]

/-- For `1 ≤ n`, the class of every chromatic diagram `D : ChromaticDiagram n` in
`ChromaticAlgebra n` belongs to the `ChromaticField`-linear span of `basisElem n`. -/
theorem diagramClass_mem_span_basisElem {n : ℕ} (hn : 1 ≤ n) (D : ChromaticDiagram n) :
    diagramClass n D ∈ Submodule.span ChromaticField (Set.range (basisElem n)) := by
  let S := Submodule.span ChromaticField (Set.range (basisElem n))
  suffices hmain : ∀ (m : ℕ) (G : PreDiagram n), reductionMeasure G = m →
      diagramClass n (ChromaticDiagram.mk G) ∈ S by
    induction D using ChromaticDiagram.ind with
    | h G => exact hmain (reductionMeasure G) G rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hm
    by_cases hin : ∃ d : G.D, G.IsInnerDart d
    · obtain ⟨d, hd⟩ := hin
      obtain ⟨d', hrev⟩ := (G.isInnerDart_iff d).mp hd
      by_cases hloop : G.rot.SameCycle d d'
      · rw [diagramClass_loopInnerEdge G d d' hrev hloop]
        exact S.smul_mem (chromaticQ - 1)
          (ih _ (hm ▸ reductionMeasure_deleteLoopInnerEdge_lt G hrev) _ rfl)
      · rw [diagramClass_nonLoopInnerEdge G d d' hrev hloop]
        exact S.sub_mem
          (ih _ (hm ▸ reductionMeasure_contractNonLoopInnerEdge_lt G hrev) _ rfl)
          (ih _ (hm ▸ reductionMeasure_deleteNonLoopInnerEdge_lt G hrev) _ rfl)
    · push Not at hin
      have hid : ∀ w : Fin (2 * n) ⊕ G.D,
          ((Equiv.refl (Fin (2 * n))).sumCongr (Equiv.refl G.D)) w = w := fun
        | Sum.inl _ | Sum.inr _ => rfl
      by_cases hiso : Nonempty G.isolatedVertices
      · obtain ⟨v₀⟩ := hiso
        let G' := eraseIsolatedPreDiagram G v₀
        let iso : G'.addIsolatedVertex.Iso G :=
          { dartEquiv := Equiv.refl G.D
            isolatedEquiv := subtypeNeSumUnitEquiv v₀
            circleEquiv := Equiv.refl G.circles
            map_rot := fun _ ↦ rfl
            map_edgeRev := fun x ↦ (hid (G.edgeRev x)).trans (congrArg G.edgeRev (hid x).symm) }
        have hlt : reductionMeasure G' < m := by
          rw [← hm]
          have hcard : Fintype.card {v : G.isolatedVertices // v ≠ v₀} + 1 =
              Fintype.card G.isolatedVertices := by
            have hc := Fintype.card_congr (subtypeNeSumUnitEquiv v₀)
            rwa [Fintype.card_sum, Fintype.card_unit] at hc
          have hfG : (Finset.univ.filter G.IsInnerDart).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ ↦ hin z)
          have hfG' : (Finset.univ.filter G'.IsInnerDart).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ ↦
              (G'.isInnerDart_iff z).not.mpr ((G.isInnerDart_iff z).not.mp (hin z)))
          dsimp only [reductionMeasure]
          rw [hfG, hfG']
          change 3 * 0 + Fintype.card G.D + Fintype.card {v : G.isolatedVertices // v ≠ v₀} +
            Fintype.card G.circles < _
          omega
        rw [← ChromaticDiagram.sound iso, ← ChromaticDiagram.addIsolatedVertex_mk,
          diagramClass_addIsolatedVertex hn]
        exact ih _ hlt G' rfl
      · have hiso_empty : IsEmpty G.isolatedVertices := not_nonempty_iff.mp hiso
        by_cases hcir : Nonempty G.circles
        · obtain ⟨c₀⟩ := hcir
          let G' := eraseCirclePreDiagram G c₀
          let iso : G'.addCircle.Iso G :=
            { dartEquiv := Equiv.refl G.D
              isolatedEquiv := Equiv.refl G.isolatedVertices
              circleEquiv := subtypeNeSumUnitEquiv c₀
              map_rot := fun _ ↦ rfl
              map_edgeRev := fun x ↦ (hid (G.edgeRev x)).trans (congrArg G.edgeRev (hid x).symm) }
          have hlt : reductionMeasure G' < m := by
            rw [← hm]
            have hcard : Fintype.card {c : G.circles // c ≠ c₀} + 1 =
                Fintype.card G.circles := by
              have hc := Fintype.card_congr (subtypeNeSumUnitEquiv c₀)
              rwa [Fintype.card_sum, Fintype.card_unit] at hc
            have hfG : (Finset.univ.filter G.IsInnerDart).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ ↦ hin z)
            have hfG' : (Finset.univ.filter G'.IsInnerDart).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ ↦
                (G'.isInnerDart_iff z).not.mpr ((G.isInnerDart_iff z).not.mp (hin z)))
            dsimp only [reductionMeasure]
            rw [hfG, hfG']
            change 3 * 0 + Fintype.card G.D + Fintype.card G.isolatedVertices +
              Fintype.card {c : G.circles // c ≠ c₀} < _
            omega
          rw [← ChromaticDiagram.sound iso, ← ChromaticDiagram.addCircle_mk,
            diagramClass_addCircle hn]
          exact S.smul_mem (chromaticQ - 1) (ih _ hlt G' rfl)
        · have hcir_empty : IsEmpty G.circles := not_nonempty_iff.mp hcir
          by_cases hlow : ∃ d : G.D, (G.rot.permOrbit d).card < 3
          · obtain ⟨d, hd_lt⟩ := hlow
            by_cases hr1 : G.rot d = d
            · rw [diagramClass_eq_zero_of_hasOneValentInnerVertex
                ((ChromaticDiagram.hasOneValentInnerVertex_mk G).mpr ⟨d, hr1⟩)]
              exact S.zero_mem
            · let d₁ : G.D := d
              let d₂ : G.D := G.rot d
              have hne : d₁ ≠ d₂ := Ne.symm hr1
              have hr₁ : G.rot d₁ = d₂ := rfl
              have hd₁_mem : d₁ ∈ G.rot.permOrbit d := G.rot.self_mem_permOrbit d
              have hd₂_mem : d₂ ∈ G.rot.permOrbit d :=
                (G.rot.mem_permOrbit).mpr ⟨1, by simp [d₂]⟩
              have horb_eq : G.rot.permOrbit d = {d₁, d₂} := by
                refine (Finset.eq_of_subset_of_card_le
                  (fun z hz ↦ ?_) (by rw [Finset.card_pair hne]; omega)).symm
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hd₁_mem
                · exact Finset.mem_singleton.mp hz' ▸ hd₂_mem
              have hr₂_mem : G.rot d₂ ∈ G.rot.permOrbit d :=
                (G.rot.apply_mem_permOrbit_iff d d₂).mpr hd₂_mem
              rw [horb_eq, Finset.mem_insert, Finset.mem_singleton] at hr₂_mem
              have hr₂ : G.rot d₂ = d₁ := hr₂_mem.resolve_right fun h ↦
                hne (G.rot.injective (hr₁.trans h.symm))
              have hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂ := fun h ↦
                hin d₁ ((G.isInnerDart_iff d₁).mpr ⟨d₂, h⟩)
              let G' := G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop
              have hno' : ∀ x : G'.D, ¬ G'.IsInnerDart x := fun x hx ↦ by
                obtain ⟨y, hy⟩ := (G'.isInnerDart_iff x).mp hx
                have he := G.embedSurviving_smoothEdgeRev d₁ d₂ hne hnloop (Sum.inr x)
                change G.smoothEdgeRev d₁ d₂ hne hnloop (Sum.inr x) = Sum.inr y at hy
                rw [hy] at he
                change Sum.inr y.1 = _ at he
                by_cases h1 : embedSurviving (d₁ := d₁) (d₂ := d₂) (Sum.inr x) =
                    G.edgeRev (Sum.inr d₁)
                · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at he
                  obtain ⟨k, hk⟩ := (G.not_isInnerDart_iff d₂).mp (hin d₂)
                  rw [hk] at he; cases he
                · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at he
                  by_cases h2 : embedSurviving (d₁ := d₁) (d₂ := d₂) (Sum.inr x) =
                      G.edgeRev (Sum.inr d₂)
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at he
                    obtain ⟨k, hk⟩ := (G.not_isInnerDart_iff d₁).mp (hin d₁)
                    rw [hk] at he; cases he
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at he
                    obtain ⟨k, hk⟩ := (G.not_isInnerDart_iff x.1).mp (hin x.1)
                    change Sum.inr y.1 = G.edgeRev (Sum.inr x.1) at he
                    rw [hk] at he; cases he
              have hfilt0 : (Finset.univ.filter G.IsInnerDart).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ ↦ hin z)
              have hfilt0' : (Finset.univ.filter G'.IsInnerDart).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ ↦ hno' z)
              have hd_card := card_subtype_ne_pair hne
              have hlt : reductionMeasure G' < m := by
                rw [← hm]
                dsimp only [reductionMeasure]
                rw [hfilt0, hfilt0']
                change 3 * 0 + Fintype.card {x : G.D // x ≠ d₁ ∧ x ≠ d₂} +
                    Fintype.card G.isolatedVertices + Fintype.card G.circles < _
                omega
              rw [diagramClass_smoothTwoValentEdge G d₁ d₂ hne hr₁ hr₂ hnloop]
              exact ih _ hlt G' rfl
          · push Not at hlow
            have hbasis : G.IsBasisPreDiagram :=
              (G.isBasisPreDiagram_iff).mpr ⟨hin, hiso_empty, hcir_empty, hlow⟩
            exact Submodule.subset_span
              ⟨⟨ChromaticDiagram.mk G, (ChromaticDiagram.isBasisDiagram_mk_iff G).mpr hbasis⟩, rfl⟩

/-- For `1 ≤ n`, the elements `basisElem n b` ($b \in B_n$) span `ChromaticAlgebra n` over
`ChromaticField`. -/
theorem top_le_span_basisElem {n : ℕ} (hn : 1 ≤ n) :
    ⊤ ≤ Submodule.span ChromaticField (Set.range (basisElem n)) := by
  intro z _
  obtain ⟨x, rfl⟩ := chromaticQuotientAlgHom_surjective n z
  have hx : x ∈ (⊤ : Submodule ChromaticField (FreeChromaticAlgebra n)) := trivial
  rw [← (freeChromaticBasis n).span_eq] at hx
  refine Submodule.span_induction
    (fun y hy ↦ ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  obtain ⟨D, rfl⟩ := hy
  rw [freeChromaticBasis_apply, ← diagramClass_apply]
  exact diagramClass_mem_span_basisElem hn D

/-! ### 2. Chromatic Basis, Dimension Formula, and Small-Order Table -/

/-- For every positive integer `n ≥ 1`, the repaired chromatic basis $B_n$ (`ChromaticBasisDiagram
n`) forms a $\mathbb{C}((Q))$-linear basis of the $n$th-order chromatic algebra $\mathcal{C}_n$. -/
noncomputable def chromaticBasis {n : ℕ} (hn : 1 ≤ n) :
    Module.Basis (ChromaticBasisDiagram n) ChromaticField (ChromaticAlgebra n) :=
  Module.Basis.mk (linearIndependent_basisElem n) (top_le_span_basisElem hn)

@[simp]
theorem chromaticBasis_apply {n : ℕ} (hn : 1 ≤ n) (b : ChromaticBasisDiagram n) :
    chromaticBasis hn b = basisElem n b :=
  Module.Basis.mk_apply (linearIndependent_basisElem n) (top_le_span_basisElem hn) b

/-- For every `1 ≤ n`, `ChromaticAlgebra n` is finite-dimensional over `ChromaticField`. -/
theorem moduleFinite_chromaticAlgebra_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Module.Finite ChromaticField (ChromaticAlgebra n) :=
  Module.Finite.of_basis (chromaticBasis hn)

/-- For every positive integer $n \ge 1$, the dimension of the $n$th-order chromatic algebra
$\mathcal{C}_n$ over $\mathbb{C}((Q))$ equals the $(2n)$th Riordan number $R_{2n}$. -/
theorem finrank_chromaticAlgebra {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ChromaticField (ChromaticAlgebra n) = Nat.riordan (2 * n) :=
  (Module.finrank_eq_card_basis (chromaticBasis hn)).trans (card_chromaticBasisDiagram n)

/-- Exact dimensions of the small-order chromatic algebras $\mathcal{C}_n$ over $\mathbb{C}((Q))$
for $1 \le n \le 11$. -/
theorem finrank_chromaticAlgebra_small_orders :
    Module.finrank ChromaticField (ChromaticAlgebra 1) = 1 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 2) = 3 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 3) = 15 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 4) = 91 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 5) = 603 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 6) = 4213 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 7) = 30537 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 8) = 227475 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 9) = 1730787 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 10) = 13393689 ∧
      Module.finrank ChromaticField (ChromaticAlgebra 11) = 105089229 := by
  have h : ∀ {n : ℕ}, 1 ≤ n →
      Module.finrank ChromaticField (ChromaticAlgebra n) = Nat.riordan (2 * n) :=
    fun hn ↦ finrank_chromaticAlgebra hn
  rw [h (by decide), h (by decide), h (by decide), h (by decide), h (by decide), h (by decide),
    h (by decide), h (by decide), h (by decide), h (by decide), h (by decide)]
  exact Nat.riordan_even_values

/-! ### 3. Separation from Fendley and Krushkal's Relations $(1')$–$(3')$ -/

section FendleyKrushkalComparison

/-- Fendley and Krushkal's relation generator $(1')$–$(3')$ on `FreeChromaticAlgebra n`:
$(1')$ non-loop inner-edge contraction minus deletion, $(2')$ loop inner-edge evaluation, and
$(3')$ vanishing of diagrams containing a $1$-valent inner vertex, omitting two-valent vertex
smoothing $(3)$. -/
inductive FendleyKrushkalRelStep (n : ℕ) :
    FreeChromaticAlgebra n → FreeChromaticAlgebra n → Prop
  | nonLoopEdge (G : PreDiagram n) (d d' : G.D)
      (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hnl : ¬ G.rot.SameCycle d d') :
      FendleyKrushkalRelStep n (freeDiagramElem n (ChromaticDiagram.mk G))
        (freeDiagramElem n (ChromaticDiagram.mk (G.contractNonLoopInnerEdge d d' hrev)) -
          freeDiagramElem n (ChromaticDiagram.mk (G.deleteNonLoopInnerEdge d d' hrev)))
  | loopEdge (G : PreDiagram n) (d d' : G.D)
      (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hloop : G.rot.SameCycle d d') :
      FendleyKrushkalRelStep n (freeDiagramElem n (ChromaticDiagram.mk G))
        ((chromaticQ - 1) •
          freeDiagramElem n (ChromaticDiagram.mk (G.deleteLoopInnerEdge d d' hrev)))
  | oneValentVertex (G : ChromaticDiagram n) (h1 : G.hasOneValentInnerVertex) :
      FendleyKrushkalRelStep n (freeDiagramElem n G) 0

/-- Quotient algebra defined by Fendley and Krushkal's relations $(1')$, $(2')$, and $(3')$. -/
abbrev FendleyKrushkalAlgebra (n : ℕ) : Type 1 :=
  RingQuot (FendleyKrushkalRelStep n)

/-- Class of a chromatic diagram in `FendleyKrushkalAlgebra n`. -/
noncomputable def fkDiagramClass (n : ℕ) : ChromaticDiagram n →* FendleyKrushkalAlgebra n :=
  (RingQuot.mkAlgHom ChromaticField (FendleyKrushkalRelStep n)).toMonoidHom.comp
    (freeDiagramElem n)

theorem fkDiagramClass_apply (n : ℕ) (G : ChromaticDiagram n) :
    fkDiagramClass n G =
      RingQuot.mkAlgHom ChromaticField (FendleyKrushkalRelStep n) (freeDiagramElem n G) := by rfl

/-- Canonical surjective algebra homomorphism from `FendleyKrushkalAlgebra n` onto
`ChromaticAlgebra n` (since relations $(1)$–$(3)$ imply $(4) = (3')$). -/
noncomputable def fkToChromaticAlgHom (n : ℕ) :
    FendleyKrushkalAlgebra n →ₐ[ChromaticField] ChromaticAlgebra n :=
  RingQuot.liftAlgHom ChromaticField
    ⟨chromaticQuotientAlgHom n, fun _ _ hr ↦ by
      cases hr with
      | nonLoopEdge G d d' hrev hnl =>
        rw [map_sub, ← diagramClass_apply, ← diagramClass_apply, ← diagramClass_apply]
        exact diagramClass_nonLoopInnerEdge G d d' hrev hnl
      | loopEdge G d d' hrev hloop =>
        rw [map_smul, ← diagramClass_apply, ← diagramClass_apply]
        exact diagramClass_loopInnerEdge G d d' hrev hloop
      | oneValentVertex G h1 =>
        rw [map_zero, ← diagramClass_apply]
        exact diagramClass_eq_zero_of_hasOneValentInnerVertex h1⟩

@[simp]
theorem fkToChromaticAlgHom_fkDiagramClass (n : ℕ) (G : ChromaticDiagram n) :
    fkToChromaticAlgHom n (fkDiagramClass n G) = diagramClass n G := by
  rw [fkDiagramClass_apply, fkToChromaticAlgHom,
    RingQuot.liftAlgHom_mkAlgHom_apply ChromaticField, diagramClass_apply]

theorem fkToChromaticAlgHom_surjective (n : ℕ) :
    Function.Surjective (fkToChromaticAlgHom n) := fun y ↦ by
  obtain ⟨x, rfl⟩ := chromaticQuotientAlgHom_surjective n y
  exact ⟨RingQuot.mkAlgHom ChromaticField (FendleyKrushkalRelStep n) x,
    RingQuot.liftAlgHom_mkAlgHom_apply ChromaticField (chromaticQuotientAlgHom n) _ x⟩

/-- First-order chromatic diagram consisting of a single vertical strand subdivided by one
$2$-valent inner vertex incident to two outer edges. -/
noncomputable def subdividedVerticalIdentity1 : ChromaticDiagram 1 :=
  ChromaticDiagram.mk ((PreDiagram.verticalIdentity 1).subdivideEdge (Sum.inl 0))

@[simp]
theorem diagramClass_subdividedVerticalIdentity1 :
    diagramClass 1 subdividedVerticalIdentity1 = 1 := by
  rw [subdividedVerticalIdentity1, diagramClass_subdivideEdge,
    ← ChromaticDiagram.verticalIdentity_def, ← ChromaticDiagram.one_eq_verticalIdentity,
    diagramClass_one]

private def cdDartCount {n : ℕ} : ChromaticDiagram n → ℕ :=
  ChromaticDiagram.lift (fun G ↦ Fintype.card G.D) fun _ _ e ↦ Fintype.card_congr e.dartEquiv

@[simp]
private theorem cdDartCount_mk {n : ℕ} (G : PreDiagram n) :
    cdDartCount (ChromaticDiagram.mk G) = Fintype.card G.D :=
  ChromaticDiagram.lift_mk _ _ G

private theorem eq_one_iff_counts_zero_one (G : ChromaticDiagram 1) :
    G = 1 ↔ cdDartCount G = 0 ∧ G.isolatedVertexCount = 0 ∧ G.circleCount = 0 := by
  have hVB := (PreDiagram.isBasisPreDiagram_iff _).mp
    (PreDiagram.isBasisPreDiagram_verticalIdentity 1)
  have hVD : IsEmpty (PreDiagram.verticalIdentity 1).D := ⟨fun d ↦ by
    obtain ⟨k, hk⟩ := (PreDiagram.not_isInnerDart_iff _ d).mp (hVB.1 d)
    obtain ⟨i | i, hi⟩ := (boundarySideEquiv 1).surjective k
    · rw [boundarySideEquiv_inl] at hi
      have hrev := PreDiagram.verticalIdentity_edgeRev_bottomPt 1 i
      rw [hi, ← hk, PreDiagram.edgeRev_edgeRev] at hrev
      cases hrev
    · rw [boundarySideEquiv_inr] at hi
      have hrev := PreDiagram.verticalIdentity_edgeRev_topPt 1 i
      rw [hi, ← hk, PreDiagram.edgeRev_edgeRev] at hrev
      cases hrev⟩
  have hVI : IsEmpty (PreDiagram.verticalIdentity 1).isolatedVertices := hVB.2.1
  have hVC : IsEmpty (PreDiagram.verticalIdentity 1).circles := hVB.2.2.1
  refine ⟨fun h ↦ ?_, fun ⟨hd, hi, hc⟩ ↦ ?_⟩
  · subst h
    rw [ChromaticDiagram.one_eq_verticalIdentity, ChromaticDiagram.verticalIdentity_def,
      cdDartCount_mk, ChromaticDiagram.isolatedVertexCount_mk, ChromaticDiagram.circleCount_mk]
    exact ⟨@Fintype.card_eq_zero _ _ hVD, @Fintype.card_eq_zero _ _ hVI,
      @Fintype.card_eq_zero _ _ hVC⟩
  · induction G using ChromaticDiagram.ind with | h G =>
    rw [cdDartCount_mk] at hd
    rw [ChromaticDiagram.isolatedVertexCount_mk] at hi
    rw [ChromaticDiagram.circleCount_mk] at hc
    have hD : IsEmpty G.D := Fintype.card_eq_zero_iff.mp hd
    have hI : IsEmpty G.isolatedVertices := Fintype.card_eq_zero_iff.mp hi
    have hC : IsEmpty G.circles := Fintype.card_eq_zero_iff.mp hc
    rw [ChromaticDiagram.one_eq_verticalIdentity, ChromaticDiagram.verticalIdentity_def]
    refine ChromaticDiagram.sound
      { dartEquiv := Equiv.equivOfIsEmpty G.D _
        isolatedEquiv := Equiv.equivOfIsEmpty G.isolatedVertices _
        circleEquiv := Equiv.equivOfIsEmpty G.circles _
        map_rot := fun d ↦ hD.elim d
        map_edgeRev := fun z ↦ ?_ }
    rcases z with k | d
    · rcases hev : G.edgeRev (Sum.inl k) with k' | d'
      · have hne : k' ≠ k := fun hk ↦
          G.edgeRev_ne_self (Sum.inl k) (hk ▸ hev)
        obtain ⟨i | i, rfl⟩ := (boundarySideEquiv 1).surjective k <;>
          obtain ⟨j | j, rfl⟩ := (boundarySideEquiv 1).surjective k'
        · exact (hne (congrArg (boundarySideEquiv 1 ∘ Sum.inl) (Subsingleton.elim j i))).elim
        · rw [boundarySideEquiv_inl, boundarySideEquiv_inr, Subsingleton.elim j i]
          simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
            PreDiagram.verticalIdentity_edgeRev_bottomPt]
        · rw [boundarySideEquiv_inr, boundarySideEquiv_inl, Subsingleton.elim j i]
          simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
            PreDiagram.verticalIdentity_edgeRev_topPt]
        · exact (hne (congrArg (boundarySideEquiv 1 ∘ Sum.inr) (Subsingleton.elim j i))).elim
      · exact hD.elim d'
    · exact hD.elim d

private theorem mul_eq_one_iff_one (a b : ChromaticDiagram 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, mul_one]⟩
  rw [eq_one_iff_counts_zero_one] at hab
  rw [eq_one_iff_counts_zero_one, eq_one_iff_counts_zero_one]
  induction a using ChromaticDiagram.ind with | h A =>
  induction b using ChromaticDiagram.ind with | h B =>
  rw [ChromaticDiagram.mk_mul_mk, cdDartCount_mk, ChromaticDiagram.isolatedVertexCount_mk,
    ChromaticDiagram.circleCount_mk] at hab
  rw [cdDartCount_mk, cdDartCount_mk, ChromaticDiagram.isolatedVertexCount_mk,
    ChromaticDiagram.isolatedVertexCount_mk, ChromaticDiagram.circleCount_mk,
    ChromaticDiagram.circleCount_mk]
  have hd : Fintype.card (A.D ⊕ B.D) = 0 := hab.1
  have hi : Fintype.card (A.isolatedVertices ⊕ B.isolatedVertices) = 0 := hab.2.1
  have hc : Fintype.card ((A.circles ⊕ B.circles) ⊕ MidCircle A B) = 0 := hab.2.2
  rw [Fintype.card_sum] at hd hi hc; rw [Fintype.card_sum] at hc
  omega

private noncomputable def trivialDiagramIndicator1 : ChromaticDiagram 1 →* ChromaticField where
  toFun G := by classical exact if G = 1 then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    classical
    change (if a * b = 1 then (1 : ChromaticField) else 0) =
      (if a = 1 then 1 else 0) * (if b = 1 then 1 else 0)
    by_cases ha : a = 1
    · rw [ha, one_mul, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
    · have hab : a * b ≠ 1 := fun h ↦ ha ((mul_eq_one_iff_one a b).mp h).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false ha), zero_mul,
        ite_eq_right_of_eq_false _ _ (eq_false hab)]

/-- In `FendleyKrushkalAlgebra 1`, the single vertical strand subdivided by a $2$-valent inner
vertex does not equal the vertical identity strand, proving that Fendley and Krushkal's relations
$(1')$–$(3')$ do not imply two-valent vertex smoothing $(3)$. -/
theorem fkDiagramClass_subdividedVerticalIdentity1_ne_one :
    fkDiagramClass 1 subdividedVerticalIdentity1 ≠ fkDiagramClass 1 1 := by
  classical
  let Φfree : FreeChromaticAlgebra 1 →ₐ[ChromaticField] ChromaticField :=
    MonoidAlgebra.lift ChromaticField ChromaticField (ChromaticDiagram 1) trivialDiagramIndicator1
  have hΦ_elem : ∀ G : ChromaticDiagram 1,
      Φfree (freeDiagramElem 1 G) = if G = 1 then 1 else 0 := fun G ↦ by
    rw [freeDiagramElem_apply]
    exact (MonoidAlgebra.lift_single trivialDiagramIndicator1 G 1).trans (one_mul _)
  have hne_of_dart : ∀ (G : PreDiagram 1) (_ : G.D), ChromaticDiagram.mk G ≠ 1 := fun G d h1 ↦ by
    have hd0 := ((eq_one_iff_counts_zero_one _).mp h1).1
    rw [cdDartCount_mk] at hd0
    have : Nonempty G.D := ⟨d⟩
    exact Fintype.card_ne_zero hd0
  have hne_of_iso : ∀ (G : PreDiagram 1) (_ : G.isolatedVertices),
      ChromaticDiagram.mk G ≠ 1 := fun G v h1 ↦ by
    have hi0 := ((eq_one_iff_counts_zero_one _).mp h1).2.1
    rw [ChromaticDiagram.isolatedVertexCount_mk] at hi0
    have : Nonempty G.isolatedVertices := ⟨v⟩
    exact Fintype.card_ne_zero hi0
  have hw : ∀ ⦃u v⦄, FendleyKrushkalRelStep 1 u v → Φfree u = Φfree v := by
    rintro _ _ hr
    cases hr with
    | nonLoopEdge G d d' hrev hnl =>
      rw [map_sub, hΦ_elem, hΦ_elem, hΦ_elem,
        ite_eq_right_of_eq_false _ _ (eq_false (hne_of_dart G d))]
      by_cases hex : ∃ x : G.D, x ≠ d ∧ x ≠ d'
      · obtain ⟨x, hx⟩ := hex
        rw [ite_eq_right_of_eq_false _ _
              (eq_false (hne_of_dart (G.contractNonLoopInnerEdge d d' hrev) ⟨x, hx⟩)),
          ite_eq_right_of_eq_false _ _
              (eq_false (hne_of_dart (G.deleteNonLoopInnerEdge d d' hrev) ⟨x, hx⟩)),
          sub_zero]
      · have h_all : ∀ x : G.D, x = d ∨ x = d' := fun x ↦
          Classical.or_iff_not_imp_left.mpr fun h1 ↦
            Classical.byContradiction fun h2 ↦ hex ⟨x, h1, h2⟩
        have hrd : G.rot d = d := (h_all (G.rot d)).resolve_right fun h ↦
          hnl ⟨1, by simpa using h⟩
        have hrd' : G.rot d' = d' := (h_all (G.rot d')).resolve_left fun h ↦
          hnl ⟨-1, G.rot.injective (by simp [h])⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false
              (hne_of_iso (G.contractNonLoopInnerEdge d d' hrev) (Sum.inr ⟨(), ⟨hrd, hrd'⟩⟩))),
          ite_eq_right_of_eq_false _ _ (eq_false
              (hne_of_iso (G.deleteNonLoopInnerEdge d d' hrev) (Sum.inr ⟨true, hrd⟩))),
          sub_zero]
    | loopEdge G d d' hrev hloop =>
      rw [map_smul, hΦ_elem, hΦ_elem,
        ite_eq_right_of_eq_false _ _ (eq_false (hne_of_dart G d))]
      by_cases hex : ∃ x : G.D, x ≠ d ∧ x ≠ d'
      · obtain ⟨x, hx⟩ := hex
        rw [ite_eq_right_of_eq_false _ _
            (eq_false (hne_of_dart (G.deleteLoopInnerEdge d d' hrev) ⟨x, hx⟩)), smul_zero]
      · have h_all : ∀ x : G.D, x = d ∨ x = d' := fun x ↦
          Classical.or_iff_not_imp_left.mpr fun h1 ↦
            Classical.byContradiction fun h2 ↦ hex ⟨x, h1, h2⟩
        have hd_ne : d ≠ d' := fun h ↦ G.edgeRev_ne_self (Sum.inr d) (h ▸ hrev)
        have hnot_fix_d : G.rot d ≠ d := fun hrd ↦ by
          obtain ⟨m, hm⟩ := hloop
          have hpow : ∀ r : ℤ, (G.rot ^ r) d = d := fun r ↦ by
            induction r using Int.induction_on with
            | zero => rfl
            | succ r ih => rw [add_comm (r : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, hrd]
            | pred r ih =>
              rw [sub_eq_add_neg, add_comm (-r : ℤ) (-1), zpow_add, zpow_neg_one,
                Perm.mul_apply, ih]
              exact G.rot.injective (by simp [hrd])
          exact hd_ne ((hpow m).symm.trans hm)
        have hr1 : G.rot d = d' := (h_all (G.rot d)).resolve_left hnot_fix_d
        have hr2 : G.rot d' = d := (h_all (G.rot d')).resolve_right fun h2 ↦
          hd_ne (G.rot.injective (hr1.trans h2.symm))
        rw [ite_eq_right_of_eq_false _ _ (eq_false
            (hne_of_iso (G.deleteLoopInnerEdge d d' hrev) (Sum.inr ⟨(), ⟨hr1, hr2⟩⟩))),
          smul_zero]
    | oneValentVertex G h1 =>
      rw [map_zero, hΦ_elem]
      induction G using ChromaticDiagram.ind with | h G =>
      obtain ⟨d, _⟩ := (ChromaticDiagram.hasOneValentInnerVertex_mk G).mp h1
      exact ite_eq_right_of_eq_false _ _ (eq_false (hne_of_dart G d))
  let Φ : FendleyKrushkalAlgebra 1 →ₐ[ChromaticField] ChromaticField :=
    RingQuot.liftAlgHom ChromaticField ⟨Φfree, hw⟩
  intro heq
  have happ := congrArg Φ heq
  rw [fkDiagramClass_apply, fkDiagramClass_apply] at happ
  dsimp only [Φ] at happ
  rw [RingQuot.liftAlgHom_mkAlgHom_apply ChromaticField,
    RingQuot.liftAlgHom_mkAlgHom_apply ChromaticField,
    hΦ_elem, hΦ_elem, ite_eq_left_of_eq_true _ _ (eq_true rfl), subdividedVerticalIdentity1,
    ite_eq_right_of_eq_false _ _ (eq_false (hne_of_dart _ (Sum.inr false)))] at happ
  exact zero_ne_one happ

/-- The canonical surjection `FendleyKrushkalAlgebra 1 →ₐ[ChromaticField] ChromaticAlgebra 1` is
not injective. -/
theorem not_injective_fkToChromaticAlgHom_one :
    ¬ Function.Injective (fkToChromaticAlgHom 1) := fun hinj ↦
  fkDiagramClass_subdividedVerticalIdentity1_ne_one <| hinj <| by
    rw [fkToChromaticAlgHom_fkDiagramClass, fkToChromaticAlgHom_fkDiagramClass,
      diagramClass_subdividedVerticalIdentity1, diagramClass_one]

end FendleyKrushkalComparison

end Papers.arxiv_2401_06095
