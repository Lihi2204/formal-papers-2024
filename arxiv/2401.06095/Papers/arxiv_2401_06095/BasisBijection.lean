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

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2401_06095.Diagram
public import Papers.arxiv_2401_06095.Riordan
public import TauCeti.Order.Partition.FormPerm

import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.NoncrossingPartition.Geodesic

/-!
# Bijection Between Chromatic Basis Diagrams and Singleton-Free Noncrossing Partitions

This module formalizes the canonical bijection $\alpha : B_n \to P_{2n}$ between $n$th-order
chromatic basis diagrams (`ChromaticBasisDiagram n`) and singleton-free noncrossing partitions of
$2n$ boundary points (`SingletonFreeNoncrossingPartition (2 * n)`), together with canonical inner
vertex labeling, canonical adjacency matrices, the explicit inverse construction
$\beta : P_{2n} \to B_n$, and the Riordan cardinality formula $|B_n| = R_{2n}$ from
`arXiv:2401.06095v1`, proved under standard Lean axioms.

## Main declarations

* `bdryOfDart`, `vertexBoundarySet`, `part_bdryOfDart_eq_vertexBoundarySet`,
  `part_boundaryPartition_dichotomy`: structural decomposition of basis pre-diagrams into
  2-point boundary strands and $\ge 3$-valent boundary-star components.
* `isSingletonFree_boundaryPartition`, `isNoncrossing_boundaryPartition`, `alpha`: well-definedness
  of the component partition mapping $\alpha : B_n \to P_{2n}$.
* `bdryOfDart_rot_eq_firstReturn`, `vertexMinBoundaryPt`, `canonicalInnerVertexEquiv`,
  `canonicalAdjacencyMatrix`, `canonicalAdjacencyMatrix_eq_iff`, `alpha_injective`: star-rotation
  uniqueness, canonical vertex ordering, adjacency matrix characterization, and injectivity of
  $\alpha$.
* `betaPreDiagram`, `beta`, `alpha_beta`, `beta_alpha`, `alpha_surjective`, `alpha_bijective`,
  `alphaEquiv`: explicit planar inverse $\beta : P_{2n} \to B_n$ and equivalence
  $B_n \simeq P_{2n}$.
* `instFintypeChromaticBasisDiagram`, `card_chromaticBasisDiagram`,
  `card_chromaticBasisDiagram_three`: finiteness of $B_n$, $|B_n| = R_{2n}$, and $|B_3| = 15$.

## Source correspondence

* `arXiv:2401.06095v1`, Section 3 and Section 4.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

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

private lemma sameCycle_preserve {α : Type*} {σ : Perm α} (Q : α → Prop)
    (hQ : ∀ z, Q (σ z) ↔ Q z) {x y : α} (hxy : σ.SameCycle x y) : Q x ↔ Q y := by
  classical
  exact decide_eq_decide.mp
    (hxy.apply_eq_of_apply_eq (f := fun z ↦ decide (Q z)) fun z ↦ decide_eq_decide.mpr (hQ z))

/-! ### 1. Structure of Basis Pre-Diagrams -/

section BasisPreDiagramStructure

private def auxBdry {n : ℕ} {D : Type} (edgeRev : Perm (Fin (2 * n) ⊕ D))
    (hnd : ∀ d : D, ¬ (edgeRev (Sum.inr d)).isRight) (d : D) : Fin (2 * n) :=
  match h : edgeRev (Sum.inr d) with
  | Sum.inl k => k
  | Sum.inr d' => False.elim (hnd d (Sum.isRight_iff.mpr ⟨d', h⟩))

private lemma edgeRev_inr_auxBdry {n : ℕ} {D : Type} (edgeRev : Perm (Fin (2 * n) ⊕ D))
    (hnd : ∀ d : D, ¬ (edgeRev (Sum.inr d)).isRight) (d : D) :
    edgeRev (Sum.inr d) = Sum.inl (auxBdry edgeRev hnd d) := by
  dsimp only [auxBdry]; split
  · rename_i k hk; exact hk
  · rename_i d' hd'; exact False.elim (hnd d (Sum.isRight_iff.mpr ⟨d', hd'⟩))

private lemma edgeRev_inl_auxBdry {n : ℕ} {D : Type} (edgeRev : Perm (Fin (2 * n) ⊕ D))
    (hpm : TauCeti.IsPerfectMatching edgeRev)
    (hnd : ∀ d : D, ¬ (edgeRev (Sum.inr d)).isRight) (d : D) :
    edgeRev (Sum.inl (auxBdry edgeRev hnd d)) = Sum.inr d :=
  (edgeRev_inr_auxBdry edgeRev hnd d) ▸ (TauCeti.isPerfectMatching_iff.mp hpm).1 (Sum.inr d)

private lemma auxBdry_injective {n : ℕ} {D : Type} (edgeRev : Perm (Fin (2 * n) ⊕ D))
    (hpm : TauCeti.IsPerfectMatching edgeRev)
    (hnd : ∀ d : D, ¬ (edgeRev (Sum.inr d)).isRight) :
    Function.Injective (auxBdry edgeRev hnd) := fun d₁ d₂ h ↦
  Sum.inr.inj ((edgeRev_inl_auxBdry edgeRev hpm hnd d₁).symm.trans
    (h ▸ edgeRev_inl_auxBdry edgeRev hpm hnd d₂))

private lemma basisNotIsRight {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram) :
    ∀ d : G.D, ¬ (G.edgeRev (Sum.inr d)).isRight := fun d hd ↦
  (G.isBasisPreDiagram_iff.mp hG).1 d ((G.isInnerDart_iff d).mpr (Sum.isRight_iff.mp hd))

/-- Unique boundary point paired via `G.edgeRev` with an interior dart `d` of a basis
pre-diagram. -/
def bdryOfDart {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram) (d : G.D) : Fin (2 * n) :=
  auxBdry G.edgeRev (basisNotIsRight hG) d

@[simp]
theorem edgeRev_inr_eq_inl_bdryOfDart {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram)
    (d : G.D) : G.edgeRev (Sum.inr d) = Sum.inl (bdryOfDart hG d) :=
  edgeRev_inr_auxBdry _ _ d

@[simp]
theorem edgeRev_inl_bdryOfDart {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram) (d : G.D) :
    G.edgeRev (Sum.inl (bdryOfDart hG d)) = Sum.inr d :=
  edgeRev_inl_auxBdry _ G.isPerfectMatching_edgeRev _ d

theorem bdryOfDart_def {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram) (d : G.D) :
    bdryOfDart hG d =
      match h : G.edgeRev (Sum.inr d) with
      | Sum.inl k => k
      | Sum.inr d' =>
        False.elim ((G.isBasisPreDiagram_iff.mp hG).1 d ((G.isInnerDart_iff d).mpr ⟨d', h⟩)) := by
  have he := edgeRev_inr_eq_inl_bdryOfDart hG d
  split
  · rename_i k hk; exact Sum.inl.inj (he.symm.trans hk)
  · rename_i d' hd'; rw [he] at hd'; cases hd'

/-- In a basis pre-diagram, distinct interior darts attach to distinct boundary points. -/
theorem bdryOfDart_injective {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram) :
    Function.Injective (bdryOfDart hG) :=
  auxBdry_injective G.edgeRev G.isPerfectMatching_edgeRev (basisNotIsRight hG)

/-- Set of boundary points connected by outer edges to an active inner vertex `v`. -/
def vertexBoundarySet {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram)
    (v : G.ActiveInnerVertex) : Finset (Fin (2 * n)) :=
  Quotient.lift (fun d : G.D ↦ (G.rot.permOrbit d).image (bdryOfDart hG))
    (fun _ _ h ↦ congrArg (Finset.image (bdryOfDart hG)) (Perm.permOrbit_eq_permOrbit_iff.mpr h)) v

@[simp]
theorem vertexBoundarySet_mk {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram) (d : G.D) :
    vertexBoundarySet hG (Quotient.mk (Perm.SameCycle.setoid G.rot) d) =
      (G.rot.permOrbit d).image (bdryOfDart hG) := by rfl

/-- Every active inner vertex of a basis pre-diagram connects to at least three boundary points. -/
theorem three_le_card_vertexBoundarySet {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram)
    (v : G.ActiveInnerVertex) : 3 ≤ (vertexBoundarySet hG v).card := by
  induction v using Quotient.inductionOn with
  | _ d =>
    rw [vertexBoundarySet_mk, Finset.card_image_of_injective _ (bdryOfDart_injective hG)]
    exact (G.isBasisPreDiagram_iff.mp hG).2.2.2 d

theorem vertexBoundarySet_nonempty {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram)
    (v : G.ActiveInnerVertex) : (vertexBoundarySet hG v).Nonempty :=
  Finset.card_pos.mp (by have := three_le_card_vertexBoundarySet hG v; omega)

private lemma monodromy_preserve {M : PaperLib.RibbonGraph.{0}} (Q : M.D → Prop)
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

/-- The boundary block of `bdryOfDart hG d₀` equals the boundary neighborhood of `⟦d₀⟧`. -/
theorem part_bdryOfDart_eq_vertexBoundarySet {n : ℕ} {G : PreDiagram n}
    (hG : G.IsBasisPreDiagram) (d₀ : G.D) :
    G.boundaryPartition.part (bdryOfDart hG d₀) =
      vertexBoundarySet hG (Quotient.mk (Perm.SameCycle.setoid G.rot) d₀) := by
  ext k; rw [G.mem_part_boundaryPartition_iff, vertexBoundarySet_mk, Finset.mem_image]
  refine ⟨fun hc ↦ ?_, fun ⟨d, hd, hbd⟩ ↦ ?_⟩
  · let Q : G.innerRibbonGraph.D → Prop := fun
      | Sum.inl l => ∃ d ∈ G.rot.permOrbit d₀, bdryOfDart hG d = l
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
          · have h1 : G.edgeRev (Sum.inl l') = Sum.inl l :=
              h ▸ G.innerRibbonGraph.edgeRev_apply_apply (Sum.inl l)
            rw [← hbd, edgeRev_inl_bdryOfDart hG d] at h1; cases h1
          · rw [← hbd, edgeRev_inl_bdryOfDart hG d] at h; cases h
        | inr d =>
          have hbd : bdryOfDart hG d = l := Sum.inl.inj
            ((edgeRev_inr_eq_inl_bdryOfDart hG d).symm.trans
              (h ▸ G.innerRibbonGraph.edgeRev_apply_apply (Sum.inl l)))
          exact ⟨fun hd ↦ ⟨d, hd, hbd⟩, fun ⟨d', hd', hbd'⟩ ↦
            bdryOfDart_injective hG (hbd.trans hbd'.symm) ▸ hd'⟩
      · change Q (G.edgeRev (Sum.inr d)) ↔ d ∈ G.rot.permOrbit d₀
        rw [edgeRev_inr_eq_inl_bdryOfDart hG d]
        exact ⟨fun ⟨d', hd', hbd⟩ ↦ bdryOfDart_injective hG hbd ▸ hd', fun hd ↦ ⟨d, hd, rfl⟩⟩
    exact (monodromy_preserve Q hrot hrev hc).mpr ⟨d₀, G.rot.self_mem_permOrbit d₀, rfl⟩
  · subst hbd; obtain ⟨m, hm⟩ := G.rot.mem_permOrbit.mp hd
    have hpow := semiconj_zpow (f := fun x : G.D ↦ (Sum.inr x : G.innerRibbonGraph.D))
      (σ := G.rot) (τ := G.innerRibbonGraph.rot) (fun _ ↦ rfl) m d₀
    have hc_inr : G.innerRibbonGraph.componentOf (Sum.inr d) =
        G.innerRibbonGraph.componentOf (Sum.inr d₀) :=
      G.innerRibbonGraph.componentOf_eq_componentOf_iff.mpr
        ⟨⟨G.innerRibbonGraph.rot ^ m,
          Subgroup.zpow_mem _ G.innerRibbonGraph.rot_mem_monodromyGroup m⟩, hm ▸ hpow.symm⟩
    have hc₁ := edgeRev_inr_eq_inl_bdryOfDart hG d ▸
      G.innerRibbonGraph.componentOf_edgeRev (Sum.inr d)
    have hc₀ := edgeRev_inr_eq_inl_bdryOfDart hG d₀ ▸
      G.innerRibbonGraph.componentOf_edgeRev (Sum.inr d₀)
    exact (hc₁.trans hc_inr).trans hc₀.symm

/-- When `G.edgeRev (Sum.inl k) = Sum.inl k'`, the boundary block of `k` is `{k, k'}`. -/
theorem part_eq_pair_of_edgeRev_inl {n : ℕ} (G : PreDiagram n) {k k' : Fin (2 * n)}
    (h : G.edgeRev (Sum.inl k) = Sum.inl k') :
    k' ≠ k ∧ G.boundaryPartition.part k = {k, k'} ∧ (G.boundaryPartition.part k).card = 2 := by
  have hne : k' ≠ k := fun heq ↦ G.innerRibbonGraph.edgeRev_ne (Sum.inl k) (heq ▸ h)
  have hk' : G.edgeRev (Sum.inl k') = Sum.inl k :=
    h ▸ G.innerRibbonGraph.edgeRev_apply_apply (Sum.inl k)
  have hpart : G.boundaryPartition.part k = {k, k'} := by
    ext l; rw [G.mem_part_boundaryPartition_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hc ↦ ?_, fun hl ↦ ?_⟩
    · let Q : G.innerRibbonGraph.D → Prop := fun z ↦ z = Sum.inl k ∨ z = Sum.inl k'
      have hrot : ∀ z, Q (G.innerRibbonGraph.rot z) ↔ Q z := fun
        | Sum.inl _ => Iff.rfl
        | Sum.inr _ => ⟨fun h1 ↦ h1.elim (by intro h2; cases h2) (by intro h2; cases h2),
            fun h1 ↦ h1.elim (by intro h2; cases h2) (by intro h2; cases h2)⟩
      have hrev : ∀ z, Q (G.innerRibbonGraph.edgeRev z) ↔ Q z := fun z ↦ by
        have hzz : G.edgeRev (G.edgeRev z) = z := G.innerRibbonGraph.edgeRev_apply_apply z
        change (G.edgeRev z = Sum.inl k ∨ G.edgeRev z = Sum.inl k') ↔ _
        exact ⟨fun hz ↦ hz.elim (fun h1 ↦ Or.inr (hzz.symm.trans ((congrArg G.edgeRev h1).trans h)))
            (fun h2 ↦ Or.inl (hzz.symm.trans ((congrArg G.edgeRev h2).trans hk'))),
          fun hz ↦ hz.elim (fun h1 ↦ Or.inr (h1.symm ▸ h)) (fun h2 ↦ Or.inl (h2.symm ▸ hk'))⟩
      exact ((monodromy_preserve Q hrot hrev hc).mpr (Or.inl rfl)).imp Sum.inl.inj Sum.inl.inj
    · rcases hl with hlk | hlk'
      · rw [hlk]
      · rw [hlk']; have he := G.innerRibbonGraph.componentOf_edgeRev (Sum.inl k)
        change G.innerRibbonGraph.componentOf (G.edgeRev (Sum.inl k)) = _ at he
        rwa [h] at he
  exact ⟨hne, hpart, by rw [hpart, Finset.card_pair hne.symm]⟩

/-- Every boundary point of a basis pre-diagram either belongs to a 2-point strand `{k, k'}` or
attaches to a unique interior dart `d` whose active inner vertex determines its block of size
`≥ 3`. -/
theorem part_boundaryPartition_dichotomy {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram)
    (k : Fin (2 * n)) :
    (∃ k' : Fin (2 * n), k' ≠ k ∧ G.edgeRev (Sum.inl k) = Sum.inl k' ∧
        G.boundaryPartition.part k = {k, k'} ∧ (G.boundaryPartition.part k).card = 2) ∨
      (∃ d : G.D, G.edgeRev (Sum.inl k) = Sum.inr d ∧ bdryOfDart hG d = k ∧
        G.boundaryPartition.part k =
          vertexBoundarySet hG (Quotient.mk (Perm.SameCycle.setoid G.rot) d) ∧
        3 ≤ (G.boundaryPartition.part k).card) := by
  cases h : G.edgeRev (Sum.inl k) with
  | inl k' =>
    obtain ⟨hne, hp, hc⟩ := part_eq_pair_of_edgeRev_inl G h
    exact Or.inl ⟨k', hne, rfl, hp, hc⟩
  | inr d =>
    have hbd : bdryOfDart hG d = k := Sum.inl.inj
      ((edgeRev_inr_eq_inl_bdryOfDart hG d).symm.trans
        (h ▸ G.innerRibbonGraph.edgeRev_apply_apply (Sum.inl k)))
    have hp := hbd ▸ part_bdryOfDart_eq_vertexBoundarySet hG d
    exact Or.inr ⟨d, rfl, hbd, hp, hp ▸ three_le_card_vertexBoundarySet hG _⟩

theorem vertexBoundarySet_mem_parts {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram)
    (v : G.ActiveInnerVertex) : vertexBoundarySet hG v ∈ G.boundaryPartition.parts := by
  induction v using Quotient.inductionOn with
  | _ d =>
    rw [← part_bdryOfDart_eq_vertexBoundarySet hG d]
    exact G.boundaryPartition.part_mem.mpr (Finset.mem_univ _)

theorem part_eq_vertexBoundarySet_of_mem {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram)
    {v : G.ActiveInnerVertex} {k : Fin (2 * n)} (hk : k ∈ vertexBoundarySet hG v) :
    G.boundaryPartition.part k = vertexBoundarySet hG v := by
  induction v using Quotient.inductionOn with
  | _ d =>
    rw [← part_bdryOfDart_eq_vertexBoundarySet hG d] at hk ⊢
    exact (G.boundaryPartition.mem_part_iff_part_eq_part (Finset.mem_univ k)
      (Finset.mem_univ _)).mp hk

/-- Distinct active inner vertices of a basis pre-diagram have distinct boundary sets. -/
theorem vertexBoundarySet_injective {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram) :
    Function.Injective (vertexBoundarySet hG) := by
  intro v₁ v₂ h
  induction v₁ using Quotient.inductionOn with | _ d₁ =>
  induction v₂ using Quotient.inductionOn with | _ d₂ =>
  have hmem : bdryOfDart hG d₁ ∈ (G.rot.permOrbit d₂).image (bdryOfDart hG) := by
    rw [← vertexBoundarySet_mk, ← h, vertexBoundarySet_mk]
    exact Finset.mem_image_of_mem _ (G.rot.self_mem_permOrbit d₁)
  obtain ⟨d', hd', hbd⟩ := Finset.mem_image.mp hmem
  obtain rfl := bdryOfDart_injective hG hbd
  exact Quotient.sound (G.rot.mem_permOrbit.mp hd').symm

theorem PreDiagram.IsBasisPreDiagram.isSingletonFree_boundaryPartition {n : ℕ} {G : PreDiagram n}
    (hG : G.IsBasisPreDiagram) : IsSingletonFree G.boundaryPartition := by
  rw [isSingletonFree_iff_two_le_card]
  intro B hB; obtain ⟨k, -, rfl⟩ := G.boundaryPartition.part_surjOn hB
  rcases part_boundaryPartition_dichotomy hG k with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, hc⟩ <;> omega

/-- For every chromatic basis diagram `b`, its boundary component partition has no singletons. -/
theorem isSingletonFree_boundaryPartition {n : ℕ} (b : ChromaticBasisDiagram n) :
    IsSingletonFree b.1.boundaryPartition := by
  obtain ⟨G, hG⟩ := b
  induction G using ChromaticDiagram.ind with
  | h P =>
    dsimp only; rw [ChromaticDiagram.boundaryPartition_mk]
    exact PreDiagram.IsBasisPreDiagram.isSingletonFree_boundaryPartition
      ((ChromaticDiagram.isBasisDiagram_mk_iff P).mp hG)

end BasisPreDiagramStructure

/-! ### 2. Geodesic Planarity, Noncrossing Property, Mapping $\alpha$, and Star Rotation -/

section GeodesicPlanarity

private lemma finRotate_pow_val_of_lt :
    ∀ {m : ℕ} (x : Fin m) (k : ℕ), x.val + k < m → (((finRotate m) ^ k) x).val = x.val + k
  | _, _, 0, _ => rfl
  | m + 1, x, k + 1, hk => by
    rw [pow_succ', Perm.mul_apply, coe_finRotate]
    have ih := finRotate_pow_val_of_lt x k (by omega)
    split_ifs with hl
    · exfalso; have := congrArg Fin.val hl; simp only [Fin.val_last] at this; omega
    · omega

private lemma finRotate_pow_wrap {m : ℕ} (x : Fin m) (j : ℕ) (hj : j < m) :
    ((finRotate m) ^ (m - x.val + j)) x = ⟨j, hj⟩ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := x.isLt; omega⟩
  have hlast : ((finRotate (m' + 1)) ^ (m' - x.val)) x = Fin.last m' := by
    ext; rw [finRotate_pow_val_of_lt x (m' - x.val) (by have := x.isLt; omega)]; simp; omega
  have hzero : ((finRotate (m' + 1)) ^ (m' + 1 - x.val)) x = ⟨0, Nat.succ_pos m'⟩ := by
    have heq : m' + 1 - x.val = (m' - x.val) + 1 := by have := x.isLt; omega
    rw [heq, pow_succ', Perm.mul_apply, hlast, finRotate_last]; rfl
  rw [add_comm (m' + 1 - x.val) j, pow_add, Perm.mul_apply, hzero]; ext
  simpa using finRotate_pow_val_of_lt (⟨0, Nat.succ_pos m'⟩ : Fin (m' + 1)) j
    (by change 0 + j < m' + 1; omega)

private lemma formPerm_eq_firstReturn_finRotate {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) (x : Fin m) :
    P.formPerm x =
      ((finRotate m).firstReturn (· ∈ P.part x) ⟨x, P.mem_part (Finset.mem_univ x)⟩).1 := by
  let x₀ : {a : Fin m // a ∈ P.part x} := ⟨x, P.mem_part (Finset.mem_univ x)⟩
  let T := (finRotate m).firstReturnTime (· ∈ P.part x) x₀
  have hTpos : 0 < T := (finRotate m).firstReturnTime_pos (· ∈ P.part x) x₀
  let z := ((finRotate m).firstReturn (· ∈ P.part x) x₀).1
  have hz_eq : z = ((finRotate m) ^ T) x := rfl
  have hx_lt := x.isLt; have hz_lt := z.isLt
  refine (P.formPerm_apply_eq_iff (Finset.mem_univ x)).mpr
    ⟨((finRotate m).firstReturn (· ∈ P.part x) x₀).2, fun hxz w hw hxw ↦ ?_,
      fun hzx w hw ↦ ⟨?_, ?_⟩⟩
  · by_contra hwz; replace hwz : w.val < z.val := not_le.mp hwz; have hw_lt := w.isLt
    have hp : ((finRotate m) ^ (w.val - x.val)) x₀.1 = w := by
      ext; rw [finRotate_pow_val_of_lt x (w.val - x.val) (by omega)]
      change x.val < w.val at hxw; omega
    have hTle := (finRotate m).firstReturnTime_le_of_pow_apply_prop (· ∈ P.part x) x₀
      (by change x.val < w.val at hxw; omega) (hp.symm ▸ hw)
    have hzv : z.val = x.val + T := hz_eq ▸ finRotate_pow_val_of_lt x T (by omega)
    omega
  · by_contra hwz; replace hwz : w.val < z.val := not_le.mp hwz; have hw_lt := w.isLt
    have hp : ((finRotate m) ^ (m - x.val + w.val)) x₀.1 = w :=
      (finRotate_pow_wrap x w.val hw_lt).trans (Fin.eta w hw_lt)
    have hTle := (finRotate m).firstReturnTime_le_of_pow_apply_prop (· ∈ P.part x) x₀ (by omega)
      (hp.symm ▸ hw)
    by_cases hlt : T < m - x.val
    · have hzv : z.val = x.val + T := hz_eq ▸ finRotate_pow_val_of_lt x T (by omega)
      change z.val ≤ x.val at hzx; omega
    · let j := T - (m - x.val)
      have hj : j < m := by change T - (m - x.val) < m; omega
      have heqT : T = m - x.val + j := by change T = m - x.val + (T - (m - x.val)); omega
      have hzv_fin : z = ⟨j, hj⟩ := by rw [hz_eq, heqT]; exact finRotate_pow_wrap x j hj
      have hzv : z.val = j := congrArg Fin.val hzv_fin
      omega
  · by_contra hwx; replace hwx : x.val < w.val := not_le.mp hwx; have hw_lt := w.isLt
    have hp : ((finRotate m) ^ (w.val - x.val)) x₀.1 = w := by
      ext; rw [finRotate_pow_val_of_lt x (w.val - x.val) (by omega)]; omega
    have hTle := (finRotate m).firstReturnTime_le_of_pow_apply_prop (· ∈ P.part x) x₀ (by omega)
      (hp.symm ▸ hw)
    have hzv : z.val = x.val + T := hz_eq ▸ finRotate_pow_val_of_lt x T (by omega)
    change z.val ≤ x.val at hzx; omega

private lemma orbitCount_sumCongr {α β : Type*} [Finite α] [Finite β]
    (σ₁ : Perm α) (σ₂ : Perm β) :
    TauCeti.orbitCount (σ₁.sumCongr σ₂) = TauCeti.orbitCount σ₁ + TauCeti.orbitCount σ₂ := by
  have hinl := semiconj_zpow (f := (Sum.inl : α → α ⊕ β)) (σ := σ₁) (τ := σ₁.sumCongr σ₂)
    (fun _ ↦ rfl)
  have hinr := semiconj_zpow (f := (Sum.inr : β → α ⊕ β)) (σ := σ₂) (τ := σ₁.sumCongr σ₂)
    (fun _ ↦ rfl)
  let φ : Quotient (Perm.SameCycle.setoid σ₁) ⊕ Quotient (Perm.SameCycle.setoid σ₂) →
      Quotient (Perm.SameCycle.setoid (σ₁.sumCongr σ₂)) :=
    Sum.elim
      (Quotient.map Sum.inl fun a₁ a₂ ⟨m, hm⟩ ↦ ⟨m, (hinl m a₁).symm.trans (congrArg Sum.inl hm)⟩)
      (Quotient.map Sum.inr fun b₁ b₂ ⟨m, hm⟩ ↦ ⟨m, (hinr m b₁).symm.trans (congrArg Sum.inr hm)⟩)
  have hinj : Function.Injective φ := by
    rintro (q₁ | q₁) (q₂ | q₂) h <;>
      induction q₁ using Quotient.inductionOn <;>
      induction q₂ using Quotient.inductionOn <;>
      obtain ⟨m, hm⟩ := Quotient.exact h
    · exact congrArg Sum.inl (Quotient.sound ⟨m, Sum.inl.inj ((hinl m _).trans hm)⟩)
    · cases (hinl m _).trans hm
    · cases (hinr m _).trans hm
    · exact congrArg Sum.inr (Quotient.sound ⟨m, Sum.inr.inj ((hinr m _).trans hm)⟩)
  have hbij : Function.Bijective φ :=
    ⟨hinj, Quotient.ind fun | Sum.inl a => ⟨Sum.inl ⟦a⟧, rfl⟩ | Sum.inr b => ⟨Sum.inr ⟦b⟧, rfl⟩⟩
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def, TauCeti.orbitCount_def, ← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

private def auxBoundaryPerm {n : ℕ} {D : Type} (rot : Perm D)
    (edgeRev : Perm (Fin (2 * n) ⊕ D)) (hpm : TauCeti.IsPerfectMatching edgeRev)
    (hnd : ∀ d : D, ¬ (edgeRev (Sum.inr d)).isRight) : Perm (Fin (2 * n)) where
  toFun k :=
    match edgeRev (Sum.inl k) with
    | Sum.inl k' => k'
    | Sum.inr d => auxBdry edgeRev hnd (rot d)
  invFun k :=
    match edgeRev (Sum.inl k) with
    | Sum.inl k' => k'
    | Sum.inr d => auxBdry edgeRev hnd (rot.symm d)
  left_inv k := by
    have hinv := (TauCeti.isPerfectMatching_iff.mp hpm).1
    cases h : edgeRev (Sum.inl k) with
    | inl k' => dsimp only; rw [h, show edgeRev (Sum.inl k') = Sum.inl k from h ▸ hinv (Sum.inl k)]
    | inr d =>
      have hbd : auxBdry edgeRev hnd d = k := Sum.inl.inj
        ((edgeRev_inr_auxBdry edgeRev hnd d).symm.trans (h ▸ hinv (Sum.inl k)))
      dsimp only; rw [h, edgeRev_inl_auxBdry edgeRev hpm hnd (rot d)]
      dsimp only; rw [rot.symm_apply_apply, hbd]
  right_inv k := by
    have hinv := (TauCeti.isPerfectMatching_iff.mp hpm).1
    cases h : edgeRev (Sum.inl k) with
    | inl k' => dsimp only; rw [h, show edgeRev (Sum.inl k') = Sum.inl k from h ▸ hinv (Sum.inl k)]
    | inr d =>
      have hbd : auxBdry edgeRev hnd d = k := Sum.inl.inj
        ((edgeRev_inr_auxBdry edgeRev hnd d).symm.trans (h ▸ hinv (Sum.inl k)))
      dsimp only; rw [h, edgeRev_inl_auxBdry edgeRev hpm hnd (rot.symm d)]
      dsimp only; rw [rot.apply_symm_apply, hbd]

private lemma auxBoundaryPerm_apply {n : ℕ} {D : Type} (rot : Perm D)
    (edgeRev : Perm (Fin (2 * n) ⊕ D)) (hpm : TauCeti.IsPerfectMatching edgeRev)
    (hnd : ∀ d : D, ¬ (edgeRev (Sum.inr d)).isRight) (k : Fin (2 * n)) :
    auxBoundaryPerm rot edgeRev hpm hnd k =
      match edgeRev (Sum.inl k) with
      | Sum.inl k' => k'
      | Sum.inr d => auxBdry edgeRev hnd (rot d) := rfl

private lemma auxBoundaryPerm_symm_apply {n : ℕ} {D : Type} (rot : Perm D)
    (edgeRev : Perm (Fin (2 * n) ⊕ D)) (hpm : TauCeti.IsPerfectMatching edgeRev)
    (hnd : ∀ d : D, ¬ (edgeRev (Sum.inr d)).isRight) (k : Fin (2 * n)) :
    (auxBoundaryPerm rot edgeRev hpm hnd)⁻¹ k =
      match edgeRev (Sum.inl k) with
      | Sum.inl k' => k'
      | Sum.inr d => auxBdry edgeRev hnd (rot.symm d) := rfl

private lemma eulerChar_augRibbonGraphAux_iff {n : ℕ} (hn : n ≠ 0) (D : Type) [Fintype D]
    [DecidableEq D] (rot : Perm D) (edgeRev : Perm (Fin (2 * n) ⊕ D))
    (hpm : TauCeti.IsPerfectMatching edgeRev)
    (hnd : ∀ d : D, ¬ (edgeRev (Sum.inr d)).isRight) :
    (augRibbonGraphAux n D rot edgeRev hpm).eulerChar =
        2 * ((augRibbonGraphAux n D rot edgeRev hpm).componentCount : ℤ) ↔
      TauCeti.orbitCount (auxBoundaryPerm rot edgeRev hpm hnd) +
          TauCeti.orbitCount ((auxBoundaryPerm rot edgeRev hpm hnd)⁻¹ * finRotate (2 * n)) =
        2 * n + 1 := by
  classical
  let M := augRibbonGraphAux n D rot edgeRev hpm
  let σ := auxBoundaryPerm rot edgeRev hpm hnd
  have hm : 0 < 2 * n := by omega
  have hinv : Function.Involutive edgeRev := (TauCeti.isPerfectMatching_iff.mp hpm).1
  have hne : ∀ x, edgeRev x ≠ x := (TauCeti.isPerfectMatching_iff.mp hpm).2
  let k₀ : Fin (2 * n) := ⟨0, hm⟩
  have hsc_rot : ∀ k : Fin (2 * n), (finRotate (2 * n)).SameCycle k₀ k := fun k ↦
    ⟨k.val, by
      rw [zpow_natCast]; ext
      exact (finRotate_pow_val_of_lt k₀ k.val (by change 0 + k.val < 2 * n; omega)).trans
        (zero_add k.val)⟩
  have hC : M.componentCount = 1 := by
    rw [M.componentCount_def, Fintype.card_eq_one_iff]
    refine ⟨M.componentOf (Sum.inl k₀), fun c ↦ ?_⟩
    obtain ⟨z, rfl⟩ := M.componentOf_surjective c
    have hinl : ∀ k : Fin (2 * n), M.componentOf (Sum.inl k) = M.componentOf (Sum.inl k₀) :=
      fun k ↦ by
        obtain ⟨m, hm'⟩ := hsc_rot k
        have hpow := semiconj_zpow (f := fun x : Fin (2 * n) ↦ (Sum.inl x : M.D))
          (σ := (finRotate (2 * n))⁻¹) (τ := M.rot) (fun _ ↦ rfl) (-m) k₀
        rw [inv_zpow, zpow_neg, inv_inv, hm'] at hpow
        exact M.componentOf_eq_componentOf_iff.mpr
          ⟨⟨M.rot ^ (-m), Subgroup.zpow_mem _ M.rot_mem_monodromyGroup (-m)⟩, hpow.symm⟩
    rcases z with k | d
    · exact hinl k
    · have he := M.componentOf_edgeRev (Sum.inr d)
      change M.componentOf (edgeRev (Sum.inr d)) = M.componentOf (Sum.inr d) at he
      rw [edgeRev_inr_auxBdry edgeRev hnd d] at he; exact he.symm.trans (hinl _)
  have hV : M.vertexCount = 1 + TauCeti.orbitCount rot := by
    rw [M.vertexCount_eq_orbitCount]
    change TauCeti.orbitCount ((finRotate (2 * n))⁻¹.sumCongr rot) = _
    rw [orbitCount_sumCongr, Equiv.Perm.orbitCount_inv]
    have hne_fin : Nonempty (Fin (2 * n)) := ⟨k₀⟩
    rw [@TauCeti.orbitCount_eq_one_of_forall_sameCycle _ hne_fin _
      (fun x y ↦ (hsc_rot x).symm.trans (hsc_rot y))]
  let U : Fin (2 * n) → Prop := fun k ↦ (edgeRev (Sum.inl k)).isLeft = true
  have hU : ∀ k, U (σ k) ↔ U k := fun k ↦ by
    dsimp only [U, σ]; rw [auxBoundaryPerm_apply]
    cases h : edgeRev (Sum.inl k) with
    | inl k' =>
      dsimp only; rw [show edgeRev (Sum.inl k') = Sum.inl k from h ▸ hinv (Sum.inl k)]; rfl
    | inr d => dsimp only; rw [edgeRev_inl_auxBdry edgeRev hpm hnd (rot d)]; rfl
  let σU := σ.subtypePerm hU
  let σN := σ.subtypePerm (p := fun k ↦ ¬ U k) (fun k ↦ (hU k).not)
  have hσ_split : TauCeti.orbitCount σ = TauCeti.orbitCount σU + TauCeti.orbitCount σN := by
    have hcongr : (Equiv.sumCompl U).permCongr (σU.sumCongr σN) = σ :=
      Perm.ext ((Equiv.sumCompl U).surjective.forall.mpr fun z ↦ by
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rcases z with _ | _ <;> rfl)
    rw [← hcongr, Equiv.orbitCount_permCongr, orbitCount_sumCongr]
  have hσ_notU : TauCeti.orbitCount σN = TauCeti.orbitCount rot ∧
      Fintype.card {k : Fin (2 * n) // ¬ U k} = Fintype.card D := by
    let ψ : D ≃ {k : Fin (2 * n) // ¬ U k} := Equiv.ofBijective
      (fun d ↦ ⟨auxBdry edgeRev hnd d, by
        dsimp only [U]; rw [edgeRev_inl_auxBdry edgeRev hpm hnd d]; intro h; cases h⟩)
      ⟨fun d₁ d₂ h ↦ auxBdry_injective edgeRev hpm hnd (congrArg Subtype.val h),
        fun ⟨k, hk⟩ ↦ by
          cases h : edgeRev (Sum.inl k) with
          | inl _ => exact absurd (by dsimp only [U]; rw [h]; rfl) hk
          | inr d =>
            exact ⟨d, Subtype.ext (Sum.inl.inj
              ((edgeRev_inr_auxBdry edgeRev hnd d).symm.trans (h ▸ hinv (Sum.inl k))))⟩⟩
    have hψ : ψ.permCongr rot = σN :=
      Perm.ext (ψ.surjective.forall.mpr fun d ↦ Subtype.ext <| by
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        change auxBdry edgeRev hnd (rot d) = σ (ψ d).1
        have hψd : (ψ d).1 = auxBdry edgeRev hnd d := rfl
        rw [hψd]; dsimp only [σ]; rw [auxBoundaryPerm_apply, edgeRev_inl_auxBdry edgeRev hpm hnd d])
    exact ⟨by rw [← hψ, Equiv.orbitCount_permCongr], (Fintype.card_congr ψ).symm⟩
  have hσ_U : 2 * TauCeti.orbitCount σU = Fintype.card {k : Fin (2 * n) // U k} := by
    let MU : PaperLib.RibbonGraph.{0} :=
      { D := {k : Fin (2 * n) // U k}, fintypeD := inferInstance, decidableEqD := inferInstance
        rot := 1, edgeRev := σU
        isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr
          ⟨(fun x ↦ Subtype.ext <| by
              cases h : edgeRev (Sum.inl x.1) with
              | inl k' =>
                have hσx : σ x.1 = k' := by dsimp only [σ]; rw [auxBoundaryPerm_apply, h]
                have hσk' : σ k' = x.1 := by
                  dsimp only [σ]
                  rw [auxBoundaryPerm_apply,
                    show edgeRev (Sum.inl k') = Sum.inl x.1 from h ▸ hinv (Sum.inl x.1)]
                change σ (σ x.1) = x.1; rw [hσx, hσk']
              | inr _ => have hx := x.2; dsimp only [U] at hx; rw [h] at hx; cases hx),
            (fun x hx ↦ by
              have hval : σ x.1 = x.1 := congrArg Subtype.val hx
              cases h : edgeRev (Sum.inl x.1) with
              | inl _ =>
                dsimp only [σ] at hval; rw [auxBoundaryPerm_apply, h] at hval
                exact hne (Sum.inl x.1) (hval ▸ h)
              | inr _ => have hx2 := x.2; dsimp only [U] at hx2; rw [h] at hx2; cases hx2)⟩ }
    have h1 := MU.two_mul_edgeCount; rwa [MU.edgeCount_eq_orbitCount] at h1
  have hcard_compl : Fintype.card {k : Fin (2 * n) // U k} +
      Fintype.card {k : Fin (2 * n) // ¬ U k} = 2 * n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl U), Fintype.card_fin]
  have hE2 : 2 * M.edgeCount = 2 * n + Fintype.card D := by
    have h := M.two_mul_edgeCount
    change 2 * M.edgeCount = Fintype.card (Fin (2 * n) ⊕ D) at h
    rwa [Fintype.card_sum, Fintype.card_fin] at h
  have hF : M.faceCount = TauCeti.orbitCount (σ⁻¹ * finRotate (2 * n)) := by
    let isBdry : M.D → Prop := fun z ↦ Sum.isLeft z = true
    let φ : Fin (2 * n) ≃ {z : M.D // isBdry z} :=
      { toFun k := ⟨Sum.inl k, rfl⟩
        invFun := fun | ⟨Sum.inl k, _⟩ => k | ⟨Sum.inr _, hz⟩ => Bool.noConfusion hz
        left_inv _ := rfl
        right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, hz⟩ => Bool.noConfusion hz }
    have hfp_inr : ∀ d : D,
        M.facePerm (Sum.inr d : M.D) =
          (Sum.inl (finRotate (2 * n) (auxBdry edgeRev hnd d)) : M.D) := fun d ↦ by
      have hf := congrArg (fun τ : Perm M.D ↦ τ (Sum.inr d)) M.facePerm_eq_rot_inv_mul_edgeRev
      change M.facePerm (Sum.inr d) = ((finRotate (2 * n))⁻¹.sumCongr rot)⁻¹ (edgeRev (Sum.inr d))
        at hf
      rw [hf, edgeRev_inr_auxBdry edgeRev hnd d]
      change Sum.inl (((finRotate (2 * n))⁻¹)⁻¹ (auxBdry edgeRev hnd d)) = _; rw [inv_inv]
    have hfr : φ.permCongr (finRotate (2 * n) * σ⁻¹) = M.facePerm.firstReturn isBdry := by
      refine Perm.ext fun ⟨z, hz⟩ ↦ ?_; rcases z with k | _
      · apply Subtype.ext
        let xk : {z : M.D // isBdry z} := ⟨Sum.inl k, rfl⟩
        change (Sum.inl (finRotate (2 * n) (σ⁻¹ k)) : M.D) = (M.facePerm.firstReturn isBdry xk).1
        cases h : edgeRev (Sum.inl k) with
        | inl k' =>
          have hstep : M.facePerm xk.1 = (Sum.inl (finRotate (2 * n) k') : M.D) := by
            have hf := congrArg (fun τ : Perm M.D ↦ τ (Sum.inl k)) M.facePerm_eq_rot_inv_mul_edgeRev
            change M.facePerm (Sum.inl k) =
              ((finRotate (2 * n))⁻¹.sumCongr rot)⁻¹ (edgeRev (Sum.inl k)) at hf
            rw [hf, h]; change Sum.inl (((finRotate (2 * n))⁻¹)⁻¹ k') = _; rw [inv_inv]
          have hfr1 : (M.facePerm.firstReturn isBdry xk).1 = M.facePerm xk.1 :=
            congrArg Subtype.val (M.facePerm.firstReturn_apply_of_apply isBdry
              (x := xk) (by rw [hstep]; rfl))
          rw [hfr1, hstep]; dsimp only [σ]; rw [auxBoundaryPerm_symm_apply, h]
        | inr d =>
          have hstep1 : M.facePerm xk.1 = (Sum.inr (rot.symm d) : M.D) := by
            have hf := congrArg (fun τ : Perm M.D ↦ τ (Sum.inl k)) M.facePerm_eq_rot_inv_mul_edgeRev
            change M.facePerm (Sum.inl k) =
              ((finRotate (2 * n))⁻¹.sumCongr rot)⁻¹ (edgeRev (Sum.inl k)) at hf
            rw [hf, h]; rfl
          have hstep2 : (M.facePerm ^ 2) xk.1 =
              (Sum.inl (finRotate (2 * n) (auxBdry edgeRev hnd (rot.symm d))) : M.D) := by
            rw [sq, Perm.mul_apply, hstep1, hfp_inr]
          have hrt : M.facePerm.firstReturnTime isBdry xk = 2 := by
            rw [M.facePerm.firstReturnTime_eq_iff]
            refine ⟨by decide, by rw [hstep2]; rfl, fun m hm0 hm2 ↦ ?_⟩
            obtain rfl : m = 1 := by omega
            rw [pow_one, hstep1]; intro h1; cases h1
          rw [M.facePerm.coe_firstReturn_apply, hrt, hstep2]
          dsimp only [σ]; rw [auxBoundaryPerm_symm_apply, h]
      · exact Bool.noConfusion hz
    have horb : TauCeti.orbitCount M.facePerm =
        TauCeti.orbitCount (M.facePerm.firstReturn isBdry) := by
      let qmap : Quotient (Perm.SameCycle.setoid (M.facePerm.firstReturn isBdry)) →
          Quotient (Perm.SameCycle.setoid M.facePerm) :=
        Quotient.map Subtype.val fun x y h ↦ (M.facePerm.sameCycle_firstReturn_iff _).mp h
      have hbij : Function.Bijective qmap :=
        ⟨Quotient.ind₂ fun x y h ↦ Quotient.sound
            ((M.facePerm.sameCycle_firstReturn_iff _).mpr (Quotient.exact h)),
          Quotient.ind fun
            | Sum.inl k => ⟨⟦⟨Sum.inl k, rfl⟩⟧, rfl⟩
            | Sum.inr d => ⟨⟦⟨Sum.inl (finRotate (2 * n) (auxBdry edgeRev hnd d)), rfl⟩⟧,
                Quotient.sound ⟨-1, by
                  rw [zpow_neg_one]; exact Perm.inv_eq_iff_eq.mpr (hfp_inr d).symm⟩⟩⟩
      rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
      exact (Nat.card_congr (Equiv.ofBijective qmap hbij)).symm
    rw [M.faceCount_eq_orbitCount, horb, ← hfr, Equiv.orbitCount_permCongr,
      TauCeti.orbitCount_mul_comm]
  change M.eulerChar = 2 * (M.componentCount : ℤ) ↔
    TauCeti.orbitCount σ + TauCeti.orbitCount (σ⁻¹ * finRotate (2 * n)) = 2 * n + 1
  rw [M.eulerChar_def, hC, hV, hF]
  have h1 := hσ_notU.1; have h2 := hσ_notU.2; omega

private lemma boundaryPartition_eq_of_formPerm_auxBoundaryPerm {n : ℕ} {G : PreDiagram n}
    (hG : G.IsBasisPreDiagram)
    {P : Finpartition (Finset.univ : Finset (Fin (2 * n)))}
    (hform : P.formPerm =
      auxBoundaryPerm G.rot G.edgeRev G.isPerfectMatching_edgeRev (basisNotIsRight hG)) :
    G.boundaryPartition = P := by
  let σ := auxBoundaryPerm G.rot G.edgeRev G.isPerfectMatching_edgeRev (basisNotIsRight hG)
  apply Finpartition.ext_of_part; intro k _; ext l
  rw [← P.sameCycle_formPerm_iff (Finset.mem_univ k), hform]
  rcases part_boundaryPartition_dichotomy hG k with ⟨k', _, hrev, hp, _⟩ | ⟨d₀, _, hbd₀, hp, _⟩
  · rw [hp, Finset.mem_insert, Finset.mem_singleton]
    have hσk : σ k = k' := by dsimp only [σ]; rw [auxBoundaryPerm_apply, hrev]
    have hσk' : σ k' = k := by
      dsimp only [σ]
      rw [auxBoundaryPerm_apply,
        show G.edgeRev (Sum.inl k') = Sum.inl k from
          hrev ▸ G.innerRibbonGraph.edgeRev_apply_apply (Sum.inl k)]
    have hQ : ∀ z, (z = k ∨ z = k') → (σ z = k ∨ σ z = k') := by
      rintro z (rfl | rfl) <;> [exact Or.inr hσk; exact Or.inl hσk']
    have hQ_iff : ∀ z, (σ z = k ∨ σ z = k') ↔ (z = k ∨ z = k') := fun z ↦
      ⟨fun h ↦ by
          rcases h with hk1 | hk2
          · exact Or.inr (σ.injective (hk1.trans hσk'.symm))
          · exact Or.inl (σ.injective (hk2.trans hσk.symm)),
        hQ z⟩
    exact ⟨fun hl ↦ hl.elim (fun h ↦ h ▸ Perm.SameCycle.refl _ _)
        (fun h ↦ ⟨1, by rw [zpow_one, hσk, h]⟩),
      fun hsc ↦ (sameCycle_preserve (fun z ↦ z = k ∨ z = k') hQ_iff hsc).mp (Or.inl rfl)⟩
  · subst hbd₀; rw [hp, vertexBoundarySet_mk, Finset.mem_image]
    have hpow := semiconj_zpow (f := bdryOfDart hG) (σ := G.rot) (τ := σ) (fun d ↦ by
      dsimp only [σ]; rw [auxBoundaryPerm_apply, edgeRev_inl_bdryOfDart hG d]; rfl)
    exact ⟨fun ⟨d, hd, hbd⟩ ↦ let ⟨m, hm⟩ := G.rot.mem_permOrbit.mp hd
        ⟨m, (hpow m d₀).symm.trans (hm ▸ hbd)⟩,
      fun ⟨m, hm⟩ ↦ ⟨(G.rot ^ m) d₀, G.rot.mem_permOrbit.mpr ⟨m, rfl⟩, (hpow m d₀).trans hm⟩⟩

private lemma isNoncrossing_and_formPerm {n : ℕ} {G : PreDiagram n} (hG : G.IsBasisPreDiagram) :
    G.boundaryPartition.IsNoncrossing ∧
      G.boundaryPartition.formPerm =
        auxBoundaryPerm G.rot G.edgeRev G.isPerfectMatching_edgeRev (basisNotIsRight hG) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨Finpartition.isNoncrossing_iff.mpr fun _ _ _ _ a _ ↦ Fin.elim0 a,
      Perm.ext fun a ↦ Fin.elim0 a⟩
  · have hgeod := (eulerChar_augRibbonGraphAux_iff hn G.D G.rot G.edgeRev
      G.isPerfectMatching_edgeRev (basisNotIsRight hG)).mp G.isPlanar
    obtain ⟨π, hπ⟩ :=
      (TauCeti.NoncrossingPartition.orbitCount_add_orbitCount_inv_mul_finRotate_eq_iff
        (by omega : 2 * n ≠ 0)).mp hgeod
    have heq := boundaryPartition_eq_of_formPerm_auxBoundaryPerm hG hπ
    exact ⟨heq ▸ π.2, heq ▸ hπ⟩

theorem PreDiagram.IsBasisPreDiagram.isNoncrossing_boundaryPartition {n : ℕ} {G : PreDiagram n}
    (hG : G.IsBasisPreDiagram) : G.boundaryPartition.IsNoncrossing :=
  (isNoncrossing_and_formPerm hG).1

/-- For every chromatic basis diagram `b`, its boundary component partition is noncrossing. -/
theorem isNoncrossing_boundaryPartition {n : ℕ} (b : ChromaticBasisDiagram n) :
    b.1.boundaryPartition.IsNoncrossing := by
  obtain ⟨G, hG⟩ := b
  induction G using ChromaticDiagram.ind with
  | h P =>
    dsimp only; rw [ChromaticDiagram.boundaryPartition_mk]
    exact PreDiagram.IsBasisPreDiagram.isNoncrossing_boundaryPartition
      ((ChromaticDiagram.isBasisDiagram_mk_iff P).mp hG)

/-- The boundary partition mapping $\alpha : B_n \to P_{2n}$ sending a chromatic basis diagram to
its singleton-free noncrossing partition of `Fin (2 * n)`. -/
noncomputable def alpha (n : ℕ) (b : ChromaticBasisDiagram n) :
    SingletonFreeNoncrossingPartition (2 * n) :=
  ⟨⟨b.1.boundaryPartition, isNoncrossing_boundaryPartition b⟩, isSingletonFree_boundaryPartition b⟩

theorem alpha_def (n : ℕ) (b : ChromaticBasisDiagram n) :
    alpha n b =
      ⟨⟨b.1.boundaryPartition, isNoncrossing_boundaryPartition b⟩,
        isSingletonFree_boundaryPartition b⟩ := by rfl

@[simp]
theorem coe_alpha (n : ℕ) (b : ChromaticBasisDiagram n) :
    ((alpha n b).1 : Finpartition (Finset.univ : Finset (Fin (2 * n)))) =
      b.1.boundaryPartition := by rfl

private lemma bdryOfDart_rot_eq_formPerm {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram)
    (d : P.D) :
    bdryOfDart hP (P.rot d) = P.boundaryPartition.formPerm (bdryOfDart hP d) := by
  rw [(isNoncrossing_and_formPerm hP).2, auxBoundaryPerm_apply, edgeRev_inl_bdryOfDart hP d]; rfl

/-- **Star-Rotation Uniqueness**: in any basis pre-diagram `P`, the vertex rotation `P.rot` is
uniquely determined on boundary endpoints by the first return of `finRotate (2 * n)` to the
corresponding boundary block. -/
theorem bdryOfDart_rot_eq_firstReturn {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram)
    (d : P.D) :
    bdryOfDart hP (P.rot d) =
      ((finRotate (2 * n)).firstReturn
        (· ∈ P.boundaryPartition.part (bdryOfDart hP d))
        ⟨bdryOfDart hP d, P.boundaryPartition.mem_part (Finset.mem_univ _)⟩).1 :=
  (bdryOfDart_rot_eq_formPerm hP d).trans
    (formPerm_eq_firstReturn_finRotate P.boundaryPartition (bdryOfDart hP d))

end GeodesicPlanarity

/-! ### 3. Canonical Vertex Labeling, Adjacency Matrix, and Injectivity of $\alpha$ -/

section AdjacencyAndInjectivity

private lemma mem_range_bdryOfDart_iff {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram)
    (k : Fin (2 * n)) :
    (∃ d : P.D, bdryOfDart hP d = k) ↔ 3 ≤ (P.boundaryPartition.part k).card := by
  refine ⟨fun ⟨d, hd⟩ ↦ hd ▸ part_bdryOfDart_eq_vertexBoundarySet hP d ▸
    three_le_card_vertexBoundarySet hP _, fun hk ↦ ?_⟩
  rcases part_boundaryPartition_dichotomy hP k with ⟨_, _, _, _, hc⟩ | ⟨d, _, hbd, _, _⟩
  · omega
  · exact ⟨d, hbd⟩

/-- Two basis pre-diagrams with the same boundary partition are isotopic (`PreDiagram.Iso`). -/
theorem iso_of_boundaryPartition_eq {n : ℕ} {P₁ P₂ : PreDiagram n}
    (h₁ : P₁.IsBasisPreDiagram) (h₂ : P₂.IsBasisPreDiagram)
    (hpart : P₁.boundaryPartition = P₂.boundaryPartition) : Nonempty (P₁.Iso P₂) := by
  let S := {k : Fin (2 * n) // 3 ≤ (P₁.boundaryPartition.part k).card}
  let φ₁ : P₁.D ≃ S := Equiv.ofBijective
    (fun d ↦ ⟨bdryOfDart h₁ d, (mem_range_bdryOfDart_iff h₁ _).mp ⟨d, rfl⟩⟩)
    ⟨fun a b h ↦ bdryOfDart_injective h₁ (congrArg Subtype.val h),
      fun ⟨k, hk⟩ ↦ let ⟨d, hd⟩ := (mem_range_bdryOfDart_iff h₁ k).mpr hk; ⟨d, Subtype.ext hd⟩⟩
  let φ₂ : P₂.D ≃ S := Equiv.ofBijective
    (fun d ↦ ⟨bdryOfDart h₂ d, hpart ▸ (mem_range_bdryOfDart_iff h₂ _).mp ⟨d, rfl⟩⟩)
    ⟨fun a b h ↦ bdryOfDart_injective h₂ (congrArg Subtype.val h),
      fun ⟨k, hk⟩ ↦
        let ⟨d, hd⟩ := (mem_range_bdryOfDart_iff h₂ k).mpr (hpart ▸ hk); ⟨d, Subtype.ext hd⟩⟩
  let eD : P₁.D ≃ P₂.D := φ₁.trans φ₂.symm
  have hbd : ∀ d : P₁.D, bdryOfDart h₂ (eD d) = bdryOfDart h₁ d := fun d ↦
    congrArg Subtype.val (φ₂.apply_symm_apply (φ₁ d))
  obtain ⟨_, hiso₁, hcir₁, _⟩ := P₁.isBasisPreDiagram_iff.mp h₁
  obtain ⟨_, hiso₂, hcir₂, _⟩ := P₂.isBasisPreDiagram_iff.mp h₂
  refine ⟨{
    dartEquiv := eD
    isolatedEquiv := @Equiv.equivOfIsEmpty _ _ hiso₁ hiso₂
    circleEquiv := @Equiv.equivOfIsEmpty _ _ hcir₁ hcir₂
    map_rot := fun d ↦ bdryOfDart_injective h₂ <| by
      rw [hbd (P₁.rot d), bdryOfDart_rot_eq_formPerm h₁ d, bdryOfDart_rot_eq_formPerm h₂ (eD d),
        hbd d, hpart]
    map_edgeRev := fun x ↦ by
      rcases x with k | d
      · rcases part_boundaryPartition_dichotomy h₁ k with
          ⟨k', _, hrev₁, hp₁, hc₁⟩ | ⟨d, hrev₁, hbd₁, _, _⟩
        · have hp₂ : P₂.boundaryPartition.part k = {k, k'} := hpart ▸ hp₁
          have hc₂ : (P₂.boundaryPartition.part k).card = 2 := hpart ▸ hc₁
          rcases part_boundaryPartition_dichotomy h₂ k with
            ⟨k'', hne'', hrev₂, hp₂', _⟩ | ⟨_, _, _, _, hc3⟩
          · have hk'' : k'' = k' := by
              have hmem : k'' ∈ ({k, k'} : Finset (Fin (2 * n))) := by
                rw [← hp₂, hp₂']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              rcases Finset.mem_insert.mp hmem with heq | hmem'
              · exact absurd heq hne''
              · exact Finset.mem_singleton.mp hmem'
            subst hk''
            change ((Equiv.refl _).sumCongr eD) (P₁.edgeRev (Sum.inl k)) = P₂.edgeRev (Sum.inl k)
            rw [hrev₁, hrev₂]; rfl
          · omega
        · subst hbd₁
          change ((Equiv.refl _).sumCongr eD) (P₁.edgeRev (Sum.inl (bdryOfDart h₁ d))) =
            P₂.edgeRev (Sum.inl (bdryOfDart h₁ d))
          rw [hrev₁, ← hbd d, edgeRev_inl_bdryOfDart h₂ (eD d)]; rfl
      · change ((Equiv.refl _).sumCongr eD) (P₁.edgeRev (Sum.inr d)) = P₂.edgeRev (Sum.inr (eD d))
        rw [edgeRev_inr_eq_inl_bdryOfDart h₁ d, edgeRev_inr_eq_inl_bdryOfDart h₂ (eD d), hbd d]
        rfl }⟩

/-- Smallest-numbered boundary point attached to an active inner vertex `v`. -/
def vertexMinBoundaryPt {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram)
    (v : P.ActiveInnerVertex) : Fin (2 * n) :=
  (vertexBoundarySet hP v).min' (vertexBoundarySet_nonempty hP v)

theorem vertexMinBoundaryPt_mem {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram)
    (v : P.ActiveInnerVertex) : vertexMinBoundaryPt hP v ∈ vertexBoundarySet hP v :=
  Finset.min'_mem _ _

theorem part_vertexMinBoundaryPt {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram)
    (v : P.ActiveInnerVertex) :
    P.boundaryPartition.part (vertexMinBoundaryPt hP v) = vertexBoundarySet hP v :=
  part_eq_vertexBoundarySet_of_mem hP (vertexMinBoundaryPt_mem hP v)

theorem vertexMinBoundaryPt_injective {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram) :
    Function.Injective (vertexMinBoundaryPt hP) := fun v₁ v₂ h ↦
  vertexBoundarySet_injective hP
    ((part_vertexMinBoundaryPt hP v₁).symm.trans (h ▸ part_vertexMinBoundaryPt hP v₂))

private lemma image_vertexMinBoundaryPt_eq {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram) :
    Finset.univ.image (vertexMinBoundaryPt hP) =
      Finset.univ.filter fun k : Fin (2 * n) ↦
        3 ≤ (P.boundaryPartition.part k).card ∧ ∀ l ∈ P.boundaryPartition.part k, k ≤ l := by
  ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨hk3, hmin⟩ ↦ ?_⟩
  · subst hv; rw [part_vertexMinBoundaryPt hP v]
    exact ⟨three_le_card_vertexBoundarySet hP v, fun l hl ↦ Finset.min'_le _ l hl⟩
  · obtain ⟨d, rfl⟩ := (mem_range_bdryOfDart_iff hP k).mpr hk3
    refine ⟨Quotient.mk (Perm.SameCycle.setoid P.rot) d, ?_⟩
    have hp := part_bdryOfDart_eq_vertexBoundarySet hP d
    exact le_antisymm (Finset.min'_le _ _ (hp ▸ P.boundaryPartition.mem_part (Finset.mem_univ _)))
      (Finset.le_min' _ _ _ fun l hl ↦ hmin l (hp.symm ▸ hl))

/-- Canonical ordering of active inner vertices of a basis pre-diagram in strictly increasing order
of the smallest boundary point they connect to. -/
noncomputable def canonicalInnerVertexEquiv {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram) :
    Fin (Fintype.card P.ActiveInnerVertex) ≃ P.ActiveInnerVertex :=
  let S := Finset.univ.image (vertexMinBoundaryPt hP)
  have hS : S.card = Fintype.card P.ActiveInnerVertex := by
    rw [Finset.card_image_of_injective _ (vertexMinBoundaryPt_injective hP), Finset.card_univ]
  ((S.orderIsoOfFin hS).toEquiv).trans (Equiv.ofBijective
    (fun v ↦ ⟨vertexMinBoundaryPt hP v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
    ⟨fun v₁ v₂ h ↦ vertexMinBoundaryPt_injective hP (congrArg Subtype.val h),
      fun ⟨k, hk⟩ ↦ let ⟨v, _, hv⟩ := Finset.mem_image.mp hk; ⟨v, Subtype.ext hv⟩⟩).symm

theorem vertexMinBoundaryPt_canonicalInnerVertexEquiv {n : ℕ} {P : PreDiagram n}
    (hP : P.IsBasisPreDiagram) (i : Fin (Fintype.card P.ActiveInnerVertex)) :
    vertexMinBoundaryPt hP (canonicalInnerVertexEquiv hP i) =
      (Finset.univ.image (vertexMinBoundaryPt hP)).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ (vertexMinBoundaryPt_injective hP),
          Finset.card_univ]) i := by
  let S := Finset.univ.image (vertexMinBoundaryPt hP)
  have hS : S.card = Fintype.card P.ActiveInnerVertex := by
    rw [Finset.card_image_of_injective _ (vertexMinBoundaryPt_injective hP), Finset.card_univ]
  let eMin : P.ActiveInnerVertex ≃ S := Equiv.ofBijective
    (fun v ↦ ⟨vertexMinBoundaryPt hP v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
    ⟨fun v₁ v₂ h ↦ vertexMinBoundaryPt_injective hP (congrArg Subtype.val h),
      fun ⟨k, hk⟩ ↦ let ⟨v, _, hv⟩ := Finset.mem_image.mp hk; ⟨v, Subtype.ext hv⟩⟩
  exact (congrArg Subtype.val (eMin.apply_symm_apply ((S.orderIsoOfFin hS) i))).trans
    (Finset.coe_orderIsoOfFin_apply S hS i)

/-- The canonical inner-vertex equivalence orders active inner vertices strictly by their minimum
attached boundary point. -/
theorem strictMono_vertexMinBoundaryPt_canonicalInnerVertexEquiv {n : ℕ} {P : PreDiagram n}
    (hP : P.IsBasisPreDiagram) :
    StrictMono (fun i ↦ vertexMinBoundaryPt hP (canonicalInnerVertexEquiv hP i)) := by
  intro i j hij; dsimp only
  rw [vertexMinBoundaryPt_canonicalInnerVertexEquiv, vertexMinBoundaryPt_canonicalInnerVertexEquiv]
  exact ((Finset.univ.image (vertexMinBoundaryPt hP)).orderEmbOfFin _).strictMono hij

private noncomputable def canonicalVertexOf {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram) :
    Fin (2 * n) ⊕ Fin (Fintype.card P.ActiveInnerVertex) → P.innerRibbonGraph.Vertex
  | Sum.inl k => P.innerRibbonGraph.vertexOf (Sum.inl k)
  | Sum.inr i =>
    Quotient.lift (s := Perm.SameCycle.setoid P.rot)
      (fun d : P.D ↦ P.innerRibbonGraph.vertexOf (Sum.inr d))
      (fun d₁ _ ⟨m, hm⟩ ↦ P.innerRibbonGraph.vertexOf_eq_vertexOf_iff.mpr ⟨m,
        (semiconj_zpow (f := fun x : P.D ↦ (Sum.inr x : P.innerRibbonGraph.D))
          (σ := P.rot) (τ := P.innerRibbonGraph.rot) (fun _ ↦ rfl) m d₁).symm.trans
          (congrArg Sum.inr hm)⟩)
      (canonicalInnerVertexEquiv hP i)

private lemma innerVertexOf_eq_canonicalVertexOf_iff {n : ℕ} {P : PreDiagram n}
    (hP : P.IsBasisPreDiagram) (z : P.innerRibbonGraph.D) :
    (∀ k : Fin (2 * n),
        P.innerRibbonGraph.vertexOf z = canonicalVertexOf hP (Sum.inl k) ↔ z = Sum.inl k) ∧
      (∀ i : Fin (Fintype.card P.ActiveInnerVertex),
        P.innerRibbonGraph.vertexOf z = canonicalVertexOf hP (Sum.inr i) ↔
          ∃ d : P.D, z = Sum.inr d ∧
            Quotient.mk (Perm.SameCycle.setoid P.rot) d = canonicalInnerVertexEquiv hP i) := by
  have hpow_inl := semiconj_zpow (f := fun x : Fin (2 * n) ↦ (Sum.inl x : P.innerRibbonGraph.D))
    (σ := 1) (τ := P.innerRibbonGraph.rot) (fun _ ↦ rfl)
  have hpow_inr := semiconj_zpow (f := fun x : P.D ↦ (Sum.inr x : P.innerRibbonGraph.D))
    (σ := P.rot) (τ := P.innerRibbonGraph.rot) (fun _ ↦ rfl)
  refine ⟨fun k ↦ ⟨fun hv ↦ ?_, fun hz ↦ hz ▸ rfl⟩, fun i ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (P.innerRibbonGraph.vertexOf_eq_vertexOf_iff.mp hv).symm
    exact ha.symm.trans ((hpow_inl a k).symm.trans (by simp))
  · dsimp only [canonicalVertexOf]
    generalize canonicalInnerVertexEquiv hP i = v
    induction v using Quotient.inductionOn with
    | _ d₀ =>
      let z₀ : P.innerRibbonGraph.D := Sum.inr d₀
      change P.innerRibbonGraph.vertexOf z = P.innerRibbonGraph.vertexOf z₀ ↔ _
      rw [P.innerRibbonGraph.vertexOf_eq_vertexOf_iff]
      refine ⟨fun hsc ↦ ?_, fun ⟨d, hz, hd⟩ ↦ ?_⟩
      · obtain ⟨a, ha⟩ := hsc.symm
        exact ⟨(P.rot ^ a) d₀, ha.symm.trans (hpow_inr a d₀).symm,
          Quotient.sound (Perm.SameCycle.symm ⟨a, rfl⟩)⟩
      · subst hz; obtain ⟨a, ha⟩ := Quotient.exact hd
        exact ⟨a, (hpow_inr a d).symm.trans (congrArg Sum.inr ha)⟩

private noncomputable def preAdjMat {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram) :
    Matrix (Fin (2 * n) ⊕ Fin (Fintype.card P.ActiveInnerVertex))
      (Fin (2 * n) ⊕ Fin (Fintype.card P.ActiveInnerVertex)) ℕ :=
  Matrix.of fun x y ↦ by
    classical
    exact (Finset.univ.filter fun e : P.innerRibbonGraph.Edge ↦
      ∃ z : P.innerRibbonGraph.D, P.innerRibbonGraph.edgeOf z = e ∧
        P.innerRibbonGraph.vertexOf z = canonicalVertexOf hP x ∧
        P.innerRibbonGraph.vertexOf (P.innerRibbonGraph.edgeRev z) =
          canonicalVertexOf hP y).card

private lemma preAdjMat_symm {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram)
    (x y : Fin (2 * n) ⊕ Fin (Fintype.card P.ActiveInnerVertex)) :
    preAdjMat hP x y = preAdjMat hP y x := by
  classical
  dsimp only [preAdjMat, Matrix.of_apply]; congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨z, he, hx, hy⟩ ↦ ⟨P.innerRibbonGraph.edgeRev z,
      (P.innerRibbonGraph.edgeOf_edgeRev z).trans he, hy,
      by rw [P.innerRibbonGraph.edgeRev_apply_apply]; exact hx⟩,
    fun ⟨z, he, hy, hx⟩ ↦ ⟨P.innerRibbonGraph.edgeRev z,
      (P.innerRibbonGraph.edgeOf_edgeRev z).trans he, hx,
      by rw [P.innerRibbonGraph.edgeRev_apply_apply]; exact hy⟩⟩

private lemma preAdjMat_inl {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram)
    (k : Fin (2 * n)) (y : Fin (2 * n) ⊕ Fin (Fintype.card P.ActiveInnerVertex)) :
    preAdjMat hP (Sum.inl k) y =
      by classical exact if P.innerRibbonGraph.vertexOf (P.edgeRev (Sum.inl k)) =
          canonicalVertexOf hP y then 1 else 0 := by
  classical
  dsimp only [preAdjMat, Matrix.of_apply]
  split_ifs with hv
  · have hset : (Finset.univ.filter fun e : P.innerRibbonGraph.Edge ↦
        ∃ z : P.innerRibbonGraph.D, P.innerRibbonGraph.edgeOf z = e ∧
          P.innerRibbonGraph.vertexOf z = canonicalVertexOf hP (Sum.inl k) ∧
          P.innerRibbonGraph.vertexOf (P.innerRibbonGraph.edgeRev z) = canonicalVertexOf hP y) =
        {P.innerRibbonGraph.edgeOf (Sum.inl k)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨z, he, hz, _⟩ ↦ he.symm.trans
          (congrArg P.innerRibbonGraph.edgeOf
            ((innerVertexOf_eq_canonicalVertexOf_iff hP z).1 k |>.mp hz)),
        fun he ↦ ⟨Sum.inl k, he.symm, rfl, hv⟩⟩
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e _ ⟨z, -, hz, hrz⟩
    exact hv ((innerVertexOf_eq_canonicalVertexOf_iff hP z).1 k |>.mp hz ▸ hrz)

private lemma preAdjMat_entries {n : ℕ} {P : PreDiagram n} (hP : P.IsBasisPreDiagram) :
    (∀ k₁ k₂ : Fin (2 * n),
        preAdjMat hP (Sum.inl k₁) (Sum.inl k₂) =
          if (P.boundaryPartition.part k₁).card = 2 ∧ k₂ ∈ P.boundaryPartition.part k₁ ∧ k₁ ≠ k₂
          then 1 else 0) ∧
      (∀ (k : Fin (2 * n)) (i : Fin (Fintype.card P.ActiveInnerVertex)),
        preAdjMat hP (Sum.inl k) (Sum.inr i) =
          if k ∈ vertexBoundarySet hP (canonicalInnerVertexEquiv hP i) then 1 else 0) ∧
      (∀ (i : Fin (Fintype.card P.ActiveInnerVertex)) (k : Fin (2 * n)),
        preAdjMat hP (Sum.inr i) (Sum.inl k) =
          if k ∈ vertexBoundarySet hP (canonicalInnerVertexEquiv hP i) then 1 else 0) ∧
      (∀ i j : Fin (Fintype.card P.ActiveInnerVertex),
        preAdjMat hP (Sum.inr i) (Sum.inr j) = 0) := by
  classical
  have hl_r : ∀ (k : Fin (2 * n)) (i : Fin (Fintype.card P.ActiveInnerVertex)),
      preAdjMat hP (Sum.inl k) (Sum.inr i) =
        if k ∈ vertexBoundarySet hP (canonicalInnerVertexEquiv hP i) then 1 else 0 := fun k i ↦ by
    rw [preAdjMat_inl hP k (Sum.inr i)]
    have hiff : P.innerRibbonGraph.vertexOf (P.edgeRev (Sum.inl k)) =
        canonicalVertexOf hP (Sum.inr i) ↔
        k ∈ vertexBoundarySet hP (canonicalInnerVertexEquiv hP i) := by
      rw [(innerVertexOf_eq_canonicalVertexOf_iff hP (P.edgeRev (Sum.inl k))).2 i]
      generalize canonicalInnerVertexEquiv hP i = v
      induction v using Quotient.inductionOn with
      | _ d₀ =>
        rw [vertexBoundarySet_mk, Finset.mem_image]
        refine ⟨fun ⟨d, hrev, hq⟩ ↦ ⟨d, P.rot.mem_permOrbit.mpr (Quotient.exact hq).symm, ?_⟩,
          fun ⟨d, hd, hbd⟩ ↦ ⟨d, hbd ▸ edgeRev_inl_bdryOfDart hP d,
            Quotient.sound (P.rot.mem_permOrbit.mp hd).symm⟩⟩
        exact Sum.inl.inj ((edgeRev_inr_eq_inl_bdryOfDart hP d).symm.trans
          (hrev ▸ P.innerRibbonGraph.edgeRev_apply_apply (Sum.inl k)))
    split_ifs <;> tauto
  refine ⟨fun k₁ k₂ ↦ ?_, hl_r, fun i k ↦ (preAdjMat_symm hP _ _).trans (hl_r k i), fun i j ↦ ?_⟩
  · rw [preAdjMat_inl hP k₁ (Sum.inl k₂)]
    have hiff : P.innerRibbonGraph.vertexOf (P.edgeRev (Sum.inl k₁)) =
        canonicalVertexOf hP (Sum.inl k₂) ↔
        (P.boundaryPartition.part k₁).card = 2 ∧ k₂ ∈ P.boundaryPartition.part k₁ ∧ k₁ ≠ k₂ := by
      rw [(innerVertexOf_eq_canonicalVertexOf_iff hP (P.edgeRev (Sum.inl k₁))).1 k₂]
      rcases part_boundaryPartition_dichotomy hP k₁ with
        ⟨k', hne, hrev, hp, hc⟩ | ⟨_, hrev, _, _, hc⟩
      · rw [hrev, hc, hp]
        refine ⟨fun h ↦ ⟨rfl, by simp [Sum.inl.inj h], (Sum.inl.inj h ▸ hne).symm⟩,
          fun ⟨_, hmem, hne12⟩ ↦ congrArg Sum.inl ?_⟩
        rcases Finset.mem_insert.mp hmem with h12 | h2
        · exact absurd h12.symm hne12
        · exact (Finset.mem_singleton.mp h2).symm
      · rw [hrev]; exact ⟨(fun h ↦ by cases h), fun ⟨hc2, _⟩ ↦ by omega⟩
    split_ifs <;> tauto
  · dsimp only [preAdjMat, Matrix.of_apply]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e _ ⟨z, -, hz, hrz⟩
    obtain ⟨d, rfl, _⟩ := (innerVertexOf_eq_canonicalVertexOf_iff hP z).2 i |>.mp hz
    obtain ⟨d', hd', _⟩ := (innerVertexOf_eq_canonicalVertexOf_iff hP _).2 j |>.mp hrz
    change P.edgeRev (Sum.inr d) = Sum.inr d' at hd'
    rw [edgeRev_inr_eq_inl_bdryOfDart hP d] at hd'; cases hd'

private lemma sigma_matrix_ext {n r₁ r₂ : ℕ}
    {A₁ : Matrix (Fin (2 * n) ⊕ Fin r₁) (Fin (2 * n) ⊕ Fin r₁) ℕ}
    {A₂ : Matrix (Fin (2 * n) ⊕ Fin r₂) (Fin (2 * n) ⊕ Fin r₂) ℕ} (hr : r₁ = r₂)
    (hA : ∀ x y, A₁ x y = A₂ (((Equiv.refl _).sumCongr (finCongr hr)) x)
      (((Equiv.refl _).sumCongr (finCongr hr)) y)) :
    (⟨r₁, A₁⟩ : Σ r, Matrix (Fin (2 * n) ⊕ Fin r) (Fin (2 * n) ⊕ Fin r) ℕ) = ⟨r₂, A₂⟩ := by
  subst hr; congr 1; ext (k₁ | i₁) (k₂ | i₂) <;> exact hA _ _

private lemma sigma_matrix_congr {n r₁ r₂ : ℕ}
    {A₁ : Matrix (Fin (2 * n) ⊕ Fin r₁) (Fin (2 * n) ⊕ Fin r₁) ℕ}
    {A₂ : Matrix (Fin (2 * n) ⊕ Fin r₂) (Fin (2 * n) ⊕ Fin r₂) ℕ}
    (h : (⟨r₁, A₁⟩ : Σ r, Matrix (Fin (2 * n) ⊕ Fin r) (Fin (2 * n) ⊕ Fin r) ℕ) = ⟨r₂, A₂⟩)
    (x y : Fin (2 * n) ⊕ Fin r₁) :
    A₁ x y = A₂ (((Equiv.refl _).sumCongr (finCongr (congrArg Sigma.fst h))) x)
      (((Equiv.refl _).sumCongr (finCongr (congrArg Sigma.fst h))) y) := by
  cases h; rcases x with _ | _ <;> rcases y with _ | _ <;> rfl

private lemma sigma_preAdjMat_eq_of_boundaryPartition_eq {n : ℕ} {P₁ P₂ : PreDiagram n}
    (h₁ : P₁.IsBasisPreDiagram) (h₂ : P₂.IsBasisPreDiagram)
    (hpart : P₁.boundaryPartition = P₂.boundaryPartition) :
    (⟨Fintype.card P₁.ActiveInnerVertex, preAdjMat h₁⟩ :
        Σ r, Matrix (Fin (2 * n) ⊕ Fin r) (Fin (2 * n) ⊕ Fin r) ℕ) =
      ⟨Fintype.card P₂.ActiveInnerVertex, preAdjMat h₂⟩ := by
  have hS_eq : Finset.univ.image (vertexMinBoundaryPt h₁) =
      Finset.univ.image (vertexMinBoundaryPt h₂) := by
    rw [image_vertexMinBoundaryPt_eq h₁, image_vertexMinBoundaryPt_eq h₂]; simp [hpart]
  have hcard₁ : (Finset.univ.image (vertexMinBoundaryPt h₁)).card =
      Fintype.card P₁.ActiveInnerVertex := by
    rw [Finset.card_image_of_injective _ (vertexMinBoundaryPt_injective h₁), Finset.card_univ]
  have hcard₂ : (Finset.univ.image (vertexMinBoundaryPt h₂)).card =
      Fintype.card P₂.ActiveInnerVertex := by
    rw [Finset.card_image_of_injective _ (vertexMinBoundaryPt_injective h₂), Finset.card_univ]
  have hr : Fintype.card P₁.ActiveInnerVertex = Fintype.card P₂.ActiveInnerVertex :=
    hcard₁.symm.trans (congrArg Finset.card hS_eq |>.trans hcard₂)
  have hvset : ∀ i : Fin (Fintype.card P₁.ActiveInnerVertex),
      vertexBoundarySet h₁ (canonicalInnerVertexEquiv h₁ i) =
        vertexBoundarySet h₂ (canonicalInnerVertexEquiv h₂ (finCongr hr i)) := fun i ↦ by
    rw [← part_vertexMinBoundaryPt h₁, ← part_vertexMinBoundaryPt h₂, hpart]; congr 1
    rw [vertexMinBoundaryPt_canonicalInnerVertexEquiv h₁ i,
      vertexMinBoundaryPt_canonicalInnerVertexEquiv h₂ (finCongr hr i)]
    have hEmb : ∀ (A B : Finset (Fin (2 * n))) (r₁ r₂ : ℕ) (hA : A.card = r₁) (hB : B.card = r₂)
        (hAB : A = B) (hr' : r₁ = r₂) (j : Fin r₁),
        A.orderEmbOfFin hA j = B.orderEmbOfFin hB (finCongr hr' j) := by
      intro A B r₁ r₂ hA hB hAB hr' j; subst hAB; subst hr'; rfl
    exact hEmb _ _ _ _ _ _ hS_eq hr i
  obtain ⟨e₁_ll, e₁_lr, e₁_rl, e₁_rr⟩ := preAdjMat_entries h₁
  obtain ⟨e₂_ll, e₂_lr, e₂_rl, e₂_rr⟩ := preAdjMat_entries h₂
  refine sigma_matrix_ext hr ?_
  rintro (k₁ | i₁) (k₂ | i₂)
  · change preAdjMat h₁ (Sum.inl k₁) (Sum.inl k₂) = preAdjMat h₂ (Sum.inl k₁) (Sum.inl k₂)
    rw [e₁_ll k₁ k₂, e₂_ll k₁ k₂, hpart]
  · change preAdjMat h₁ (Sum.inl k₁) (Sum.inr i₂) =
      preAdjMat h₂ (Sum.inl k₁) (Sum.inr (finCongr hr i₂))
    rw [e₁_lr k₁ i₂, e₂_lr k₁ (finCongr hr i₂)]; split_ifs <;> simp_all [hvset i₂]
  · change preAdjMat h₁ (Sum.inr i₁) (Sum.inl k₂) =
      preAdjMat h₂ (Sum.inr (finCongr hr i₁)) (Sum.inl k₂)
    rw [e₁_rl i₁ k₂, e₂_rl (finCongr hr i₁) k₂]; split_ifs <;> simp_all [hvset i₁]
  · exact (e₁_rr i₁ i₂).trans (e₂_rr (finCongr hr i₁) (finCongr hr i₂)).symm

/-- Canonical labeled adjacency matrix of a chromatic basis diagram `b`, indexed by the `2 * n`
counterclockwise boundary points followed by the canonically ordered active inner vertices, with
entry `(x, y)` counting edges between vertices `x` and `y` in `innerRibbonGraph`. -/
noncomputable def canonicalAdjacencyMatrix {n : ℕ} (b : ChromaticBasisDiagram n) :
    Σ r : ℕ, Matrix (Fin (2 * n) ⊕ Fin r) (Fin (2 * n) ⊕ Fin r) ℕ :=
  ChromaticDiagram.lift
    (fun P ↦ by classical exact
      if hP : P.IsBasisPreDiagram then ⟨Fintype.card P.ActiveInnerVertex, preAdjMat hP⟩
      else ⟨0, 0⟩)
    (fun P₁ P₂ e ↦ by
      classical
      split_ifs with h₁ h₂ h₂
      · exact sigma_preAdjMat_eq_of_boundaryPartition_eq h₁ h₂ e.boundaryPartition_eq
      · exact absurd (e.isBasisPreDiagram_iff.mp h₁) h₂
      · exact absurd (e.isBasisPreDiagram_iff.mpr h₂) h₁
      · rfl)
    b.1

private lemma canonicalAdjacencyMatrix_mk {n : ℕ} {P : PreDiagram n}
    (hG : (ChromaticDiagram.mk P).IsBasisDiagram) :
    canonicalAdjacencyMatrix ⟨ChromaticDiagram.mk P, hG⟩ =
      ⟨Fintype.card P.ActiveInnerVertex,
        preAdjMat ((ChromaticDiagram.isBasisDiagram_mk_iff P).mp hG)⟩ := by
  classical
  dsimp only [canonicalAdjacencyMatrix]; rw [ChromaticDiagram.lift_mk]
  split_ifs with h
  · rfl
  · exact absurd ((ChromaticDiagram.isBasisDiagram_mk_iff P).mp hG) h

@[simp]
theorem fst_canonicalAdjacencyMatrix_mk {n : ℕ} {P : PreDiagram n}
    (hG : (ChromaticDiagram.mk P).IsBasisDiagram) :
    (canonicalAdjacencyMatrix ⟨ChromaticDiagram.mk P, hG⟩).1 = Fintype.card P.ActiveInnerVertex :=
  congrArg Sigma.fst (canonicalAdjacencyMatrix_mk hG)

/-- Two chromatic basis diagrams in $B_n$ are equal (isotopic) if and only if their canonical
adjacency matrices coincide. -/
theorem canonicalAdjacencyMatrix_eq_iff {n : ℕ} {b₁ b₂ : ChromaticBasisDiagram n} :
    b₁ = b₂ ↔ canonicalAdjacencyMatrix b₁ = canonicalAdjacencyMatrix b₂ := by
  refine ⟨congrArg canonicalAdjacencyMatrix, fun hmat ↦ ?_⟩
  obtain ⟨G₁, hG₁⟩ := b₁; obtain ⟨G₂, hG₂⟩ := b₂
  induction G₁ using ChromaticDiagram.ind with | h P₁ =>
  induction G₂ using ChromaticDiagram.ind with | h P₂ =>
  have hp₁ := (ChromaticDiagram.isBasisDiagram_mk_iff P₁).mp hG₁
  have hp₂ := (ChromaticDiagram.isBasisDiagram_mk_iff P₂).mp hG₂
  apply Subtype.ext
  change ChromaticDiagram.mk P₁ = ChromaticDiagram.mk P₂
  rw [ChromaticDiagram.mk_eq_mk_iff]
  apply iso_of_boundaryPartition_eq hp₁ hp₂
  rw [canonicalAdjacencyMatrix_mk hG₁, canonicalAdjacencyMatrix_mk hG₂] at hmat
  have hr : Fintype.card P₁.ActiveInnerVertex = Fintype.card P₂.ActiveInnerVertex :=
    congrArg Sigma.fst hmat
  have hentry := sigma_matrix_congr hmat
  obtain ⟨e₁_ll, e₁_lr, _, _⟩ := preAdjMat_entries hp₁
  obtain ⟨e₂_ll, e₂_lr, _, _⟩ := preAdjMat_entries hp₂
  apply Finpartition.ext_of_part; intro k _
  rcases part_boundaryPartition_dichotomy hp₁ k with
    ⟨k', hne, _, hp_k, hc₁⟩ | ⟨d, _, hbd, hp_k, _⟩
  · have h1 : preAdjMat hp₁ (Sum.inl k) (Sum.inl k') = 1 := by
      rw [e₁_ll]; exact ite_eq_left_iff.mpr fun h ↦
        (h ⟨hc₁, hp_k ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k'), hne.symm⟩).elim
    have h2 : preAdjMat hp₂ (Sum.inl k) (Sum.inl k') = 1 :=
      (hentry (Sum.inl k) (Sum.inl k')).symm.trans h1
    rw [e₂_ll] at h2; split_ifs at h2 with hcond
    obtain ⟨_, hmem₂, hne₂⟩ := hcond
    have hsub : {k, k'} ⊆ P₂.boundaryPartition.part k := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with hxk | hx'
      · rw [hxk]; exact P₂.boundaryPartition.mem_part (Finset.mem_univ k)
      · rw [Finset.mem_singleton.mp hx']; exact hmem₂
    have hle2 : (P₂.boundaryPartition.part k).card ≤ ({k, k'} : Finset (Fin (2 * n))).card := by
      rw [Finset.card_pair hne₂]; omega
    exact hp_k.trans (Finset.eq_of_subset_of_card_le hsub hle2)
  · subst hbd
    let i := (canonicalInnerVertexEquiv hp₁).symm (Quotient.mk (Perm.SameCycle.setoid P₁.rot) d)
    have hi : canonicalInnerVertexEquiv hp₁ i = Quotient.mk (Perm.SameCycle.setoid P₁.rot) d :=
      (canonicalInnerVertexEquiv hp₁).apply_symm_apply _
    have hv_eq : vertexBoundarySet hp₁ (canonicalInnerVertexEquiv hp₁ i) =
        vertexBoundarySet hp₂ (canonicalInnerVertexEquiv hp₂ (finCongr hr i)) := by
      ext l
      have hl : preAdjMat hp₁ (Sum.inl l) (Sum.inr i) =
          preAdjMat hp₂ (Sum.inl l) (Sum.inr (finCongr hr i)) := hentry (Sum.inl l) (Sum.inr i)
      rw [e₁_lr, e₂_lr] at hl; split_ifs at hl <;> tauto
    have hmem₂ : bdryOfDart hp₁ d ∈
        vertexBoundarySet hp₂ (canonicalInnerVertexEquiv hp₂ (finCongr hr i)) := by
      rw [← hv_eq, hi, vertexBoundarySet_mk]
      exact Finset.mem_image_of_mem _ (P₁.rot.self_mem_permOrbit d)
    rw [hp_k, ← hi, hv_eq, part_eq_vertexBoundarySet_of_mem hp₂ hmem₂]

/-- The boundary partition mapping $\alpha : B_n \to P_{2n}$ is injective. -/
theorem alpha_injective (n : ℕ) : Function.Injective (alpha n) := by
  intro ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩ hα
  have hpart : G₁.boundaryPartition = G₂.boundaryPartition := congrArg (fun p ↦ p.1.1) hα
  induction G₁ using ChromaticDiagram.ind with | h P₁ =>
  induction G₂ using ChromaticDiagram.ind with | h P₂ =>
  rw [ChromaticDiagram.boundaryPartition_mk, ChromaticDiagram.boundaryPartition_mk] at hpart
  exact Subtype.ext (ChromaticDiagram.mk_eq_mk_iff.mpr (iso_of_boundaryPartition_eq
    ((ChromaticDiagram.isBasisDiagram_mk_iff P₁).mp hG₁)
    ((ChromaticDiagram.isBasisDiagram_mk_iff P₂).mp hG₂) hpart))

end AdjacencyAndInjectivity

/-! ### 4. Explicit Inverse $\beta : P_{2n} \to B_n$, Bijectivity, and Cardinality -/

section InverseAndCardinality

private lemma formPerm_pair_spec {m : ℕ} {P : Finpartition (Finset.univ : Finset (Fin m))}
    {k : Fin m} (hcard : (P.part k).card = 2) :
    P.formPerm k ≠ k ∧ P.part k = {k, P.formPerm k} ∧ P.formPerm (P.formPerm k) = k := by
  have hne : P.formPerm k ≠ k := fun h ↦ by
    have hle := P.formPerm_apply_eq_self_iff.mp h; omega
  have hmem : P.formPerm k ∈ P.part k := P.formPerm_apply_mem_part (Finset.mem_univ k)
  have hsub : {k, P.formPerm k} ⊆ P.part k := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with hxk | hx'
    · rw [hxk]; exact P.mem_part (Finset.mem_univ k)
    · rw [Finset.mem_singleton.mp hx']; exact hmem
  have hpair : P.part k = {k, P.formPerm k} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne.symm]; omega)).symm
  have hmem2 : P.formPerm (P.formPerm k) ∈ P.part k := by
    rw [← P.part_formPerm_apply k]; exact P.formPerm_apply_mem_part (Finset.mem_univ _)
  have hne2 : P.formPerm (P.formPerm k) ≠ P.formPerm k := fun h ↦ by
    have hle := P.formPerm_apply_eq_self_iff.mp h; rw [P.part_formPerm_apply k] at hle; omega
  rw [hpair] at hmem2
  exact ⟨hne, hpair, (Finset.mem_insert.mp hmem2).elim id fun h ↦
    absurd (Finset.mem_singleton.mp h) hne2⟩

theorem betaRot_left_inv {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n))
    (d : {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}) :
    let y := (finRotate (2 * n)).firstReturn (· ∈ π.1.1.part (π.1.1.formPerm.symm d.1))
      ⟨π.1.1.formPerm.symm d.1, π.1.1.mem_part (Finset.mem_univ _)⟩
    (⟨y.1, ((π.1.1.mem_part_iff_part_eq_part (Finset.mem_univ y.1)
      (Finset.mem_univ _)).mp y.2).symm ▸
        (π.1.1.part_formPerm_symm_apply d.1).symm ▸ d.2⟩ :
      {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}) = d := Subtype.ext <| by
  dsimp only
  rw [← formPerm_eq_firstReturn_finRotate π.1.1 (π.1.1.formPerm.symm d.1),
    π.1.1.formPerm.apply_symm_apply]

theorem betaRot_right_inv {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n))
    (d : {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}) :
    let y := (finRotate (2 * n)).firstReturn (· ∈ π.1.1.part d.1)
      ⟨d.1, π.1.1.mem_part (Finset.mem_univ d.1)⟩
    (⟨π.1.1.formPerm.symm y.1, (π.1.1.part_formPerm_symm_apply y.1).symm ▸
      ((π.1.1.mem_part_iff_part_eq_part (Finset.mem_univ y.1)
        (Finset.mem_univ d.1)).mp y.2).symm ▸ d.2⟩ :
      {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}) = d := Subtype.ext <| by
  dsimp only
  rw [← formPerm_eq_firstReturn_finRotate π.1.1 d.1, π.1.1.formPerm.symm_apply_apply]

/-- Cyclic rotation of interior darts induced by `finRotate (2 * n)` on blocks of size $\ge 3$. -/
@[expose] def betaRot {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) :
    Perm {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card} where
  toFun d :=
    let y := (finRotate (2 * n)).firstReturn (· ∈ π.1.1.part d.1)
      ⟨d.1, π.1.1.mem_part (Finset.mem_univ d.1)⟩
    ⟨y.1, ((π.1.1.mem_part_iff_part_eq_part (Finset.mem_univ y.1)
      (Finset.mem_univ d.1)).mp y.2).symm ▸ d.2⟩
  invFun d :=
    ⟨π.1.1.formPerm.symm d.1, (π.1.1.part_formPerm_symm_apply d.1).symm ▸ d.2⟩
  left_inv := betaRot_right_inv π
  right_inv := betaRot_left_inv π

/-- Underlying half-edge reversal map on `Fin (2 * n) ⊕ {k // 3 ≤ (π.1.1.part k).card}` for
`betaPreDiagram`. -/
@[expose] def betaEdgeRevFun {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) :
    Fin (2 * n) ⊕ {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card} →
      Fin (2 * n) ⊕ {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}
  | Sum.inr d => Sum.inl d.1
  | Sum.inl k =>
    if hk : 3 ≤ (π.1.1.part k).card then Sum.inr ⟨k, hk⟩ else Sum.inl (π.1.1.formPerm k)

@[simp]
theorem betaEdgeRevFun_inl {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n))
    (k : Fin (2 * n)) :
    betaEdgeRevFun π (Sum.inl k) =
      if hk : 3 ≤ (π.1.1.part k).card then Sum.inr ⟨k, hk⟩
      else Sum.inl (π.1.1.formPerm k) := rfl

theorem involutive_betaEdgeRevFun {n : ℕ}
    (π : SingletonFreeNoncrossingPartition (2 * n)) :
    Function.Involutive (betaEdgeRevFun π) ∧ ∀ x, betaEdgeRevFun π x ≠ x := by
  have hge2 : ∀ k : Fin (2 * n), 2 ≤ (π.1.1.part k).card := fun k ↦
    π.two_le_card (π.1.1.part_mem.mpr (Finset.mem_univ k))
  refine ⟨?_, ?_⟩
  · rintro (k | ⟨k, hk⟩)
    · dsimp only [betaEdgeRevFun]; split_ifs with hk
      · rfl
      · have hcard : (π.1.1.part k).card = 2 := by have := hge2 k; omega
        dsimp only [betaEdgeRevFun]; split_ifs with hk'
        · exfalso; rw [π.1.1.part_formPerm_apply k] at hk'; exact hk hk'
        · exact congrArg Sum.inl (formPerm_pair_spec hcard).2.2
    · dsimp only [betaEdgeRevFun]; split_ifs; rfl
  · rintro (k | _) h
    · dsimp only [betaEdgeRevFun] at h; split_ifs at h with hk
      exact (formPerm_pair_spec (by have := hge2 k; omega)).1 (Sum.inl.inj h)
    · nomatch h

/-- Half-edge reversal involution of `betaPreDiagram π`. -/
@[expose] def betaEdgeRev {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) :
    Perm (Fin (2 * n) ⊕ {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}) where
  toFun := betaEdgeRevFun π
  invFun := betaEdgeRevFun π
  left_inv := (involutive_betaEdgeRevFun π).1
  right_inv := (involutive_betaEdgeRevFun π).1

theorem betaEdgeRev_apply {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n))
    (x : Fin (2 * n) ⊕ {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}) :
    betaEdgeRev π x = betaEdgeRevFun π x := rfl

theorem isPerfectMatching_betaEdgeRev {n : ℕ}
    (π : SingletonFreeNoncrossingPartition (2 * n)) :
    TauCeti.IsPerfectMatching (betaEdgeRev π) :=
  TauCeti.isPerfectMatching_iff.mpr
    ⟨(involutive_betaEdgeRevFun π).1, (involutive_betaEdgeRevFun π).2⟩

theorem betaPreDiagram_isPlanar {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) :
    (augRibbonGraphAux n {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}
      (betaRot π) (betaEdgeRev π) (isPerfectMatching_betaEdgeRev π)).eulerChar =
    2 * ((augRibbonGraphAux n {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}
      (betaRot π) (betaEdgeRev π)
      (isPerfectMatching_betaEdgeRev π)).componentCount : ℤ) := by
  let P : Finpartition (Finset.univ : Finset (Fin (2 * n))) := π.1.1
  let D := {k : Fin (2 * n) // 3 ≤ (P.part k).card}
  rcases eq_or_ne n 0 with rfl | hn
  · let M := augRibbonGraphAux 0 D (betaRot π) (betaEdgeRev π) (isPerfectMatching_betaEdgeRev π)
    have hempty : IsEmpty M.D := ⟨fun | Sum.inl k => Fin.elim0 k | Sum.inr d => Fin.elim0 d.1⟩
    have hV : M.vertexCount = 0 := @Fintype.card_eq_zero _ _ ⟨Quotient.ind hempty.elim⟩
    have hE : M.edgeCount = 0 := @Fintype.card_eq_zero _ _ ⟨Quotient.ind hempty.elim⟩
    have hF : M.faceCount = 0 := @Fintype.card_eq_zero _ _ ⟨Quotient.ind hempty.elim⟩
    have hC : M.componentCount = 0 := by
      rw [M.componentCount_def]; exact @Fintype.card_eq_zero _ _ ⟨Quotient.ind hempty.elim⟩
    rw [M.eulerChar_def, hV, hE, hF, hC]; rfl
  · have hnd : ∀ d : D, ¬ ((betaEdgeRev π) (Sum.inr d)).isRight := fun _ h ↦ by cases h
    rw [eulerChar_augRibbonGraphAux_iff hn D (betaRot π) (betaEdgeRev π)
      (isPerfectMatching_betaEdgeRev π) hnd]
    have hσ : auxBoundaryPerm (betaRot π) (betaEdgeRev π)
        (isPerfectMatching_betaEdgeRev π) hnd = P.formPerm := by
      refine Perm.ext fun k ↦ ?_; rw [auxBoundaryPerm_apply, betaEdgeRev_apply]
      dsimp only [betaEdgeRevFun]; split_ifs with hk
      · dsimp only
        have haux : ∀ d : D, auxBdry (betaEdgeRev π) hnd d = d.1 := fun d ↦
          Sum.inl.inj (edgeRev_inr_auxBdry (betaEdgeRev π) hnd d).symm
        rw [haux]; exact (formPerm_eq_firstReturn_finRotate P k).symm
      · rfl
    rw [hσ]
    exact TauCeti.NoncrossingPartition.orbitCount_formPerm_add_orbitCount_inv_mul_finRotate
      (by omega : 2 * n ≠ 0) π.1

/-- Explicit planar basis pre-diagram constructed from a singleton-free noncrossing partition `π`
of `Fin (2 * n)`, placing one boundary-star inner vertex on each block of size `≥ 3` and a direct
strand on each block of size `2`. -/
@[expose] def betaPreDiagram {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) :
    PreDiagram n where
  D := {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := betaRot π
  edgeRev := betaEdgeRev π
  isPerfectMatching_edgeRev := isPerfectMatching_betaEdgeRev π
  isolatedVertices := PEmpty
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := PEmpty
  fintypeCircles := inferInstance
  decidableEqCircles := inferInstance
  isPlanar := betaPreDiagram_isPlanar π

theorem image_permOrbit_betaPreDiagram {n : ℕ}
    (π : SingletonFreeNoncrossingPartition (2 * n)) (d : (betaPreDiagram π).D) :
    ((betaPreDiagram π).rot.permOrbit d).image Subtype.val = π.1.1.part d.1 := by
  let P : Finpartition (Finset.univ : Finset (Fin (2 * n))) := π.1.1
  have hpow := semiconj_zpow (f := (Subtype.val : (betaPreDiagram π).D → Fin (2 * n)))
    (σ := (betaPreDiagram π).rot) (τ := P.formPerm)
    (fun x ↦ (formPerm_eq_firstReturn_finRotate P x.1).symm)
  ext k
  have hmem : k ∈ ((betaPreDiagram π).rot.permOrbit d).image Subtype.val ↔
      ∃ x ∈ (betaPreDiagram π).rot.permOrbit d, x.1 = k := Finset.mem_image
  rw [hmem, ← P.sameCycle_formPerm_iff (Finset.mem_univ d.1)]
  exact ⟨fun ⟨x, hx, hxk⟩ ↦ let ⟨m, hm⟩ := (betaPreDiagram π).rot.mem_permOrbit.mp hx
      ⟨m, (hpow m d).symm.trans (hm ▸ hxk)⟩,
    fun ⟨m, hm⟩ ↦ ⟨((betaPreDiagram π).rot ^ m) d,
      (betaPreDiagram π).rot.mem_permOrbit.mpr ⟨m, rfl⟩, (hpow m d).trans hm⟩⟩

theorem sameCycle_betaPreDiagram_iff {n : ℕ}
    (π : SingletonFreeNoncrossingPartition (2 * n)) (d₁ d₂ : (betaPreDiagram π).D) :
    (betaPreDiagram π).rot.SameCycle d₁ d₂ ↔ d₂.1 ∈ π.1.1.part d₁.1 := by
  have himg := image_permOrbit_betaPreDiagram π d₁
  exact ⟨fun h ↦ himg ▸ Finset.mem_image_of_mem _ ((betaPreDiagram π).rot.mem_permOrbit.mpr h),
    fun h ↦ by
      obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp (himg.symm ▸ h)
      exact Subtype.ext hxk ▸ (betaPreDiagram π).rot.mem_permOrbit.mp hx⟩

/-- For every singleton-free noncrossing partition `π`, `betaPreDiagram π` is a basis
pre-diagram. -/
theorem isBasisPreDiagram_betaPreDiagram {n : ℕ}
    (π : SingletonFreeNoncrossingPartition (2 * n)) : (betaPreDiagram π).IsBasisPreDiagram := by
  rw [PreDiagram.isBasisPreDiagram_iff]
  refine ⟨?_, ⟨fun x ↦ PEmpty.elim x⟩, ⟨fun x ↦ PEmpty.elim x⟩, fun d ↦ ?_⟩
  · intro d hd
    obtain ⟨_, h⟩ := (betaPreDiagram π).isInnerDart_iff d |>.mp hd
    cases h
  · have hcard : (((betaPreDiagram π).rot.permOrbit d).image Subtype.val).card =
        ((betaPreDiagram π).rot.permOrbit d).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hcard, image_permOrbit_betaPreDiagram π d]; exact d.2

/-- Explicit inverse mapping $\beta : P_{2n} \to B_n$ from singleton-free noncrossing partitions
of `Fin (2 * n)` to chromatic basis diagrams. -/
noncomputable def beta (n : ℕ) (π : SingletonFreeNoncrossingPartition (2 * n)) :
    ChromaticBasisDiagram n :=
  ⟨ChromaticDiagram.mk (betaPreDiagram π),
    (ChromaticDiagram.isBasisDiagram_mk_iff _).mpr (isBasisPreDiagram_betaPreDiagram π)⟩

theorem beta_def (n : ℕ) (π : SingletonFreeNoncrossingPartition (2 * n)) :
    beta n π =
      ⟨ChromaticDiagram.mk (betaPreDiagram π),
        (ChromaticDiagram.isBasisDiagram_mk_iff _).mpr (isBasisPreDiagram_betaPreDiagram π)⟩ := by
  rfl

@[simp]
theorem boundaryPartition_betaPreDiagram {n : ℕ}
    (π : SingletonFreeNoncrossingPartition (2 * n)) :
    (betaPreDiagram π).boundaryPartition = π.1.1 := by
  let P : Finpartition (Finset.univ : Finset (Fin (2 * n))) := π.1.1
  have hb := isBasisPreDiagram_betaPreDiagram π
  have hbd : ∀ d : (betaPreDiagram π).D, bdryOfDart hb d = d.1 := fun d ↦
    Sum.inl.inj (edgeRev_inr_eq_inl_bdryOfDart hb d).symm
  apply Finpartition.ext_of_part; intro k _
  by_cases hk : 3 ≤ (P.part k).card
  · let d : (betaPreDiagram π).D := ⟨k, hk⟩
    have hdk : bdryOfDart hb d = k := hbd d
    calc (betaPreDiagram π).boundaryPartition.part k
        = (betaPreDiagram π).boundaryPartition.part (bdryOfDart hb d) := congrArg _ hdk.symm
      _ = ((betaPreDiagram π).rot.permOrbit d).image (bdryOfDart hb) := by
          rw [part_bdryOfDart_eq_vertexBoundarySet hb d, vertexBoundarySet_mk]
      _ = ((betaPreDiagram π).rot.permOrbit d).image Subtype.val :=
          Finset.image_congr fun x _ ↦ hbd x
      _ = P.part k := image_permOrbit_betaPreDiagram π d
  · have hge2 := π.two_le_card (P.part_mem.mpr (Finset.mem_univ k))
    have hcard : (P.part k).card = 2 := by omega
    have hrev : (betaPreDiagram π).edgeRev (Sum.inl k) = Sum.inl (P.formPerm k) := by
      change betaEdgeRevFun π (Sum.inl k) = _; dsimp only [betaEdgeRevFun]
      exact dite_eq_right_iff.mpr fun h' ↦ (hk h').elim
    exact (part_eq_pair_of_edgeRev_inl (betaPreDiagram π) hrev).2.1.trans
      (formPerm_pair_spec hcard).2.1.symm

@[simp]
theorem alpha_beta (n : ℕ) (π : SingletonFreeNoncrossingPartition (2 * n)) :
    alpha n (beta n π) = π := by
  apply SingletonFreeNoncrossingPartition.ext
  change (ChromaticDiagram.mk (betaPreDiagram π)).boundaryPartition = π.1.1
  rw [ChromaticDiagram.boundaryPartition_mk, boundaryPartition_betaPreDiagram]

@[simp]
theorem beta_alpha (n : ℕ) (b : ChromaticBasisDiagram n) :
    beta n (alpha n b) = b :=
  alpha_injective n (alpha_beta n (alpha n b))

/-- The boundary partition mapping $\alpha : B_n \to P_{2n}$ is surjective. -/
theorem alpha_surjective (n : ℕ) : Function.Surjective (alpha n) :=
  fun π ↦ ⟨beta n π, alpha_beta n π⟩

/-- The boundary partition mapping $\alpha : B_n \to P_{2n}$ is bijective. -/
theorem alpha_bijective (n : ℕ) : Function.Bijective (alpha n) :=
  ⟨alpha_injective n, alpha_surjective n⟩

/-- Canonical equivalence $B_n \simeq P_{2n}$ between $n$th-order chromatic basis diagrams and
singleton-free noncrossing partitions of `Fin (2 * n)`. -/
noncomputable def alphaEquiv (n : ℕ) :
    ChromaticBasisDiagram n ≃ SingletonFreeNoncrossingPartition (2 * n) where
  toFun := alpha n
  invFun := beta n
  left_inv := beta_alpha n
  right_inv := alpha_beta n

@[simp]
theorem alphaEquiv_apply (n : ℕ) (b : ChromaticBasisDiagram n) :
    alphaEquiv n b = alpha n b := by rfl

@[simp]
theorem alphaEquiv_symm_apply (n : ℕ) (π : SingletonFreeNoncrossingPartition (2 * n)) :
    (alphaEquiv n).symm π = beta n π := by rfl

/-- Finite enumeration instance on $B_n$ transported along `alphaEquiv n`. -/
noncomputable instance instFintypeChromaticBasisDiagram (n : ℕ) :
    Fintype (ChromaticBasisDiagram n) :=
  Fintype.ofEquiv _ (alphaEquiv n).symm

/-- The cardinality of the chromatic basis $B_n$ equals the $(2n)$th Riordan number $R_{2n}$. -/
theorem card_chromaticBasisDiagram (n : ℕ) :
    Fintype.card (ChromaticBasisDiagram n) = Nat.riordan (2 * n) := by
  rw [Fintype.card_congr (alphaEquiv n), card_singletonFreeNoncrossingPartition_two_mul]

/-- The third-order chromatic basis $B_3$ contains exactly $R_6 = 15$ diagrams. -/
theorem card_chromaticBasisDiagram_three :
    Fintype.card (ChromaticBasisDiagram 3) = 15 := by
  rw [card_chromaticBasisDiagram]
  exact Nat.riordan_six

end InverseAndCardinality

end Papers.arxiv_2401_06095
