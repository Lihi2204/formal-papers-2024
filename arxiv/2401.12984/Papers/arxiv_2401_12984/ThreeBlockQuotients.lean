module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cai, Bo Zhou, "Spectral conditions for
   graphs in which every edge belongs to a factor", arXiv:2401.12984 (v1),
   https://arxiv.org/abs/2401.12984v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12984.JoinSpectral

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spanning-Subgraph Embeddings, Three-Block Quotients, and Root Comparison

This module builds on `Papers.arxiv-2401.12984.JoinSpectral` under standard Lean axioms to provide:

1. **Spanning-subgraph embeddings**: `alphaSpectralRadius_le_joinCliqueUnion_of_partition`,
   `alphaSpectralRadius_le_joinIndepUnion_of_partition`,
   `alphaSpectralRadius_le_cliqueJoinIso_of_isolated`, and
   `alphaSpectralRadius_le_indepJoinIso_of_isolated` with connected equality characterizations.
2. **Three-block equitable quotients & root comparison**: `threeBlockPart`,
   `cliqueJoinAdjQuotient`, `cliqueJoinSignlessQuotient`, `indepJoinAdjQuotient`,
   `indepJoinSignlessQuotient`, `isGreatest_charpoly_*`, `eval_charpoly_threeBlock`,
   `lt_adjSpectralRadius_cliqueJoinIso`, `lt_signlessLapSpectralRadius_cliqueJoinIso`,
   `lt_of_isGreatest_isRoot_of_eval_lt`, and `lt_of_monic_isGreatest_isRoot_of_eval_lt`.

## Source correspondence

Supports the partition-embedding and three-block quotient polynomial comparisons of Sections 3–4
of `arXiv:2401.12984v1` (`main.tex`; `MatchingSpectral.lean`,
`StarFactorSpectral.lean`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial NNReal ENNReal

namespace Papers.arxiv_2401_12984

/-! ### 1. Spanning-Subgraph Embeddings into `joinCliqueUnion`, `joinIndepUnion`, and 3-Blocks -/

section SpanningSubgraphEmbedding

variable {V : Type*} [Fintype V]

private noncomputable def partitionEquiv {s t : ℕ} {m : Fin t → ℕ} {S : Finset V} (hs : S.card = s)
    {C : Fin t → Finset V} (hm : ∀ i, (C i).card = m i) (hSC : ∀ i, Disjoint S (C i))
    (hCC : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hcov : ∀ v : V, v ∈ S ∨ ∃ i, v ∈ C i) :
    V ≃ (Fin s ⊕ Σ i : Fin t, Fin (m i)) := by
  classical
  let eS : S ≃ Fin s := S.equivFin.trans (finCongr hs)
  let eC : ∀ i, C i ≃ Fin (m i) := fun i ↦ (C i).equivFin.trans (finCongr (hm i))
  let f : (Fin s ⊕ Σ i : Fin t, Fin (m i)) → V
    | .inl p => (eS.symm p).1
    | .inr ⟨i, u⟩ => ((eC i).symm u).1
  have hinj : Function.Injective f := by
    rintro (p | ⟨i, u⟩) (q | ⟨j, v⟩) heq
    · exact congrArg Sum.inl (eS.symm.injective (Subtype.ext heq))
    · exfalso
      have hmem : (eS.symm p).1 ∈ C j := by dsimp [f] at heq; rw [heq]; exact ((eC j).symm v).2
      exact Finset.disjoint_left.mp (hSC j) (eS.symm p).2 hmem
    · exfalso
      have hmem : (eS.symm q).1 ∈ C i := by dsimp [f] at heq; rw [← heq]; exact ((eC i).symm u).2
      exact Finset.disjoint_left.mp (hSC i) (eS.symm q).2 hmem
    · have hij : i = j := by
        by_contra hne
        have hmem : ((eC i).symm u).1 ∈ C j := by
          dsimp [f] at heq; rw [heq]; exact ((eC j).symm v).2
        exact Finset.disjoint_left.mp (hCC hne) ((eC i).symm u).2 hmem
      subst hij
      exact congrArg (fun w : Fin (m i) ↦ (Sum.inr ⟨i, w⟩ : Fin s ⊕ Σ k, Fin (m k)))
        ((eC i).symm.injective (Subtype.ext heq))
  have hcard : Fintype.card (Fin s ⊕ Σ i : Fin t, Fin (m i)) = Fintype.card V := by
    have huniv : (Finset.univ : Finset V) = S ∪ Finset.univ.biUnion C := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
      exact hcov v
    have hdisj : Disjoint S (Finset.univ.biUnion C) := Finset.disjoint_right.mpr
      fun x hmem hx ↦ by
        obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hmem
        exact Finset.disjoint_left.mp (hSC i) hx hxi
    rw [card_joinCliqueUnion_verts, Fintype.card, huniv, Finset.card_union_of_disjoint hdisj,
      Finset.card_biUnion fun i _ j _ hij ↦ hCC hij, hs]
    congr 1; exact (Finset.sum_congr rfl fun i _ ↦ hm i).symm
  exact (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)).symm

/-- Spanning-subgraph bound and equality characterization for `G` vs `joinCliqueUnion s t m`. -/
theorem alphaSpectralRadius_le_joinCliqueUnion_of_partition {α : ℝ} (hα : 0 ≤ α)
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} {m : Fin t → ℕ} {S : Finset V}
    (hs : S.card = s) {C : Fin t → Finset V} (hm : ∀ i, (C i).card = m i)
    (hSC : ∀ i, Disjoint S (C i)) (hCC : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hcov : ∀ v : V, v ∈ S ∨ ∃ i, v ∈ C i)
    (hno_cross : ∀ ⦃i j : Fin t⦄, i ≠ j → ∀ ⦃u⦄, u ∈ C i → ∀ ⦃v⦄, v ∈ C j → ¬ G.Adj u v) :
    alphaSpectralRadius α G ≤ alphaSpectralRadius α (joinCliqueUnion s t m) ∧
      (1 ≤ s → (alphaSpectralRadius α G = alphaSpectralRadius α (joinCliqueUnion s t m) ↔
        Nonempty (G ≃g joinCliqueUnion s t m))) := by
  classical
  let eV := partitionEquiv hs hm hSC hCC hcov
  let Gsup := (joinCliqueUnion s t m).comap eV
  have hiso : Gsup ≃g joinCliqueUnion s t m := { eV with map_rel_iff' := Iff.rfl }
  have hle : G ≤ Gsup := by
    intro u v hadj; have huv := G.ne_of_adj hadj
    obtain ⟨x, rfl⟩ := eV.symm.surjective u; obtain ⟨y, rfl⟩ := eV.symm.surjective v
    have hxy : x ≠ y := fun h ↦ huv (congrArg eV.symm h)
    change (joinCliqueUnion s t m).Adj (eV (eV.symm x)) (eV (eV.symm y))
    rw [eV.apply_symm_apply, eV.apply_symm_apply]
    rcases x with p | ⟨i, a⟩ <;> rcases y with q | ⟨j, b⟩
    · simp only [joinCliqueUnion_adj_inl_inl, ne_eq]
      exact fun h ↦ hxy (congrArg Sum.inl h)
    · trivial
    · trivial
    · refine ⟨?_, fun h ↦ hxy (congrArg Sum.inr h)⟩
      by_contra hij
      have hmem_i : eV.symm (.inr ⟨i, a⟩) ∈ C i := by
        change (((C i).equivFin.trans (finCongr (hm i))).symm a).1 ∈ C i; exact Subtype.prop _
      have hmem_j : eV.symm (.inr ⟨j, b⟩) ∈ C j := by
        change (((C j).equivFin.trans (finCongr (hm j))).symm b).1 ∈ C j; exact Subtype.prop _
      exact hno_cross hij hmem_i hmem_j hadj
  refine ⟨(alphaSpectralRadius_mono hα hle).trans_eq (Iso.alphaSpectralRadius_eq α hiso),
    fun hs1 ↦ ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ Iso.alphaSpectralRadius_eq α φ⟩⟩
  have hconn := hiso.symm.connected_iff.mp (connected_joinCliqueUnion hs1 m)
  have hGG := (alphaSpectralRadius_eq_iff_eq_of_le_right hα hconn hle).mp
    (heq.trans (Iso.alphaSpectralRadius_eq α hiso).symm)
  exact ⟨hGG ▸ hiso⟩

/-- Spanning-subgraph bound and equality characterization for `G` vs `joinIndepUnion s t m` when
`S` is an independent set of `G`. -/
theorem alphaSpectralRadius_le_joinIndepUnion_of_partition {α : ℝ} (hα : 0 ≤ α)
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} {m : Fin t → ℕ} {S : Finset V}
    (hs : S.card = s) (hindep : ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ¬ G.Adj u v)
    {C : Fin t → Finset V} (hm : ∀ i, (C i).card = m i)
    (hSC : ∀ i, Disjoint S (C i)) (hCC : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hcov : ∀ v : V, v ∈ S ∨ ∃ i, v ∈ C i)
    (hno_cross : ∀ ⦃i j : Fin t⦄, i ≠ j → ∀ ⦃u⦄, u ∈ C i → ∀ ⦃v⦄, v ∈ C j → ¬ G.Adj u v) :
    alphaSpectralRadius α G ≤ alphaSpectralRadius α (joinIndepUnion s t m) ∧
      (1 ≤ s → 1 ≤ t → (∀ i, 1 ≤ m i) →
        (alphaSpectralRadius α G = alphaSpectralRadius α (joinIndepUnion s t m) ↔
          Nonempty (G ≃g joinIndepUnion s t m))) := by
  classical
  let eV := partitionEquiv hs hm hSC hCC hcov
  let Gsup := (joinIndepUnion s t m).comap eV
  have hiso : Gsup ≃g joinIndepUnion s t m := { eV with map_rel_iff' := Iff.rfl }
  have hle : G ≤ Gsup := by
    intro u v hadj; have huv := G.ne_of_adj hadj
    obtain ⟨x, rfl⟩ := eV.symm.surjective u; obtain ⟨y, rfl⟩ := eV.symm.surjective v
    have hxy : x ≠ y := fun h ↦ huv (congrArg eV.symm h)
    change (joinIndepUnion s t m).Adj (eV (eV.symm x)) (eV (eV.symm y))
    rw [eV.apply_symm_apply, eV.apply_symm_apply]
    rcases x with p | ⟨i, a⟩ <;> rcases y with q | ⟨j, b⟩
    · exfalso
      have hp : eV.symm (.inl p) ∈ S := by
        change ((S.equivFin.trans (finCongr hs)).symm p).1 ∈ S; exact Subtype.prop _
      have hq : eV.symm (.inl q) ∈ S := by
        change ((S.equivFin.trans (finCongr hs)).symm q).1 ∈ S; exact Subtype.prop _
      exact hindep hp hq hadj
    · trivial
    · trivial
    · refine ⟨?_, fun h ↦ hxy (congrArg Sum.inr h)⟩
      by_contra hij
      have hmem_i : eV.symm (.inr ⟨i, a⟩) ∈ C i := by
        change (((C i).equivFin.trans (finCongr (hm i))).symm a).1 ∈ C i; exact Subtype.prop _
      have hmem_j : eV.symm (.inr ⟨j, b⟩) ∈ C j := by
        change (((C j).equivFin.trans (finCongr (hm j))).symm b).1 ∈ C j; exact Subtype.prop _
      exact hno_cross hij hmem_i hmem_j hadj
  refine ⟨(alphaSpectralRadius_mono hα hle).trans_eq (Iso.alphaSpectralRadius_eq α hiso),
    fun hs1 ht1 hm1 ↦ ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ Iso.alphaSpectralRadius_eq α φ⟩⟩
  have hconn := hiso.symm.connected_iff.mp (connected_joinIndepUnion hs1 ht1 hm1)
  have hGG := (alphaSpectralRadius_eq_iff_eq_of_le_right hα hconn hle).mp
    (heq.trans (Iso.alphaSpectralRadius_eq α hiso).symm)
  exact ⟨hGG ▸ hiso⟩

private noncomputable def threeSetEquiv {s a b : ℕ} {S A B : Finset V} (hs : S.card = s)
    (ha : A.card = a) (hb : B.card = b) (hSA : Disjoint S A) (hSB : Disjoint S B)
    (hAB : Disjoint A B) (hcov : ∀ v : V, v ∈ S ∨ v ∈ A ∨ v ∈ B) :
    V ≃ (Fin s ⊕ (Fin a ⊕ Fin b)) := by
  classical
  let eS := S.equivFin.trans (finCongr hs)
  let eA := A.equivFin.trans (finCongr ha)
  let eB := B.equivFin.trans (finCongr hb)
  let f : (Fin s ⊕ (Fin a ⊕ Fin b)) → V
    | .inl p => (eS.symm p).1
    | .inr (.inl j) => (eA.symm j).1
    | .inr (.inr w) => (eB.symm w).1
  have hinj : Function.Injective f := by
    rintro (p | (j | w)) (q | (k | z)) heq
    · exact congrArg Sum.inl (eS.symm.injective (Subtype.ext heq))
    · exact absurd (by dsimp [f] at heq; rw [heq]; exact (eA.symm k).2)
        (Finset.disjoint_left.mp hSA (eS.symm p).2)
    · exact absurd (by dsimp [f] at heq; rw [heq]; exact (eB.symm z).2)
        (Finset.disjoint_left.mp hSB (eS.symm p).2)
    · exact absurd (by dsimp [f] at heq; rw [← heq]; exact (eA.symm j).2)
        (Finset.disjoint_left.mp hSA (eS.symm q).2)
    · exact congrArg (Sum.inr ∘ Sum.inl) (eA.symm.injective (Subtype.ext heq))
    · exact absurd (by dsimp [f] at heq; rw [heq]; exact (eB.symm z).2)
        (Finset.disjoint_left.mp hAB (eA.symm j).2)
    · exact absurd (by dsimp [f] at heq; rw [← heq]; exact (eB.symm w).2)
        (Finset.disjoint_left.mp hSB (eS.symm q).2)
    · exact absurd (by dsimp [f] at heq; rw [← heq]; exact (eB.symm w).2)
        (Finset.disjoint_left.mp hAB (eA.symm k).2)
    · exact congrArg (Sum.inr ∘ Sum.inr) (eB.symm.injective (Subtype.ext heq))
  have hcard : Fintype.card (Fin s ⊕ (Fin a ⊕ Fin b)) = Fintype.card V := by
    have huniv : (Finset.univ : Finset V) = S ∪ (A ∪ B) := by ext v; simp [hcov v]
    rw [card_cliqueJoinIso_verts, Fintype.card, huniv,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hSA, hSB⟩),
      Finset.card_union_of_disjoint hAB, hs, ha, hb, add_assoc]
  exact (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)).symm

/-- Direct 3-block spanning-subgraph bound into `cliqueJoinIso s a b`. -/
theorem alphaSpectralRadius_le_cliqueJoinIso_of_isolated {α : ℝ} (hα : 0 ≤ α)
    (G : SimpleGraph V) [DecidableRel G.Adj] {s a b : ℕ} {S A B : Finset V}
    (hs : S.card = s) (ha : A.card = a) (hb : B.card = b) (hSA : Disjoint S A)
    (hSB : Disjoint S B) (hAB : Disjoint A B) (hcov : ∀ v : V, v ∈ S ∨ v ∈ A ∨ v ∈ B)
    (hiso_A : ∀ ⦃u⦄, u ∈ A → ∀ ⦃w⦄, w ∉ S → ¬ G.Adj u w) :
    alphaSpectralRadius α G ≤ alphaSpectralRadius α (cliqueJoinIso s a b) ∧
      (1 ≤ s → (alphaSpectralRadius α G = alphaSpectralRadius α (cliqueJoinIso s a b) ↔
        Nonempty (G ≃g cliqueJoinIso s a b))) := by
  classical
  let eV := threeSetEquiv hs ha hb hSA hSB hAB hcov
  let Gsup := (cliqueJoinIso s a b).comap eV
  have hiso : Gsup ≃g cliqueJoinIso s a b := { eV with map_rel_iff' := Iff.rfl }
  have hle : G ≤ Gsup := by
    intro u v hadj; have huv := G.ne_of_adj hadj
    obtain ⟨x, rfl⟩ := eV.symm.surjective u; obtain ⟨y, rfl⟩ := eV.symm.surjective v
    have hxy : x ≠ y := fun h ↦ huv (congrArg eV.symm h)
    change (cliqueJoinIso s a b).Adj (eV (eV.symm x)) (eV (eV.symm y))
    rw [eV.apply_symm_apply, eV.apply_symm_apply]
    rcases x with p | (j | w) <;> rcases y with q | (k | z)
    · simp only [cliqueJoinIso_adj_inl_inl, ne_eq]
      exact fun h ↦ hxy (congrArg Sum.inl h)
    · trivial
    · trivial
    · trivial
    · exact absurd hadj (hiso_A (Subtype.prop _) (Finset.disjoint_right.mp hSA (Subtype.prop _)))
    · exact absurd hadj (hiso_A (Subtype.prop _) (Finset.disjoint_right.mp hSB (Subtype.prop _)))
    · trivial
    · exact absurd hadj.symm
        (hiso_A (Subtype.prop _) (Finset.disjoint_right.mp hSB (Subtype.prop _)))
    · exact fun h ↦ hxy (by subst h; rfl)
  refine ⟨(alphaSpectralRadius_mono hα hle).trans_eq (Iso.alphaSpectralRadius_eq α hiso),
    fun hs1 ↦ ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ Iso.alphaSpectralRadius_eq α φ⟩⟩
  have hconn := hiso.symm.connected_iff.mp (connected_cliqueJoinIso hs1)
  have hGG := (alphaSpectralRadius_eq_iff_eq_of_le_right hα hconn hle).mp
    (heq.trans (Iso.alphaSpectralRadius_eq α hiso).symm)
  exact ⟨hGG ▸ hiso⟩

/-- Direct 3-block spanning-subgraph bound into `indepJoinIso s a b` when `S` is independent. -/
theorem alphaSpectralRadius_le_indepJoinIso_of_isolated {α : ℝ} (hα : 0 ≤ α)
    (G : SimpleGraph V) [DecidableRel G.Adj] {s a b : ℕ} {S A B : Finset V}
    (hs : S.card = s) (hindep : ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ¬ G.Adj u v)
    (ha : A.card = a) (hb : B.card = b) (hSA : Disjoint S A) (hSB : Disjoint S B)
    (hAB : Disjoint A B) (hcov : ∀ v : V, v ∈ S ∨ v ∈ A ∨ v ∈ B)
    (hiso_A : ∀ ⦃u⦄, u ∈ A → ∀ ⦃w⦄, w ∉ S → ¬ G.Adj u w) :
    alphaSpectralRadius α G ≤ alphaSpectralRadius α (indepJoinIso s a b) ∧
      (1 ≤ s → 1 ≤ a + b →
        (alphaSpectralRadius α G = alphaSpectralRadius α (indepJoinIso s a b) ↔
          Nonempty (G ≃g indepJoinIso s a b))) := by
  classical
  let eV := threeSetEquiv hs ha hb hSA hSB hAB hcov
  let Gsup := (indepJoinIso s a b).comap eV
  have hiso : Gsup ≃g indepJoinIso s a b := { eV with map_rel_iff' := Iff.rfl }
  have hle : G ≤ Gsup := by
    intro u v hadj; have huv := G.ne_of_adj hadj
    obtain ⟨x, rfl⟩ := eV.symm.surjective u; obtain ⟨y, rfl⟩ := eV.symm.surjective v
    have hxy : x ≠ y := fun h ↦ huv (congrArg eV.symm h)
    change (indepJoinIso s a b).Adj (eV (eV.symm x)) (eV (eV.symm y))
    rw [eV.apply_symm_apply, eV.apply_symm_apply]
    rcases x with p | (j | w) <;> rcases y with q | (k | z)
    · exact absurd hadj (hindep (Subtype.prop _) (Subtype.prop _))
    · trivial
    · trivial
    · trivial
    · exact absurd hadj (hiso_A (Subtype.prop _) (Finset.disjoint_right.mp hSA (Subtype.prop _)))
    · exact absurd hadj (hiso_A (Subtype.prop _) (Finset.disjoint_right.mp hSB (Subtype.prop _)))
    · trivial
    · exact absurd hadj.symm
        (hiso_A (Subtype.prop _) (Finset.disjoint_right.mp hSB (Subtype.prop _)))
    · exact fun h ↦ hxy (by subst h; rfl)
  refine ⟨(alphaSpectralRadius_mono hα hle).trans_eq (Iso.alphaSpectralRadius_eq α hiso),
    fun hs1 hab1 ↦ ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ Iso.alphaSpectralRadius_eq α φ⟩⟩
  have hconn := hiso.symm.connected_iff.mp (connected_indepJoinIso hs1 hab1)
  have hGG := (alphaSpectralRadius_eq_iff_eq_of_le_right hα hconn hle).mp
    (heq.trans (Iso.alphaSpectralRadius_eq α hiso).symm)
  exact ⟨hGG ▸ hiso⟩

end SpanningSubgraphEmbedding

/-! ### 2. Three-Block Equitable Quotients, Clique Lower Bounds, and Root Comparison -/

section ThreeBlockAndRoots

/-- Canonical three-block partition `Fin s ⊕ (Fin a ⊕ Fin b) → Fin 3`. -/
def threeBlockPart {s a b : ℕ} : Fin s ⊕ (Fin a ⊕ Fin b) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- Definitional unfolding of `threeBlockPart`. -/
theorem threeBlockPart_def {s a b : ℕ} (x : Fin s ⊕ (Fin a ⊕ Fin b)) :
    threeBlockPart x = match x with
      | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2 := rfl

/-- Surjectivity of `threeBlockPart` when `1 ≤ s`, `1 ≤ a`, and `1 ≤ b`. -/
theorem surjective_threeBlockPart {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Function.Surjective (@threeBlockPart s a b) := fun k ↦ by
  fin_cases k
  · exact ⟨.inl ⟨0, hs⟩, rfl⟩
  · exact ⟨.inr (.inl ⟨0, ha⟩), rfl⟩
  · exact ⟨.inr (.inr ⟨0, hb⟩), rfl⟩

/-- Three-block adjacency quotient matrix of `cliqueJoinIso s a b` (`K_s ∨ (a K_1 ∪ K_b)`). -/
def cliqueJoinAdjQuotient (s a b : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![(s : ℝ) - 1, (a : ℝ), (b : ℝ)], ![(s : ℝ), 0, 0], ![(s : ℝ), 0, (b : ℝ) - 1]]

/-- Definitional unfolding of `cliqueJoinAdjQuotient`. -/
theorem cliqueJoinAdjQuotient_def (s a b : ℕ) : cliqueJoinAdjQuotient s a b =
    ![![(s : ℝ) - 1, (a : ℝ), (b : ℝ)], ![(s : ℝ), 0, 0], ![(s : ℝ), 0, (b : ℝ) - 1]] := rfl

/-- Three-block signless-Laplacian quotient matrix of `cliqueJoinIso s a b`. -/
def cliqueJoinSignlessQuotient (s a b : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2 * (s : ℝ) + (a : ℝ) + (b : ℝ) - 2, (a : ℝ), (b : ℝ)],
    ![(s : ℝ), (s : ℝ), 0],
    ![(s : ℝ), 0, (s : ℝ) + 2 * (b : ℝ) - 2]]

/-- Definitional unfolding of `cliqueJoinSignlessQuotient`. -/
theorem cliqueJoinSignlessQuotient_def (s a b : ℕ) : cliqueJoinSignlessQuotient s a b =
    ![![2 * (s : ℝ) + (a : ℝ) + (b : ℝ) - 2, (a : ℝ), (b : ℝ)],
      ![(s : ℝ), (s : ℝ), 0],
      ![(s : ℝ), 0, (s : ℝ) + 2 * (b : ℝ) - 2]] := rfl

/-- Three-block adjacency quotient matrix of `indepJoinIso s a b` (`s K_1 ∨ (a K_1 ∪ K_b)`). -/
def indepJoinAdjQuotient (s a b : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, (a : ℝ), (b : ℝ)], ![(s : ℝ), 0, 0], ![(s : ℝ), 0, (b : ℝ) - 1]]

/-- Definitional unfolding of `indepJoinAdjQuotient`. -/
theorem indepJoinAdjQuotient_def (s a b : ℕ) : indepJoinAdjQuotient s a b =
    ![![0, (a : ℝ), (b : ℝ)], ![(s : ℝ), 0, 0], ![(s : ℝ), 0, (b : ℝ) - 1]] := rfl

/-- Three-block signless-Laplacian quotient matrix of `indepJoinIso s a b`. -/
def indepJoinSignlessQuotient (s a b : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![(a : ℝ) + (b : ℝ), (a : ℝ), (b : ℝ)],
    ![(s : ℝ), (s : ℝ), 0],
    ![(s : ℝ), 0, (s : ℝ) + 2 * (b : ℝ) - 2]]

/-- Definitional unfolding of `indepJoinSignlessQuotient`. -/
theorem indepJoinSignlessQuotient_def (s a b : ℕ) : indepJoinSignlessQuotient s a b =
    ![![(a : ℝ) + (b : ℝ), (a : ℝ), (b : ℝ)],
      ![(s : ℝ), (s : ℝ), 0],
      ![(s : ℝ), 0, (s : ℝ) + 2 * (b : ℝ) - 2]] := rfl

private lemma sum_ne_card_nat {n : ℕ} (p : Fin n) :
    (Finset.univ.filter fun q : Fin n ↦ p ≠ q).card = n - 1 := by
  have h : (Finset.univ.filter fun q : Fin n ↦ p ≠ q) = Finset.univ.erase p := by
    ext q; simp [Finset.mem_erase, ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]

private lemma sum_ne_one_real {n : ℕ} (hn : 1 ≤ n) (p : Fin n) :
    (∑ q : Fin n, if p ≠ q then (1 : ℝ) else 0) = (n : ℝ) - 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, sum_ne_card_nat p, nsmul_eq_mul, mul_one,
    Nat.cast_sub hn, Nat.cast_one]

private lemma card_neighborFinset_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Fintype.card_ofFinset, Finset.card_filter]
  rfl

private lemma degree_cliqueJoinIso (s a b : ℕ) :
    (∀ p : Fin s, (cliqueJoinIso s a b).degree (.inl p) = (s - 1) + a + b) ∧
    (∀ j : Fin a, (cliqueJoinIso s a b).degree (.inr (.inl j)) = s) ∧
    (∀ w : Fin b, (cliqueJoinIso s a b).degree (.inr (.inr w)) = s + (b - 1)) := by
  refine ⟨fun p ↦ ?_, fun j ↦ ?_, fun w ↦ ?_⟩ <;>
    rw [card_neighborFinset_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  · simp only [cliqueJoinIso_adj_inl_inl, cliqueJoinIso_adj_inl_inr, ne_eq, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      ← Finset.card_filter, sum_ne_card_nat p]
    omega
  · simp only [cliqueJoinIso_adj_inr_inl, cliqueJoinIso_adj_inr_inr_inl_inl,
      cliqueJoinIso_adj_inr_inr_inl_inr, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero]
  · simp only [cliqueJoinIso_adj_inr_inl, cliqueJoinIso_adj_inr_inr_inr_inl,
      cliqueJoinIso_adj_inr_inr_inr_inr, ne_eq, ite_true, ite_false, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, zero_add,
      ← Finset.card_filter, sum_ne_card_nat w]

private lemma degree_indepJoinIso (s a b : ℕ) :
    (∀ p : Fin s, (indepJoinIso s a b).degree (.inl p) = a + b) ∧
    (∀ j : Fin a, (indepJoinIso s a b).degree (.inr (.inl j)) = s) ∧
    (∀ w : Fin b, (indepJoinIso s a b).degree (.inr (.inr w)) = s + (b - 1)) := by
  refine ⟨fun p ↦ ?_, fun j ↦ ?_, fun w ↦ ?_⟩ <;>
    rw [card_neighborFinset_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  · simp only [indepJoinIso_adj_inl_inl, indepJoinIso_adj_inl_inr, ite_true, ite_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero,
      zero_add]
  · simp only [indepJoinIso_adj_inr_inl, indepJoinIso_adj_inr_inr_inl_inl,
      indepJoinIso_adj_inr_inr_inl_inr, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero]
  · simp only [indepJoinIso_adj_inr_inl, indepJoinIso_adj_inr_inr_inr_inl,
      indepJoinIso_adj_inr_inr_inr_inr, ne_eq, ite_true, ite_false, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, zero_add,
      ← Finset.card_filter, sum_ne_card_nat w]

private lemma sum_filter_threeBlockPart {s a b : ℕ} (f : Fin s ⊕ (Fin a ⊕ Fin b) → ℝ) (k : Fin 3) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ threeBlockPart y = k), f y =
      match k with
      | 0 => ∑ p : Fin s, f (.inl p)
      | 1 => ∑ j : Fin a, f (.inr (.inl j))
      | 2 => ∑ w : Fin b, f (.inr (.inr w)) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  fin_cases k <;> simp [threeBlockPart]

/-- `threeBlockPart` is an equitable partition of `(cliqueJoinIso s a b).adjMatrix ℝ`. -/
theorem isEquitablePartition_cliqueJoinAdjQuotient {s a b : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b) :
    Matrix.IsEquitablePartition threeBlockPart (cliqueJoinAdjQuotient s a b)
      ((cliqueJoinIso s a b).adjMatrix ℝ) := by
  rintro (p | (j | w)) k <;> rw [sum_filter_threeBlockPart] <;> fin_cases k <;>
    simp only [threeBlockPart, cliqueJoinAdjQuotient, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, SimpleGraph.adjMatrix_apply,
      cliqueJoinIso_adj_inl_inl, cliqueJoinIso_adj_inl_inr, cliqueJoinIso_adj_inr_inl,
      cliqueJoinIso_adj_inr_inr_inl_inl, cliqueJoinIso_adj_inr_inr_inl_inr,
      cliqueJoinIso_adj_inr_inr_inr_inl, cliqueJoinIso_adj_inr_inr_inr_inr, ne_eq,
      ite_true, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_zero] <;>
    first | rfl | exact sum_ne_one_real hs p | exact sum_ne_one_real hb w

private lemma sum_signless_offblock {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : Type*} [Fintype ι]
    (f : ι → V) (u : V) (h_ne : ∀ i, u ≠ f i) (c : ℝ)
    (hc : ∀ i, (if G.Adj u (f i) then (1 : ℝ) else 0) = c) :
    ∑ i, G.signlessLapMatrix ℝ u (f i) = (Fintype.card ι : ℝ) * c := by
  calc ∑ i, G.signlessLapMatrix ℝ u (f i) = ∑ _i : ι, c :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [SimpleGraph.signlessLapMatrix_apply_ne _ _ (h_ne i)]; exact hc i
    _ = (Fintype.card ι : ℝ) * c := by simp

private lemma ite_one_zero_eq_one {P : Prop} [Decidable P] (h : P) :
    (if P then (1 : ℝ) else 0) = 1 := by simp [h]

private lemma ite_one_zero_eq_zero {P : Prop} [Decidable P] (h : ¬ P) :
    (if P then (1 : ℝ) else 0) = 0 := by simp [h]

/-- `threeBlockPart` is an equitable partition of `(cliqueJoinIso s a b).signlessLapMatrix ℝ`. -/
theorem isEquitablePartition_cliqueJoinSignlessQuotient {s a b : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b) :
    Matrix.IsEquitablePartition threeBlockPart (cliqueJoinSignlessQuotient s a b)
      ((cliqueJoinIso s a b).signlessLapMatrix ℝ) := by
  obtain ⟨hd0, hd1, hd2⟩ := degree_cliqueJoinIso s a b
  rintro (p | (j | w)) k <;> rw [sum_filter_threeBlockPart] <;> fin_cases k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hrest : ∑ q ∈ Finset.univ.erase p,
        (cliqueJoinIso s a b).signlessLapMatrix ℝ (.inl p) (.inl q) = (s : ℝ) - 1 := by
      calc ∑ q ∈ Finset.univ.erase p, _ = ∑ _q ∈ Finset.univ.erase p, (1 : ℝ) :=
            Finset.sum_congr rfl fun q hq ↦ by
              have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
              have hne : (Sum.inl p : Fin s ⊕ (Fin a ⊕ Fin b)) ≠ .inl q := Sum.inl_injective.ne hpq
              rw [SimpleGraph.signlessLapMatrix_apply_ne _ _ hne]
              exact ite_one_zero_eq_one ((cliqueJoinIso_adj_inl_inl p q).mpr hpq)
        _ = (s : ℝ) - 1 := by simp [Nat.cast_sub hs]
    rw [SimpleGraph.signlessLapMatrix_apply_eq, hd0 p, hrest]
    simp [threeBlockPart, cliqueJoinSignlessQuotient, Nat.cast_sub hs]; ring
  · rw [sum_signless_offblock (fun j : Fin a ↦ (Sum.inr (.inl j) : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 1 fun j ↦ ite_one_zero_eq_one (cliqueJoinIso_adj_inl_inr p (.inl j))]
    simp [threeBlockPart, cliqueJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun w : Fin b ↦ (Sum.inr (.inr w) : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 1 fun w ↦ ite_one_zero_eq_one (cliqueJoinIso_adj_inl_inr p (.inr w))]
    simp [threeBlockPart, cliqueJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun p : Fin s ↦ (Sum.inl p : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 1 fun p ↦ ite_one_zero_eq_one (cliqueJoinIso_adj_inr_inl (.inl j) p)]
    simp [threeBlockPart, cliqueJoinSignlessQuotient]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ l ∈ Finset.univ.erase j,
        (cliqueJoinIso s a b).signlessLapMatrix ℝ (.inr (.inl j)) (.inr (.inl l)) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hne : (Sum.inr (.inl j) : Fin s ⊕ (Fin a ⊕ Fin b)) ≠ .inr (.inl l) :=
          fun h ↦ (Finset.mem_erase.mp hl).1 (Sum.inl.inj (Sum.inr.inj h)).symm
        rw [SimpleGraph.signlessLapMatrix_apply_ne _ _ hne]
        exact ite_one_zero_eq_zero (cliqueJoinIso_adj_inr_inr_inl_inl j l)
    rw [SimpleGraph.signlessLapMatrix_apply_eq, hd1 j, hrest]
    simp [threeBlockPart, cliqueJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun w : Fin b ↦ (Sum.inr (.inr w) : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 0 fun w ↦ ite_one_zero_eq_zero (cliqueJoinIso_adj_inr_inr_inl_inr j w)]
    simp [threeBlockPart, cliqueJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun p : Fin s ↦ (Sum.inl p : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 1 fun p ↦ ite_one_zero_eq_one (cliqueJoinIso_adj_inr_inl (.inr w) p)]
    simp [threeBlockPart, cliqueJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun j : Fin a ↦ (Sum.inr (.inl j) : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 0 fun j ↦ ite_one_zero_eq_zero (cliqueJoinIso_adj_inr_inr_inr_inl w j)]
    simp [threeBlockPart, cliqueJoinSignlessQuotient]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have hrest : ∑ z ∈ Finset.univ.erase w,
        (cliqueJoinIso s a b).signlessLapMatrix ℝ (.inr (.inr w)) (.inr (.inr z)) =
          (b : ℝ) - 1 := by
      calc ∑ z ∈ Finset.univ.erase w, _ = ∑ _z ∈ Finset.univ.erase w, (1 : ℝ) :=
            Finset.sum_congr rfl fun z hz ↦ by
              have hzw : w ≠ z := (Finset.mem_erase.mp hz).1.symm
              have hne : (Sum.inr (.inr w) : Fin s ⊕ (Fin a ⊕ Fin b)) ≠ .inr (.inr z) :=
                fun h ↦ hzw (Sum.inr.inj (Sum.inr.inj h))
              rw [SimpleGraph.signlessLapMatrix_apply_ne _ _ hne]
              exact ite_one_zero_eq_one ((cliqueJoinIso_adj_inr_inr_inr_inr w z).mpr hzw)
        _ = (b : ℝ) - 1 := by simp [Nat.cast_sub hb]
    rw [SimpleGraph.signlessLapMatrix_apply_eq, hd2 w, hrest]
    simp [threeBlockPart, cliqueJoinSignlessQuotient, Nat.cast_sub hb]; ring

/-- `threeBlockPart` is an equitable partition of `(indepJoinIso s a b).adjMatrix ℝ`. -/
theorem isEquitablePartition_indepJoinAdjQuotient {s a b : ℕ} (hb : 1 ≤ b) :
    Matrix.IsEquitablePartition threeBlockPart (indepJoinAdjQuotient s a b)
      ((indepJoinIso s a b).adjMatrix ℝ) := by
  rintro (p | (j | w)) k <;> rw [sum_filter_threeBlockPart] <;> fin_cases k <;>
    simp only [threeBlockPart, indepJoinAdjQuotient, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, SimpleGraph.adjMatrix_apply,
      indepJoinIso_adj_inl_inl, indepJoinIso_adj_inl_inr, indepJoinIso_adj_inr_inl,
      indepJoinIso_adj_inr_inr_inl_inl, indepJoinIso_adj_inr_inr_inl_inr,
      indepJoinIso_adj_inr_inr_inr_inl, indepJoinIso_adj_inr_inr_inr_inr, ne_eq,
      ite_true, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_zero] <;>
    first | rfl | exact sum_ne_one_real hb w

/-- `threeBlockPart` is an equitable partition of `(indepJoinIso s a b).signlessLapMatrix ℝ`. -/
theorem isEquitablePartition_indepJoinSignlessQuotient {s a b : ℕ} (hb : 1 ≤ b) :
    Matrix.IsEquitablePartition threeBlockPart (indepJoinSignlessQuotient s a b)
      ((indepJoinIso s a b).signlessLapMatrix ℝ) := by
  obtain ⟨hd0, hd1, hd2⟩ := degree_indepJoinIso s a b
  rintro (p | (j | w)) k <;> rw [sum_filter_threeBlockPart] <;> fin_cases k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hrest : ∑ q ∈ Finset.univ.erase p,
        (indepJoinIso s a b).signlessLapMatrix ℝ (.inl p) (.inl q) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        have hne : (Sum.inl p : Fin s ⊕ (Fin a ⊕ Fin b)) ≠ .inl q :=
          Sum.inl_injective.ne (Finset.mem_erase.mp hq).1.symm
        rw [SimpleGraph.signlessLapMatrix_apply_ne _ _ hne]
        exact ite_one_zero_eq_zero (indepJoinIso_adj_inl_inl p q)
    rw [SimpleGraph.signlessLapMatrix_apply_eq, hd0 p, hrest]
    simp [threeBlockPart, indepJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun j : Fin a ↦ (Sum.inr (.inl j) : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 1 fun j ↦ ite_one_zero_eq_one (indepJoinIso_adj_inl_inr p (.inl j))]
    simp [threeBlockPart, indepJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun w : Fin b ↦ (Sum.inr (.inr w) : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 1 fun w ↦ ite_one_zero_eq_one (indepJoinIso_adj_inl_inr p (.inr w))]
    simp [threeBlockPart, indepJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun p : Fin s ↦ (Sum.inl p : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 1 fun p ↦ ite_one_zero_eq_one (indepJoinIso_adj_inr_inl (.inl j) p)]
    simp [threeBlockPart, indepJoinSignlessQuotient]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ l ∈ Finset.univ.erase j,
        (indepJoinIso s a b).signlessLapMatrix ℝ (.inr (.inl j)) (.inr (.inl l)) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hne : (Sum.inr (.inl j) : Fin s ⊕ (Fin a ⊕ Fin b)) ≠ .inr (.inl l) :=
          fun h ↦ (Finset.mem_erase.mp hl).1 (Sum.inl.inj (Sum.inr.inj h)).symm
        rw [SimpleGraph.signlessLapMatrix_apply_ne _ _ hne]
        exact ite_one_zero_eq_zero (indepJoinIso_adj_inr_inr_inl_inl j l)
    rw [SimpleGraph.signlessLapMatrix_apply_eq, hd1 j, hrest]
    simp [threeBlockPart, indepJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun w : Fin b ↦ (Sum.inr (.inr w) : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 0 fun w ↦ ite_one_zero_eq_zero (indepJoinIso_adj_inr_inr_inl_inr j w)]
    simp [threeBlockPart, indepJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun p : Fin s ↦ (Sum.inl p : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 1 fun p ↦ ite_one_zero_eq_one (indepJoinIso_adj_inr_inl (.inr w) p)]
    simp [threeBlockPart, indepJoinSignlessQuotient]
  · rw [sum_signless_offblock (fun j : Fin a ↦ (Sum.inr (.inl j) : Fin s ⊕ (Fin a ⊕ Fin b))) _
      (by simp) 0 fun j ↦ ite_one_zero_eq_zero (indepJoinIso_adj_inr_inr_inr_inl w j)]
    simp [threeBlockPart, indepJoinSignlessQuotient]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have hrest : ∑ z ∈ Finset.univ.erase w,
        (indepJoinIso s a b).signlessLapMatrix ℝ (.inr (.inr w)) (.inr (.inr z)) =
          (b : ℝ) - 1 := by
      calc ∑ z ∈ Finset.univ.erase w, _ = ∑ _z ∈ Finset.univ.erase w, (1 : ℝ) :=
            Finset.sum_congr rfl fun z hz ↦ by
              have hzw : w ≠ z := (Finset.mem_erase.mp hz).1.symm
              have hne : (Sum.inr (.inr w) : Fin s ⊕ (Fin a ⊕ Fin b)) ≠ .inr (.inr z) :=
                fun h ↦ hzw (Sum.inr.inj (Sum.inr.inj h))
              rw [SimpleGraph.signlessLapMatrix_apply_ne _ _ hne]
              exact ite_one_zero_eq_one ((indepJoinIso_adj_inr_inr_inr_inr w z).mpr hzw)
        _ = (b : ℝ) - 1 := by simp [Nat.cast_sub hb]
    rw [SimpleGraph.signlessLapMatrix_apply_eq, hd2 w, hrest]
    simp [threeBlockPart, indepJoinSignlessQuotient, Nat.cast_sub hb]; ring

/-- `(cliqueJoinIso s a b).adjSpectralRadius` is the greatest root of
`(cliqueJoinAdjQuotient s a b).charpoly`. -/
theorem isGreatest_charpoly_cliqueJoinAdjQuotient {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    IsGreatest {x : ℝ | (cliqueJoinAdjQuotient s a b).charpoly.IsRoot x}
      (cliqueJoinIso s a b).adjSpectralRadius :=
  have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin b)) := ⟨.inl ⟨0, hs⟩⟩
  equitable_isGreatest_adjSpectralRadius (surjective_threeBlockPart hs ha hb)
    (isEquitablePartition_cliqueJoinAdjQuotient hs hb)

/-- `(cliqueJoinIso s a b).signlessLapSpectralRadius` is the greatest root of
`(cliqueJoinSignlessQuotient s a b).charpoly`. -/
theorem isGreatest_charpoly_cliqueJoinSignlessQuotient {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    IsGreatest {x : ℝ | (cliqueJoinSignlessQuotient s a b).charpoly.IsRoot x}
      (cliqueJoinIso s a b).signlessLapSpectralRadius :=
  have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin b)) := ⟨.inl ⟨0, hs⟩⟩
  equitable_isGreatest_signlessLapSpectralRadius (surjective_threeBlockPart hs ha hb)
    (isEquitablePartition_cliqueJoinSignlessQuotient hs hb)

/-- `(indepJoinIso s a b).adjSpectralRadius` is the greatest root of
`(indepJoinAdjQuotient s a b).charpoly`. -/
theorem isGreatest_charpoly_indepJoinAdjQuotient {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    IsGreatest {x : ℝ | (indepJoinAdjQuotient s a b).charpoly.IsRoot x}
      (indepJoinIso s a b).adjSpectralRadius :=
  have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin b)) := ⟨.inl ⟨0, hs⟩⟩
  equitable_isGreatest_adjSpectralRadius (surjective_threeBlockPart hs ha hb)
    (isEquitablePartition_indepJoinAdjQuotient hb)

/-- `(indepJoinIso s a b).signlessLapSpectralRadius` is the greatest root of
`(indepJoinSignlessQuotient s a b).charpoly`. -/
theorem isGreatest_charpoly_indepJoinSignlessQuotient {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    IsGreatest {x : ℝ | (indepJoinSignlessQuotient s a b).charpoly.IsRoot x}
      (indepJoinIso s a b).signlessLapSpectralRadius :=
  have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin b)) := ⟨.inl ⟨0, hs⟩⟩
  equitable_isGreatest_signlessLapSpectralRadius (surjective_threeBlockPart hs ha hb)
    (isEquitablePartition_indepJoinSignlessQuotient hb)

/-- Closed-form cubic evaluation of `![![b00, b01, b02], ![b10, b11, 0], ![b20, 0, b22]]`. -/
theorem eval_charpoly_threeBlock (b00 b01 b02 b10 b11 b20 b22 x : ℝ) :
    (Matrix.charpoly (![![b00, b01, b02], ![b10, b11, 0], ![b20, 0, b22]] :
      Matrix (Fin 3) (Fin 3) ℝ)).eval x =
      (x - b00) * (x - b11) * (x - b22) - b01 * b10 * (x - b22) - b02 * b20 * (x - b11) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![![b00, b01, b02], ![b10, b11, 0], ![b20, 0, b22]]
  change M.charpoly.eval x = _
  rw [Matrix.eval_charpoly M x, Matrix.det_fin_three]
  simp only [Matrix.scalar_apply]
  have hdiag : ∀ i j : Fin 3,
      ((Matrix.diagonal fun _ : Fin 3 ↦ x) - M) i j =
        (if i = j then x else 0) - M i j := fun i j ↦ by
    change (Matrix.diagonal fun _ : Fin 3 ↦ x) i j - M i j = _
    rw [Matrix.diagonal_apply]
  rw [hdiag 0 0, hdiag 0 1, hdiag 0 2, hdiag 1 0, hdiag 1 1, hdiag 1 2,
    hdiag 2 0, hdiag 2 1, hdiag 2 2]
  simp [M]; ring

@[simp] theorem eval_charpoly_cliqueJoinAdjQuotient (s a b : ℕ) (x : ℝ) :
    (cliqueJoinAdjQuotient s a b).charpoly.eval x =
      (x - ((s : ℝ) - 1)) * x * (x - ((b : ℝ) - 1)) - (a : ℝ) * (s : ℝ) * (x - ((b : ℝ) - 1)) -
        (b : ℝ) * (s : ℝ) * x := by
  simpa [cliqueJoinAdjQuotient] using
    eval_charpoly_threeBlock ((s : ℝ) - 1) (a : ℝ) (b : ℝ) (s : ℝ) 0 (s : ℝ) ((b : ℝ) - 1) x

@[simp] theorem eval_charpoly_cliqueJoinSignlessQuotient (s a b : ℕ) (x : ℝ) :
    (cliqueJoinSignlessQuotient s a b).charpoly.eval x =
      (x - (2 * (s : ℝ) + (a : ℝ) + (b : ℝ) - 2)) * (x - (s : ℝ)) *
        (x - ((s : ℝ) + 2 * (b : ℝ) - 2)) -
      (a : ℝ) * (s : ℝ) * (x - ((s : ℝ) + 2 * (b : ℝ) - 2)) -
      (b : ℝ) * (s : ℝ) * (x - (s : ℝ)) := by
  simpa [cliqueJoinSignlessQuotient] using eval_charpoly_threeBlock
    (2 * (s : ℝ) + (a : ℝ) + (b : ℝ) - 2) (a : ℝ) (b : ℝ) (s : ℝ) (s : ℝ) (s : ℝ)
    ((s : ℝ) + 2 * (b : ℝ) - 2) x

@[simp] theorem eval_charpoly_indepJoinAdjQuotient (s a b : ℕ) (x : ℝ) :
    (indepJoinAdjQuotient s a b).charpoly.eval x =
      x * x * (x - ((b : ℝ) - 1)) - (a : ℝ) * (s : ℝ) * (x - ((b : ℝ) - 1)) -
        (b : ℝ) * (s : ℝ) * x := by
  simpa [indepJoinAdjQuotient] using
    eval_charpoly_threeBlock 0 (a : ℝ) (b : ℝ) (s : ℝ) 0 (s : ℝ) ((b : ℝ) - 1) x

@[simp] theorem eval_charpoly_indepJoinSignlessQuotient (s a b : ℕ) (x : ℝ) :
    (indepJoinSignlessQuotient s a b).charpoly.eval x =
      (x - ((a : ℝ) + (b : ℝ))) * (x - (s : ℝ)) * (x - ((s : ℝ) + 2 * (b : ℝ) - 2)) -
      (a : ℝ) * (s : ℝ) * (x - ((s : ℝ) + 2 * (b : ℝ) - 2)) -
      (b : ℝ) * (s : ℝ) * (x - (s : ℝ)) := by
  simpa [indepJoinSignlessQuotient] using eval_charpoly_threeBlock
    ((a : ℝ) + (b : ℝ)) (a : ℝ) (b : ℝ) (s : ℝ) (s : ℝ) (s : ℝ)
    ((s : ℝ) + 2 * (b : ℝ) - 2) x

/-- Strict clique lower bound for `alphaSpectralRadius α (cliqueJoinIso s a b)` (`1 ≤ s`, `1 ≤ a`).
-/
theorem lt_alphaSpectralRadius_cliqueJoinIso {α : ℝ} (hα : 0 ≤ α) {s a b : ℕ} (hs : 1 ≤ s)
    (ha : 1 ≤ a) :
    (α + 1) * ((s : ℝ) + (b : ℝ) - 1) < alphaSpectralRadius α (cliqueJoinIso s a b) := by
  classical
  let Cset : Finset (Fin s ⊕ (Fin a ⊕ Fin b)) :=
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      Finset.univ.map ⟨fun w : Fin b ↦ Sum.inr (.inr w), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  have hdisj : Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
      Finset (Fin s ⊕ (Fin a ⊕ Fin b)))
      (Finset.univ.map ⟨fun w : Fin b ↦ Sum.inr (.inr w),
        fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hz1; obtain ⟨_, -, hw⟩ := Finset.mem_map.mp hz2
      cases hw
  have hCcard : Cset.card = s + b := by simp [Cset, Finset.card_union_of_disjoint hdisj]
  let H : SimpleGraph (Fin s ⊕ (Fin a ⊕ Fin b)) :=
    { Adj := fun x y ↦ x ≠ y ∧ x ∈ Cset ∧ y ∈ Cset
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩ }
  let _ : DecidableRel H.Adj := fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ x ∈ Cset ∧ y ∈ Cset))
  have hnotC : ∀ j : Fin a, Sum.inr (.inl j) ∉ Cset := fun j h ↦ by
    simp only [Cset, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, reduceCtorEq, exists_false, false_or] at h
    rcases h with ⟨_, h⟩; cases h
  have hle : H ≤ cliqueJoinIso s a b := by
    rintro (p | (j | w)) (q | (k | z)) ⟨hne, hx, hy⟩
    · simp only [cliqueJoinIso_adj_inl_inl, ne_eq]
      exact fun h ↦ hne (congrArg Sum.inl h)
    · trivial
    · trivial
    · trivial
    · exact absurd hx (hnotC j)
    · exact absurd hx (hnotC j)
    · trivial
    · exact absurd hy (hnotC k)
    · exact fun h ↦ hne (by subst h; rfl)
  have hlt : H < cliqueJoinIso s a b := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hadj : (cliqueJoinIso s a b).Adj (.inl ⟨0, hs⟩) (.inr (.inl ⟨0, ha⟩)) := trivial
    rw [← heq] at hadj; exact absurd hadj.2.2 (hnotC ⟨0, ha⟩)
  let v : Fin s ⊕ (Fin a ⊕ Fin b) → ℝ := fun x ↦ if x ∈ Cset then 1 else 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by simpa [v, Cset] using congrFun h0 (.inl ⟨0, hs⟩)
  have hdeg : ∀ x ∈ Cset, H.degree x = s + b - 1 := fun x hx ↦ by
    have hnbr : H.neighborFinset x = Cset.erase x := by
      ext y; rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨hne, _, hy⟩ ↦ ⟨hne.symm, hy⟩, fun ⟨hne, hy⟩ ↦ ⟨hne.symm, hx, hy⟩⟩
    rw [← H.card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem hx, hCcard]
  have hmul : alphaMatrix α H *ᵥ v = ((α + 1) * ((s : ℝ) + (b : ℝ) - 1)) • v := by
    ext x; rw [alphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ Cset
    · have hsum : ∑ u ∈ H.neighborFinset x, v u = (s : ℝ) + (b : ℝ) - 1 := by
        calc ∑ u ∈ H.neighborFinset x, v u = ∑ _u ∈ H.neighborFinset x, (1 : ℝ) :=
              Finset.sum_congr rfl fun u hu ↦ by
                have hmem := (H.mem_neighborFinset x u).mp hu
                simp [v, hmem.2.2]
          _ = (H.degree x : ℝ) := by
              rw [Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
          _ = (s : ℝ) + (b : ℝ) - 1 := by
              rw [hdeg x hx, Nat.cast_sub (by omega : 1 ≤ s + b), Nat.cast_add, Nat.cast_one]
      rw [hdeg x hx, Nat.cast_sub (by omega : 1 ≤ s + b), Nat.cast_add, Nat.cast_one, hsum]
      simp [v, hx]; ring
    · have hx0 : v x = 0 := by simp [v, hx]
      have hsum0 : ∑ u ∈ H.neighborFinset x, v u = 0 := Finset.sum_eq_zero fun u hu ↦ by
        exact absurd ((H.mem_neighborFinset x u).mp hu).2.1 hx
      rw [hx0, hsum0]; ring
  have hray : (α + 1) * ((s : ℝ) + (b : ℝ) - 1) ≤ alphaSpectralRadius α H :=
    le_alphaSpectralRadius_of_dotProduct_mulVec hα hv_ne
      (by rw [hmul, dotProduct_smul, smul_eq_mul])
  exact hray.trans_lt (alphaSpectralRadius_lt_of_lt_right hα (connected_cliqueJoinIso hs) hlt)

/-- Strict clique lower bound `(s + b) - 1 < (cliqueJoinIso s a b).adjSpectralRadius`. -/
theorem lt_adjSpectralRadius_cliqueJoinIso {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    (s : ℝ) + (b : ℝ) - 1 < (cliqueJoinIso s a b).adjSpectralRadius := by
  simpa using lt_alphaSpectralRadius_cliqueJoinIso le_rfl hs ha (b := b)

/-- Strict clique lower bound `2 * (s + b - 1) < (cliqueJoinIso s a b).signlessLapSpectralRadius`.
-/
theorem lt_signlessLapSpectralRadius_cliqueJoinIso {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    2 * ((s : ℝ) + (b : ℝ) - 1) < (cliqueJoinIso s a b).signlessLapSpectralRadius := by
  simpa [one_add_one_eq_two] using lt_alphaSpectralRadius_cliqueJoinIso zero_le_one hs ha (b := b)

private lemma tendsto_eval_atTop_of_degree_pos {Q : ℝ[X]} (hd : 0 < Q.degree)
    (hQ : 0 < Q.leadingCoeff) :
    Filter.Tendsto (fun x : ℝ ↦ Q.eval x) Filter.atTop Filter.atTop := by
  revert hQ
  refine Polynomial.degree_pos_induction_on Q hd ?_ ?_ ?_ <;> clear hd Q
  · rintro c - hc; rw [Polynomial.leadingCoeff_mul_X, Polynomial.leadingCoeff_C] at hc
    simpa using Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
  · intro p _ ih hp; rw [Polynomial.leadingCoeff_mul_X] at hp
    simpa using (ih hp).atTop_mul_atTop₀ Filter.tendsto_id
  · intro p a hd ih hp
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_C_le.trans_lt hd)]
      at hp
    simpa [add_comm] using (ih hp).atTop_add tendsto_const_nhds

/-- For `Q : ℝ[X]` with `0 < Q.leadingCoeff` and greatest real root `r_Q`, `0 ≤ Q.eval x` for all
`x ≥ r_Q`. -/
theorem eval_nonneg_of_isGreatest_isRoot {Q : ℝ[X]} (hQ : 0 < Q.leadingCoeff) {r_Q : ℝ}
    (hrQ : IsGreatest {z : ℝ | Q.IsRoot z} r_Q) {x : ℝ} (hx : r_Q ≤ x) : 0 ≤ Q.eval x := by
  by_contra hneg; push Not at hneg
  obtain ⟨y, hxy, hy_pos⟩ : ∃ y : ℝ, x ≤ y ∧ 0 < Q.eval y := by
    rcases le_or_gt Q.degree 0 with hd | hd
    · rw [Polynomial.eq_C_of_degree_le_zero hd] at hQ ⊢
      exact ⟨x, le_rfl, by simpa using hQ⟩
    · exact ((Filter.eventually_ge_atTop x).and
        ((tendsto_eval_atTop_of_degree_pos hd hQ).eventually
          (Filter.eventually_gt_atTop 0))).exists
  obtain ⟨z, ⟨hxz, -⟩, hz0⟩ := intermediate_value_Icc hxy Q.continuous.continuousOn
    ⟨hneg.le, hy_pos.le⟩
  have hzx : x ≠ z := fun h ↦ hneg.ne (h ▸ hz0)
  exact (hx.trans_lt (lt_of_le_of_ne hxz hzx)).not_ge (hrQ.2 hz0)

/-- Greatest-root comparison for polynomials with positive leading coefficient. -/
theorem lt_of_isGreatest_isRoot_of_eval_lt {P Q : ℝ[X]} (hQ : 0 < Q.leadingCoeff) {r_P r_Q L : ℝ}
    (hP : P.IsRoot r_P) (hrQ : IsGreatest {z : ℝ | Q.IsRoot z} r_Q) (hL : L ≤ r_Q)
    (heval : ∀ x : ℝ, L ≤ x → Q.eval x < P.eval x) : r_P < r_Q := by
  by_contra hle; push Not at hle
  have hnn : 0 ≤ Q.eval r_P := eval_nonneg_of_isGreatest_isRoot hQ hrQ hle
  have hlt : Q.eval r_P < 0 := (heval r_P (hL.trans hle)).trans_eq hP
  linarith

/-- Monic greatest-root comparison lemma. -/
theorem lt_of_monic_isGreatest_isRoot_of_eval_lt {P Q : ℝ[X]} (hQ : Q.Monic)
    {r_P r_Q L : ℝ} (hrP : IsGreatest {z : ℝ | P.IsRoot z} r_P)
    (hrQ : IsGreatest {z : ℝ | Q.IsRoot z} r_Q) (hL : L ≤ r_Q)
    (heval : ∀ x : ℝ, L ≤ x → Q.eval x < P.eval x) : r_P < r_Q :=
  lt_of_isGreatest_isRoot_of_eval_lt (by rw [hQ.leadingCoeff]; exact one_pos) hrP.1 hrQ hL heval

end ThreeBlockAndRoots

end Papers.arxiv_2401_12984
