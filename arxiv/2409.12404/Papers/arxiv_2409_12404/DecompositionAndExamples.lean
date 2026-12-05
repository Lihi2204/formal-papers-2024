module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, "Polynomials counting group
   colorings in graphs", arXiv:2409.12404, https://arxiv.org/abs/2409.12404, DOI:
   https://doi.org/10.1016/j.ejc.2026.104348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2409_12404.DeletionContraction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Ring

/-!
# Disjoint-Union Decomposition and Graph Family Examples

Section 2 (Theorem 2.6: closed-partition, connected-component, and binary disjoint-union
decompositions; Example 2.7: empty graphs, forests, trees, and cycle graphs) of `arXiv:2409.12404`
(`Houshan Fu`, *Polynomials counting group colorings in graphs*) on top of
`Papers.arxiv_2409_12404.DeletionContraction` under standard Lean axioms.

## Main declarations

* Decomposition (`Decomposition`): `cycleAssigningPoly_eq_prod_of_closedPartition`,
  `cycleAssigningPoly_eq_prod_connectedComponents`, `cycleAssigningPoly_eq_mul_of_closedDisjoint`.
* Examples (`Examples`): `isAdmissible_noEdge`, `cycleAssigningPoly_noEdge`,
  `cycleAssigningPoly_of_isForest`, `isAdmissible_of_isTree`, `cycleAssigningPoly_of_isTree`,
  `cycleAssigningPoly_of_isTree_eq_sum`, `isAdmissible_of_isCycleSubgraph`,
  `cycleAssigningPoly_of_isCycleSubgraph`.

## Source correspondence

`Manuscript.tex` (`arXiv:2409.12404`, lines 455--486):
Theorem 2.6 (Connected-component decomposition: `cycleAssigningPoly_eq_prod_of_closedPartition`,
`cycleAssigningPoly_eq_prod_connectedComponents`, `cycleAssigningPoly_eq_mul_of_closedDisjoint`);
Example 2.7 (`isAdmissible_noEdge`, `cycleAssigningPoly_noEdge`, `cycleAssigningPoly_of_isForest`,
`isAdmissible_of_isTree`, `cycleAssigningPoly_of_isTree`, `cycleAssigningPoly_of_isTree_eq_sum`,
`isAdmissible_of_isCycleSubgraph`, `cycleAssigningPoly_of_isCycleSubgraph`).
-/

public section

namespace Papers.arxiv_2409_12404

open Graph Set Polynomial Matroid
open scoped Graph BigOperators Matroid

universe u v

/-! ### Disjoint-Union and Connected-Component Decomposition (Theorem 2.6) -/

section Decomposition

variable {V : Type u} {E : Type v}

private lemma isClosedSubgraph_restrict_inter {G H : Graph V E} (hHG : H ≤c G) (S : Set E) :
    H.restrict (S ∩ E(H)) ≤c G.restrict S := by
  refine Graph.IsClosedSubgraph.mk' ⟨hHG.le.vertexSet_mono, fun f x y hf ↦
    ⟨hf.1.1, hf.2.mono hHG.le⟩⟩ fun f x ⟨y, hf⟩ hx ↦ ?_
  rw [restrict_isLink] at hf; have hxyH := (hHG.isLink_congr (by simpa using hx)).mpr hf.2
  rw [edgeSet_restrict]; exact ⟨hxyH.edge_mem, hf.1, hxyH.edge_mem⟩

private lemma reachable_of_isClosedSubgraph {G H : Graph V E} (hHG : H ≤c G) {x y : V}
    (hx : x ∈ V(H)) (hxy : G.Reachable x y) : H.Reachable x y := by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hxy; clear hxy
  induction p with
  | nil => exact Reachable.refl hx
  | @cons a b _ f hf _ ih =>
    have hfab := (hHG.isLink_congr hx).mpr hf; exact hfab.reachable.trans (ih hfab.right_mem)

/-- **Closed Partition Decomposition**: if `G` is partitioned into finitely many pairwise disjoint
closed subgraphs `K i`, then `P(G, α; X) = ∏ i, P(K i, α|_{K i}; X)`. -/
theorem cycleAssigningPoly_eq_prod_of_closedPartition {ι : Type*} [Fintype ι]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] (K : ι → Graph V E)
    (hK_closed : ∀ i, K i ≤c G) (hK_disj : Pairwise fun i j ↦ Disjoint V(K i) V(K j))
    (hK_cover : (⋃ i, V(K i)) = V(G)) (α : Assigning G) :
    cycleAssigningPoly G α =
      ∏ i : ι, cycleAssigningPoly (K i) (restrictAssigning (hK_closed i).le α) := by
  classical
  have hE_sub (i) : E(K i) ⊆ E(G) := (hK_closed i).le.edgeSet_mono
  have hE_disj : Pairwise fun i j ↦ Disjoint E(K i) E(K j) := fun i j hij ↦
    disjoint_left.mpr fun _ hei hej ↦ by
      obtain ⟨x, _, hxy⟩ := (K i).exists_isLink_of_mem_edgeSet hei
      obtain ⟨_, _, huw⟩ := (K j).exists_isLink_of_mem_edgeSet hej
      exact disjoint_left.mp (hK_disj hij) hxy.left_mem (by
        rcases (hxy.mono (hK_closed i).le).eq_and_eq_or_eq_and_eq (huw.mono (hK_closed j).le)
          with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact huw.left_mem; exact huw.right_mem])
  have hE_cover : (⋃ i, E(K i)) = E(G) := Subset.antisymm (iUnion_subset hE_sub) fun _ he ↦ by
    obtain ⟨_, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hK_cover ▸ hxy.left_mem)
    exact mem_iUnion.mpr ⟨i, (((hK_closed i).isLink_congr hxi).mpr hxy).edge_mem⟩
  have hC_sub (C : CycleSubgraph G) : ∃ i, C.1 ≤ K i := by
    obtain ⟨v, hvC⟩ := C.2.connected.nonempty
    obtain ⟨i, hvi⟩ := mem_iUnion.mp (hK_cover ▸ C.2.le.vertexSet_mono hvC)
    have hV : V(C.1) ⊆ V(K i) := fun _ hw ↦ (hK_closed i).mem_vertexSet_of_reachable hvi
      ((C.2.connected.reachable hvC hw).mono C.2.le)
    exact ⟨i, hV, fun _ _ _ hf ↦
      ((hK_closed i).isLink_congr (hV hf.left_mem)).mpr (hf.mono C.2.le)⟩
  have hcompat_iff (S : Set E) :
      IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α) ↔
        ∀ i, IsAlphaCompatible ((K i).restrict (S ∩ E(K i)))
          (restrictAssigning restrict_le (restrictAssigning (hK_closed i).le α)) := by
    simp only [isAlphaCompatible_restrict_iff_forall, restrictAssigning_apply]
    refine ⟨fun hall i Cᵢ hCᵢ ↦ hall (CycleSubgraph.ofSubgraph (hK_closed i).le Cᵢ)
        (by rw [CycleSubgraph.coe_ofSubgraph]; exact hCᵢ.trans inter_subset_left),
      fun hall C hCS ↦ ?_⟩
    obtain ⟨i, hCK⟩ := hC_sub C
    let Cᵢ : CycleSubgraph (K i) :=
      ⟨C.1, (IsCycleSubgraph.mono_of_le (hK_closed i).le hCK).mp C.2⟩
    simpa [CycleSubgraph.ext (CycleSubgraph.coe_ofSubgraph (hK_closed i).le Cᵢ)] using
      hall i Cᵢ (subset_inter hCS hCK.edgeSet_mono)
  let T := {S : Set E // S ⊆ E(G) ∧
    IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)}
  let Ti (i : ι) := {S : Set E // S ⊆ E(K i) ∧ IsAlphaCompatible ((K i).restrict S)
    (restrictAssigning restrict_le (restrictAssigning (hK_closed i).le α))}
  have _ : Finite T := Finite.of_equiv _ (alphaCompatibleSpanningEquiv G α)
  have _ (i : ι) : Finite E(K i) := ((Set.toFinite E(G)).subset (hE_sub i)).to_subtype
  have _ (i : ι) : Finite (Ti i) :=
    Finite.of_equiv _ (alphaCompatibleSpanningEquiv (K i) (restrictAssigning (hK_closed i).le α))
  let _ := Fintype.ofFinite T; let _ (i : ι) := Fintype.ofFinite (Ti i)
  have hinter (f : ∀ i : ι, Ti i) (i : ι) : (⋃ j, (f j).1) ∩ E(K i) = (f i).1 := by
    ext e; simp only [mem_inter_iff, mem_iUnion]
    refine ⟨fun ⟨⟨j, hj⟩, hei⟩ ↦ ?_, fun hei ↦ ⟨⟨i, hei⟩, (f i).2.1 hei⟩⟩
    by_cases hij : j = i <;>
      [exact hij ▸ hj; exact absurd hei (disjoint_left.mp (hE_disj hij) ((f j).2.1 hj))]
  let eqv : T ≃ (∀ i : ι, Ti i) :=
    { toFun := fun S i ↦ ⟨S.1 ∩ E(K i), inter_subset_right, (hcompat_iff S.1).mp S.2.2 i⟩
      invFun := fun f ↦ ⟨⋃ i, (f i).1, iUnion_subset fun i ↦ (f i).2.1.trans (hE_sub i),
        (hcompat_iff _).mpr fun i ↦ by rw [hinter f i]; exact (f i).2.2⟩
      left_inv := fun S ↦ Subtype.ext (by
        dsimp only; rw [← inter_iUnion, hE_cover, inter_eq_left.mpr S.2.1])
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext (hinter f i) }
  have hncard (S : Set E) (hSG : S ⊆ E(G)) : S.ncard = ∑ i, (S ∩ E(K i)).ncard := by
    conv_lhs => rw [show S = ⋃ i, S ∩ E(K i) by rw [← inter_iUnion, hE_cover,
      inter_eq_left.mpr hSG]]
    rw [Set.ncard_iUnion_of_finite (fun i ↦ (Set.toFinite E(G)).subset
        (inter_subset_left.trans hSG)) fun i j hij ↦
      (hE_disj hij).mono inter_subset_right inter_subset_right, finsum_eq_sum_of_fintype]
  have hcomp (S : Set E) : (G.restrict S).componentCount =
      ∑ i, ((K i).restrict (S ∩ E(K i))).componentCount := by
    have hclosed (i : ι) := isClosedSubgraph_restrict_inter (hK_closed i) S
    let φ : (Σ i : ι, ((K i).restrict (S ∩ E(K i))).ConnectedComponent) →
        (G.restrict S).ConnectedComponent := fun p ↦ ConnectedComponent.mapOfLE (hclosed p.1).le p.2
    have hφ : Function.Bijective φ := by
      refine ⟨fun ⟨i₁, C₁⟩ ⟨i₂, C₂⟩ heq ↦ ?_, fun D ↦ ?_⟩
      · let x₁ := C₁.property.nonempty.some; let x₂ := C₂.property.nonempty.some
        have hx₁ := C₁.property.nonempty.some_mem; have hx₂ := C₂.property.nonempty.some_mem
        have hr : (G.restrict S).Reachable x₁ x₂ :=
          ((φ ⟨i₁, C₁⟩).property.connected.reachable
            (ConnectedComponent.mem_vertexSet_mapOfLE (hclosed i₁).le C₁ hx₁)
            (heq ▸ ConnectedComponent.mem_vertexSet_mapOfLE (hclosed i₂).le C₂ hx₂)).mono
            (φ ⟨i₁, C₁⟩).property.le
        have hx₁K : x₁ ∈ V(K i₁) := by simpa using C₁.property.le.vertexSet_mono hx₁
        have hx₂K : x₂ ∈ V(K i₁) :=
          (hK_closed i₁).mem_vertexSet_of_reachable hx₁K (hr.mono restrict_le)
        obtain rfl : i₁ = i₂ := by_contra fun h ↦ disjoint_left.mp (hK_disj h) hx₂K
          (by simpa using C₂.property.le.vertexSet_mono hx₂)
        have hCeq : C₁ = C₂ := by
          rw [C₁.eq_connectedComponentOf hx₁, C₂.eq_connectedComponentOf hx₂,
            Graph.connectedComponentOf_eq_connectedComponentOf_iff (by simpa using hx₁K)
              (by simpa using hx₂K)]
          exact reachable_of_isClosedSubgraph (hclosed i₁) (by simpa using hx₁K) hr
        simp [hCeq]
      · obtain ⟨x, hxD⟩ := D.property.nonempty
        obtain ⟨i, hxi⟩ := mem_iUnion.mp
          (hK_cover ▸ show x ∈ V(G) by simpa using D.property.le.vertexSet_mono hxD)
        refine ⟨⟨i, ((K i).restrict (S ∩ E(K i))).connectedComponentOf x (by simpa using hxi)⟩,
          ?_⟩
        dsimp only [φ]; rw [ConnectedComponent.mapOfLE_connectedComponentOf (hclosed i).le,
          ← D.eq_connectedComponentOf hxD]
    have _ (i : ι) : Finite ((K i).restrict (S ∩ E(K i))).ConnectedComponent :=
      let _ : Finite V((K i).restrict (S ∩ E(K i))) := by
        simpa using ((Set.toFinite V(G)).subset (hK_closed i).le.vertexSet_mono).to_subtype
      inferInstance
    rw [componentCount_def, ← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ componentCount_def.symm
  rw [cycleAssigningPoly_eq_finsum_edgeSubset, finsum_eq_sum_of_fintype,
    Finset.prod_congr rfl fun i _ ↦ by
      rw [cycleAssigningPoly_eq_finsum_edgeSubset, finsum_eq_sum_of_fintype], Fintype.prod_sum]
  refine Fintype.sum_equiv eqv _ _ fun S ↦ by
    simp only [eqv, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      ← hncard S.1 S.2.1, ← hcomp S.1]

/-- **Connected-Component Decomposition (Theorem 2.6, `\label{Decomposition}`)**:
`cycleAssigningPoly G α` factors as the product over all connected components `K` of `G`. -/
theorem cycleAssigningPoly_eq_prod_connectedComponents {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (α : Assigning G) :
    cycleAssigningPoly G α = ∏ᶠ K : G.ConnectedComponent,
      cycleAssigningPoly K.1 (restrictAssigning K.property.le α) := by
  classical
  cases nonempty_fintype G.ConnectedComponent; rw [finprod_eq_prod_of_fintype]
  exact cycleAssigningPoly_eq_prod_of_closedPartition (fun K : G.ConnectedComponent ↦ K.1)
    (fun K ↦ K.property.isClosedSubgraph)
    (fun K₁ K₂ hne ↦ disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (K₁.eq_of_mem_of_mem hx₁ hx₂))
    (Subset.antisymm (iUnion_subset fun K ↦ K.property.le.vertexSet_mono) fun x hx ↦
      mem_iUnion.mpr ⟨G.connectedComponentOf x hx, G.mem_vertexSet_connectedComponentOf_self hx⟩)
    α

/-- **Binary Disjoint-Union Decomposition (Theorem 2.6, `\label{Decomposition}`)**: if `G` splits
into two disjoint closed subgraphs `H₁, H₂`, then
`P(G, α; X) = P(H₁, α|_{H₁}; X) * P(H₂, α|_{H₂}; X)`. -/
theorem cycleAssigningPoly_eq_mul_of_closedDisjoint {G H₁ H₂ : Graph V E} [Finite V(G)]
    [Finite E(G)] (h₁ : H₁ ≤c G) (h₂ : H₂ ≤c G) (hdisj : Disjoint V(H₁) V(H₂))
    (hcov : V(H₁) ∪ V(H₂) = V(G)) (α : Assigning G) :
    cycleAssigningPoly G α =
      cycleAssigningPoly H₁ (restrictAssigning h₁.le α) *
        cycleAssigningPoly H₂ (restrictAssigning h₂.le α) := by
  have hprod := cycleAssigningPoly_eq_prod_of_closedPartition (fun b : Bool ↦ cond b H₁ H₂)
    (fun b ↦ by cases b <;> assumption)
    (fun b₁ b₂ _ ↦ by cases b₁ <;> cases b₂ <;> simp_all [Disjoint.symm])
    (by ext v; simp [← hcov, or_comm]) α
  simpa [Fintype.prod_bool, Bool.cond_true, Bool.cond_false] using hprod

end Decomposition

/-! ### Examples: Empty Graphs, Trees, and Cycles (Example 2.7) -/

section Examples

variable {V : Type u} {E : Type v}

private lemma fin2_eq_of_eq_zero_iff {a b : Fin 2} (h : a = 0 ↔ b = 0) : a = b := by
  have ha := a.2; have hb := b.2; simp only [Fin.ext_iff, Fin.val_zero] at h ⊢; omega

/-- Every assigning (`0`) on an empty graph `Graph.noEdge V₀ E` is admissible. -/
theorem isAdmissible_noEdge (V₀ : Set V) (E : Type v) : IsAdmissible (Graph.noEdge V₀ E) 0 := by
  have _ : Finite E(Graph.noEdge V₀ E) := (edgeSet_noEdge V₀ E ▸ Set.finite_empty).to_subtype
  exact IsAdmissible.zero

/-- **Example 2.7(1)**: for the empty graph `Graph.noEdge V₀ E`, `P(O_n, 0; X) = X ^ |V₀|`. -/
theorem cycleAssigningPoly_noEdge (V₀ : Set V) (E : Type v)
    (α : Assigning (Graph.noEdge V₀ E)) :
    cycleAssigningPoly (Graph.noEdge V₀ E) α = Polynomial.X ^ V₀.ncard := by
  rw [cycleAssigningPoly_of_edgeSet_eq_empty (edgeSet_noEdge V₀ E) α, vertexSet_noEdge]

/-- **Forest Cycle-Assigning Polynomial**: for any finite forest `G` and assigning `α`,
`P(G, α; X) = X ^ c(G) * (X - 1) ^ |E(G)|`. -/
theorem cycleAssigningPoly_of_isForest {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (hF : G.IsForest) (α : Assigning G) :
    cycleAssigningPoly G α =
      Polynomial.X ^ G.componentCount * (Polynomial.X - 1) ^ E(G).ncard := by
  classical
  cases nonempty_fintype E(G)
  let E₀ : Finset E := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set E) = E(G) := Finite.coe_toFinset _
  have hfilt : E₀.powerset.filter (fun X : Finset E ↦
      IsAlphaCompatible (G.restrict (X : Set E)) (restrictAssigning restrict_le α)) =
      E₀.powerset := Finset.filter_true_of_mem fun X _ ↦ by
    have _ :=
      isEmpty_cycleSubgraph_of_isForest (hF.anti (restrict_le : G.restrict (X : Set E) ≤ G))
    exact (isAlphaCompatible_iff _ _).mpr fun C ↦ (IsEmpty.false C).elim
  have hVG := hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have hEcard : E₀.card = E(G).ncard := by rw [← ncard_coe_finset, hE₀]
  rw [← hEcard] at hVG
  rw [cycleAssigningPoly_eq_sum_powerset α E₀ hE₀, hfilt, show (∑ X ∈ E₀.powerset,
      (-1 : Polynomial ℤ) ^ X.card * Polynomial.X ^ (G.restrict (X : Set E)).componentCount) =
    ∑ X ∈ E₀.powerset, (-1 : Polynomial ℤ) ^ X.card *
      Polynomial.X ^ (G.componentCount + (E₀.card - X.card)) from
    Finset.sum_congr rfl fun X hX ↦ by
      have _ : Finite V(G.restrict (X : Set E)) := by simpa using ‹Finite V(G)›
      have hVS := (hF.anti (restrict_le : G.restrict (X : Set E) ≤
        G)).ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
      have hES : E(G.restrict (X : Set E)) = X := by
        rw [edgeSet_restrict, inter_eq_right.mpr
          (hE₀ ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hX))]
      have hle : X.card ≤ E₀.card := Finset.card_le_card (Finset.mem_powerset.mp hX)
      simp only [vertexSet_restrict, hES, ncard_coe_finset] at hVS
      rw [show (G.restrict (X : Set E)).componentCount = G.componentCount + (E₀.card - X.card)
        from by omega]]
  simp_rw [pow_add, ← mul_assoc, mul_comm _ (Polynomial.X ^ G.componentCount), mul_assoc,
    ← Finset.mul_sum]
  rw [Finset.sum_pow_mul_eq_add_pow (-1 : Polynomial ℤ) Polynomial.X E₀, ← hEcard, neg_add_eq_sub]

/-- Every tree has the admissible zero assigning `0`. -/
theorem isAdmissible_of_isTree {G : Graph V E} [Finite V(G)] (hT : G.IsTree) :
    IsAdmissible G 0 := by
  have _ : Finite E(G) := hT.finite_edgeSet.to_subtype; exact IsAdmissible.zero

/-- **Example 2.7(2)**: for a finite tree `G`, `P(G, 0; X) = X * (X - 1) ^ (|V(G)| - 1)`. -/
theorem cycleAssigningPoly_of_isTree {G : Graph V E} [Finite V(G)] (hT : G.IsTree) :
    cycleAssigningPoly G 0 = Polynomial.X * (Polynomial.X - 1) ^ (V(G).ncard - 1) := by
  have _ : Finite E(G) := hT.finite_edgeSet.to_subtype
  rw [cycleAssigningPoly_of_isForest hT.isForest 0, componentCount_eq_one_iff.mpr hT.connected,
    pow_one, hT.ncard_vertexSet_eq_ncard_edgeSet_add_one, Nat.add_sub_cancel]

/-- **Example 2.7(2) Binomial Expansion**:
`P(G, 0; X) = ∑ i ∈ Icc 1 |V(G)|, (-1) ^ (|V(G)| - i) * choose (|V(G)| - 1) (i - 1) * X ^ i`. -/
theorem cycleAssigningPoly_of_isTree_eq_sum {G : Graph V E} [Finite V(G)] (hT : G.IsTree) :
    cycleAssigningPoly G 0 =
      ∑ i ∈ Finset.Icc 1 V(G).ncard,
        (-1 : Polynomial ℤ) ^ (V(G).ncard - i) *
          (((V(G).ncard - 1).choose (i - 1) : ℕ) : Polynomial ℤ) * Polynomial.X ^ i := by
  let m := V(G).ncard - 1
  have hpos : 0 < V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hT.nonempty
  have hm : V(G).ncard = m + 1 := by omega
  rw [cycleAssigningPoly_of_isTree hT, hm, Nat.add_sub_cancel, sub_eq_add_neg,
    add_pow Polynomial.X (-1 : Polynomial ℤ) m, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩)
    fun j _ ↦ by rw [show m + 1 - (j + 1) = m - j from by omega, Nat.add_sub_cancel]; ring

private lemma unique_cycleSubgraph_of_isCycleSubgraph {G : Graph V E}
    (hcyc : IsCycleSubgraph G G) (C : CycleSubgraph G) : C = ⟨G, hcyc⟩ :=
  CycleSubgraph.ext_edgeSet ((isCycleSubgraph_iff_isCircuit.mp C.2).1.eq_of_subset_isCircuit
    (isCycleSubgraph_iff_isCircuit.mp hcyc).1 C.2.le.edgeSet_mono)

/-- **Admissibility on a Cycle Graph**: every `{0, 1}`-assigning `α` on a cycle graph `G` is
admissible. -/
theorem isAdmissible_of_isCycleSubgraph {G : Graph V E} (hcyc : IsCycleSubgraph G G)
    (α : Assigning G) : IsAdmissible G α := by
  classical
  have _ : Finite E(G) := hcyc.finite_edgeSet.to_subtype
  let C₀ : CycleSubgraph G := ⟨G, hcyc⟩; obtain ⟨e₀, he₀⟩ := hcyc.edgeSet_nonempty
  let D := Orientation.ofEdgeEnds G
  let f : E(G) → Fin 2 := fun e ↦ if e.1 = e₀ then α C₀ else 0
  suffices h : inducedAssigning G D f = α from h ▸ IsAdmissible.of_inducedAssigning D f
  funext C; rw [show C = C₀ from unique_cycleSubgraph_of_isCycleSubgraph hcyc C]
  refine fin2_eq_of_eq_zero_iff ?_
  rw [inducedAssigning_eq_zero_iff, finsum_eq_single _ ⟨e₀, he₀⟩ fun e hne ↦ by
    have hne' : e.1 ≠ e₀ := fun h ↦ hne (Subtype.ext h); simp [f, hne'],
    show f ⟨e₀, he₀⟩ = α C₀ from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  rcases cycleChain_mem_signs (D := D) (C := C₀) (e := ⟨e₀, he₀⟩) he₀ with h | h <;> rw [h]
  · simp
  · by_cases h0 : α C₀ = 0 <;> simp [h0]

/-- **Example 2.7(3)**: for a cycle graph `G` on `n = |E(G)|` edges with unique cycle
`C₀ = ⟨G, hcyc⟩`, `P(G, α; X) = (X - 1) ^ n + (-1) ^ n * (X - 1)` when `α C₀ = 0`, and
`P(G, α; X) = (X - 1) ^ n + (-1) ^ (n + 1)` when `α C₀ = 1`. -/
theorem cycleAssigningPoly_of_isCycleSubgraph {G : Graph V E} (hcyc : IsCycleSubgraph G G)
    (α : Assigning G) :
    cycleAssigningPoly G α =
      if α ⟨G, hcyc⟩ = 0 then
        (Polynomial.X - 1) ^ E(G).ncard + (-1 : Polynomial ℤ) ^ E(G).ncard * (Polynomial.X - 1)
      else
        (Polynomial.X - 1) ^ E(G).ncard + (-1 : Polynomial ℤ) ^ (E(G).ncard + 1) := by
  classical
  have _ : Finite V(G) := hcyc.finite_vertexSet.to_subtype
  have _ : Finite E(G) := hcyc.finite_edgeSet.to_subtype; cases nonempty_fintype E(G)
  let C₀ : CycleSubgraph G := ⟨G, hcyc⟩; let E₀ : Finset E := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set E) = E(G) := Finite.coe_toFinset _
  have hEcard : E₀.card = E(G).ncard := by rw [← ncard_coe_finset, hE₀]
  have hVcard : V(G).ncard = E₀.card := by
    have hsum := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
    have hsum2 : ∑ x ∈ (Set.toFinite V(G)).toFinset, G.degree x = 2 * V(G).ncard := by
      rw [Finset.sum_congr rfl fun x hx ↦ hcyc.degree_eq_two ((Finite.mem_toFinset _).mp hx),
        Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset, Finite.coe_toFinset]
    omega
  have hprop_compat (S : Finset E) (hS : S ∈ E₀.powerset) (hne : S ≠ E₀) :
      IsAlphaCompatible (G.restrict (S : Set E)) (restrictAssigning restrict_le α) :=
    isAlphaCompatible_restrict_iff_forall.mpr fun C hCS ↦ by
      rw [unique_cycleSubgraph_of_isCycleSubgraph hcyc C] at hCS
      exact absurd (Finset.Subset.antisymm (Finset.mem_powerset.mp hS)
        (by rw [← Finset.coe_subset, hE₀]; exact hCS)) hne
  have hprop_comp (S : Finset E) (hS : S ∈ E₀.powerset) (hne : S ≠ E₀) :
      (G.restrict (S : Set E)).componentCount = E₀.card - S.card := by
    have _ : Finite V(G.restrict (S : Set E)) := by simpa using ‹Finite V(G)›
    obtain ⟨e, heE₀, heS⟩ :=
      Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS, hne⟩)
    have hSG : (S : Set E) ⊆ E(G) := hE₀ ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)
    have hind := ((isCycleSubgraph_iff_isCircuit.mp hcyc).1.sdiff_singleton_indep
      (hE₀ ▸ Finset.mem_coe.mpr heE₀)).subset
      (show (S : Set E) ⊆ E(G) \ {e} from fun x hx ↦ ⟨hSG hx, fun hxe ↦ heS (hxe ▸ hx)⟩)
    have hVS :=
      (G.cycleMatroid_indep_iff.mp hind).2.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    have hES : E(G.restrict (S : Set E)) = S := by rw [edgeSet_restrict, inter_eq_right.mpr hSG]
    simp only [vertexSet_restrict, hES, ncard_coe_finset] at hVS; omega
  have herase : (∑ S ∈ E₀.powerset.erase E₀, (-1 : Polynomial ℤ) ^ S.card *
        Polynomial.X ^ (E₀.card - S.card)) =
      (Polynomial.X - 1) ^ E₀.card - (-1 : Polynomial ℤ) ^ E₀.card := by
    have hadd := Finset.add_sum_erase E₀.powerset
      (fun S ↦ (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (E₀.card - S.card))
      (Finset.mem_powerset_self E₀)
    simp only [Nat.sub_self, pow_zero, mul_one] at hadd
    rw [Finset.sum_pow_mul_eq_add_pow (-1 : Polynomial ℤ) Polynomial.X E₀, neg_add_eq_sub] at hadd
    exact eq_sub_of_add_eq' hadd
  have hsum_er : (∑ S ∈ E₀.powerset.erase E₀, (-1 : Polynomial ℤ) ^ S.card *
        Polynomial.X ^ (G.restrict (S : Set E)).componentCount) =
      ∑ S ∈ E₀.powerset.erase E₀,
        (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (E₀.card - S.card) :=
    Finset.sum_congr rfl fun S hS ↦ by
      rw [hprop_comp S (Finset.mem_of_mem_erase hS) (Finset.ne_of_mem_erase hS)]
  have hfull_eq : G.restrict (E₀ : Set E) = G := Graph.ext (by simp) fun _ _ _ ↦ by
    simp only [restrict_isLink]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE₀.symm ▸ h.edge_mem, h⟩⟩
  rw [cycleAssigningPoly_eq_sum_powerset α E₀ hE₀]
  split_ifs with hα0
  · have hfilt : E₀.powerset.filter (fun S : Finset E ↦
        IsAlphaCompatible (G.restrict (S : Set E)) (restrictAssigning restrict_le α)) =
        E₀.powerset := Finset.filter_true_of_mem fun S hS ↦ by
      by_cases hSE : S = E₀
      · subst hSE; exact isAlphaCompatible_restrict_iff_forall.mpr fun C _ ↦
          (unique_cycleSubgraph_of_isCycleSubgraph hcyc C) ▸ hα0
      · exact hprop_compat S hS hSE
    rw [hfilt, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self E₀), hsum_er, herase,
      hfull_eq, componentCount_eq_one_iff.mpr hcyc.connected, pow_one, hEcard]; ring
  · have hfilt : E₀.powerset.filter (fun S : Finset E ↦
        IsAlphaCompatible (G.restrict (S : Set E)) (restrictAssigning restrict_le α)) =
        E₀.powerset.erase E₀ := by
      ext S; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      refine ⟨fun ⟨hS, hc⟩ ↦ ⟨fun hSE ↦ hα0 ?_, hS⟩, fun ⟨hne, hS⟩ ↦ ⟨hS, hprop_compat S hS hne⟩⟩
      subst hSE; exact isAlphaCompatible_restrict_iff_forall.mp hc C₀ (hE₀ ▸ Subset.rfl)
    rw [hfilt, hsum_er, herase, hEcard, pow_succ]; ring

end Examples

end Papers.arxiv_2409_12404
