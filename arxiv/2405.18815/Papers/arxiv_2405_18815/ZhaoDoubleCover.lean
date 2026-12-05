module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Chheda, Ram Goel, Eddie Qiao, "Number
   of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey", arXiv:2405.18815
   (v1), https://arxiv.org/abs/2405.18815. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18815.KahnEntropy
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.BipartiteLift

/-!
# Zhao's Bipartite-Swapping Trick and Regular-Graph Theorem

Formalization of Section 3 (and the regular-graph Alon--Kahn conjecture from Section 1.1) of
`arXiv:2405.18815v1`, covering Zhao's size-preserving bijection between
$\mathcal{I}(G) \times \mathcal{I}(G)$ and $\mathcal{J}(G)$, the four-cell bipartition
decomposition, the bipartite double-cover inequalities
$i(G)^2 \le i(G \times K_2)$ and $P_G(\lambda)^2 \le P_{G \times K_2}(\lambda)$, Zhao's
regular-graph upper bound $i(G) \le i(K_{d,d})^{|V|/(2d)} = (2^{d+1}-1)^{|V|/(2d)}$ via Kahn's
bipartite theorem, and the bipartiteness necessity of equality.

## Main declarations

- **Bipartite-swapping trick**: `bipartiteSwapEquiv`, `bipartiteSwapEquiv_def`,
  `coe_bipartiteSwapEquiv_apply`, `coe_bipartiteSwapEquiv_symm_fst`,
  `coe_bipartiteSwapEquiv_symm_snd`, `card_bipartiteSwapEquiv`, `bipartiteIndepPairFinsets`,
  `card_bipartiteIndepPairFinsets_eq_sq`, `bipartitePairSwap_eq_union_cells`,
  `bipartitePairSwap_edges_only_cross_cells`, `bipartitePairSwap_edges_only_within_parts`,
  `merrifieldSimmonsIndex_bipartiteDoubleCover_ge_sq`,
  `merrifieldSimmonsIndex_bipartiteDoubleCover_eq_sq_iff`,
  `aeval_independencePolynomial_bipartiteDoubleCover_ge_sq`,
  `aeval_independencePolynomial_bipartiteDoubleCover_eq_sq_iff`.
- **Alon--Kahn conjecture & Zhao's theorem**: `AlonKahnRegularConjecture`,
  `alonKahnRegularConjecture_def`, `alonKahnRegularConjecture_iff`,
  `AlonKahnRegularConjecture.le_rpow`, `zhao_regular_le_rpow`, `zhao_regular_le`,
  `zhao_regular_pow_le`, `alonKahnRegularConjecture_holds`,
  `isBipartite_of_isDisjointUnionOfKdd`, `zhao_regular_eq_of_isDisjointUnionOfKdd`,
  `isBipartite_of_zhao_regular_eq`.

## Source correspondence

- `main.tex:92-98`: `conj:regular` (`AlonKahnRegularConjecture`).
- `main.tex:217-224`: `thm:regular` (`zhao_regular_le`, `zhao_regular_eq_of_isDisjointUnionOfKdd`,
  `isBipartite_of_zhao_regular_eq`).
- `main.tex:229-300`: `lma:bipartite` and `fig:bipartite` (`bipartiteSwapEquiv`,
  `bipartitePairSwap_eq_union_cells`, `bipartitePairSwap_edges_only_cross_cells`).
- `main.tex:302-321`: Section 3.2 proof of `thm:regular` via `G × K_2` and Kahn's theorem.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18815

open scoped BigOperators Polynomial
open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Zhao's Bipartite-Swapping Trick and Double-Cover Inequalities -/

section BipartiteSwapping

variable {V : Type*}

private lemma isIndepSet_chosenBipartition {G : SimpleGraph V} {W : Set V}
    (hW : (G.induce W).IsBipartite) :
    G.IsIndepSet (chosenBipartitionLeft G W) ∧
      G.IsIndepSet (W \ chosenBipartitionLeft G W) := by
  classical
  have hleft_eq :
      chosenBipartitionLeft G W = Subtype.val '' hW.exists_isBipartiteWith.choose := by
    simp [chosenBipartitionLeft_def, hW]
  set S := hW.exists_isBipartiteWith.choose
  obtain ⟨T, hST⟩ := hW.exists_isBipartiteWith.choose_spec
  rw [hleft_eq]
  constructor
  · rw [isIndepSet_iff_isIndepBetween_self]
    rintro x y ⟨⟨x', hxW⟩, hxS, rfl⟩ ⟨⟨y', hyW⟩, hyS, rfl⟩ hadj
    have hadjW : (G.induce W).Adj ⟨x', hxW⟩ ⟨y', hyW⟩ := hadj
    rcases hST.mem_of_adj hadjW with ⟨_, hyT⟩ | ⟨hxT, _⟩
    · exact Set.disjoint_left.mp hST.disjoint hyS hyT
    · exact Set.disjoint_left.mp hST.disjoint hxS hxT
  · rw [isIndepSet_iff_isIndepBetween_self]
    rintro x y ⟨hxW, hxnot⟩ ⟨hyW, hynot⟩ hadj
    have hadjW : (G.induce W).Adj ⟨x, hxW⟩ ⟨y, hyW⟩ := hadj
    rcases hST.mem_of_adj hadjW with ⟨hxS, _⟩ | ⟨_, hyS⟩
    · exact hxnot ⟨⟨x, hxW⟩, hxS, rfl⟩
    · exact hynot ⟨⟨y, hyW⟩, hyS, rfl⟩

/-- Zhao's size-preserving bijection between `G.indepFinsets × G.indepFinsets` and the subtype
$\mathcal{J}(G)$ of `IsBipartiteIndepPair` vertex-set pairs. -/
noncomputable def bipartiteSwapEquiv [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (G.indepFinsets × G.indepFinsets) ≃
      {p : Finset V × Finset V // IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)} where
  toFun p := indepProdEquivBipartiteIndepPairs G
    ⟨(p.1.1, p.2.1), ⟨(G.mem_indepFinsets p.1.1).mp p.1.2, (G.mem_indepFinsets p.2.1).mp p.2.2⟩⟩
  invFun q :=
    let r := (indepProdEquivBipartiteIndepPairs G).symm q
    (⟨r.1.1, (G.mem_indepFinsets r.1.1).mpr r.2.1⟩,
     ⟨r.1.2, (G.mem_indepFinsets r.1.2).mpr r.2.2⟩)
  left_inv p := by
    have h := (indepProdEquivBipartiteIndepPairs G).left_inv
      ⟨(p.1.1, p.2.1), ⟨(G.mem_indepFinsets p.1.1).mp p.1.2, (G.mem_indepFinsets p.2.1).mp p.2.2⟩⟩
    exact Prod.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))
      (Subtype.ext (congrArg (fun x ↦ x.1.2) h))
  right_inv q := Subtype.ext (by simp)

/-- Definitional unfolding of `bipartiteSwapEquiv`. -/
lemma bipartiteSwapEquiv_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    bipartiteSwapEquiv G =
      { toFun := fun p ↦ indepProdEquivBipartiteIndepPairs G
          ⟨(p.1.1, p.2.1),
            ⟨(G.mem_indepFinsets p.1.1).mp p.1.2, (G.mem_indepFinsets p.2.1).mp p.2.2⟩⟩
        invFun := fun q ↦
          let r := (indepProdEquivBipartiteIndepPairs G).symm q
          (⟨r.1.1, (G.mem_indepFinsets r.1.1).mpr r.2.1⟩,
           ⟨r.1.2, (G.mem_indepFinsets r.1.2).mpr r.2.2⟩)
        left_inv := fun p ↦ by
          have h := (indepProdEquivBipartiteIndepPairs G).left_inv
            ⟨(p.1.1, p.2.1),
              ⟨(G.mem_indepFinsets p.1.1).mp p.1.2, (G.mem_indepFinsets p.2.1).mp p.2.2⟩⟩
          exact Prod.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))
            (Subtype.ext (congrArg (fun x ↦ x.1.2) h))
        right_inv := fun q ↦ Subtype.ext (by simp) } := by
  rfl

/-- Underlying pair of `bipartiteSwapEquiv G p`. -/
@[simp]
lemma coe_bipartiteSwapEquiv_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : G.indepFinsets × G.indepFinsets) :
    (bipartiteSwapEquiv G p).1 = bipartitePairSwap G (p.1.1, p.2.1) := by
  rw [bipartiteSwapEquiv_def]
  exact coe_indepProdEquivBipartiteIndepPairs_apply G _

/-- First component of `(bipartiteSwapEquiv G).symm q`. -/
@[simp]
lemma coe_bipartiteSwapEquiv_symm_fst [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q : {p : Finset V × Finset V // IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)}) :
    ((bipartiteSwapEquiv G).symm q).1.1 = (bipartitePairSwap G q.1).1 := by
  rw [bipartiteSwapEquiv_def]
  exact congrArg Prod.fst (coe_indepProdEquivBipartiteIndepPairs_symm_apply G q)

/-- Second component of `(bipartiteSwapEquiv G).symm q`. -/
@[simp]
lemma coe_bipartiteSwapEquiv_symm_snd [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q : {p : Finset V × Finset V // IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)}) :
    ((bipartiteSwapEquiv G).symm q).2.1 = (bipartitePairSwap G q.1).2 := by
  rw [bipartiteSwapEquiv_def]
  exact congrArg Prod.snd (coe_indepProdEquivBipartiteIndepPairs_symm_apply G q)

/-- `bipartiteSwapEquiv` preserves total pair size `|A| + |B|`. -/
lemma card_bipartiteSwapEquiv [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : G.indepFinsets × G.indepFinsets) :
    (bipartiteSwapEquiv G p).1.1.card + (bipartiteSwapEquiv G p).1.2.card =
      p.1.1.card + p.2.1.card := by
  rw [coe_bipartiteSwapEquiv_apply]
  exact card_bipartitePairSwap G (p.1.1, p.2.1)

/-- The finite collection $\mathcal{J}(G)$ of bipartite independent pairs `(A, B)`. -/
noncomputable def bipartiteIndepPairFinsets [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V × Finset V) := by
  classical
  exact Finset.univ.filter fun p : Finset V × Finset V ↦
    IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)

/-- Definitional unfolding of `bipartiteIndepPairFinsets`. -/
lemma bipartiteIndepPairFinsets_def [Fintype V] (G : SimpleGraph V) :
    bipartiteIndepPairFinsets G =
      by
        classical
        exact Finset.univ.filter fun p : Finset V × Finset V ↦
          IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V) := by
  rfl

/-- Membership characterization for `bipartiteIndepPairFinsets`. -/
@[simp]
lemma mem_bipartiteIndepPairFinsets [Fintype V] (G : SimpleGraph V) (p : Finset V × Finset V) :
    p ∈ bipartiteIndepPairFinsets G ↔ IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V) := by
  classical
  simp [bipartiteIndepPairFinsets_def]

/-- Cardinality identity $|\mathcal{J}(G)| = i(G)^2$ witnessed by `bipartiteSwapEquiv`. -/
lemma card_bipartiteIndepPairFinsets_eq_sq [Fintype V] (G : SimpleGraph V) :
    (bipartiteIndepPairFinsets G).card = G.merrifieldSimmonsIndex ^ 2 := by
  classical
  let e : (bipartiteIndepPairFinsets G) ≃
      {p : Finset V × Finset V // IsBipartiteIndepPair G (p.1 : Set V) (p.2 : Set V)} :=
    { toFun := fun p ↦ ⟨p.1, (mem_bipartiteIndepPairFinsets G p.1).mp p.2⟩
      invFun := fun q ↦ ⟨q.1, (mem_bipartiteIndepPairFinsets G q.1).mpr q.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : Fintype.card (bipartiteIndepPairFinsets G) =
      Fintype.card (G.indepFinsets × G.indepFinsets) :=
    Fintype.card_congr (e.trans (bipartiteSwapEquiv G).symm)
  rw [← Fintype.card_coe (bipartiteIndepPairFinsets G), hcard, Fintype.card_prod,
    Fintype.card_coe, merrifieldSimmonsIndex_def, sq]

/-- Four-cell union formula for Zhao's bipartite swap map on `(A, B)`:
`(A', B') = ((A ∩ W₁) ∪ (B ∩ W₂), (A ∩ W₂) ∪ (B ∩ W₁))`. -/
lemma bipartitePairSwap_eq_union_cells [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    let W₁ := chosenBipartitionLeft G ((A : Set V) ∪ (B : Set V))
    let W₂ := ((A : Set V) ∪ (B : Set V)) \ W₁
    ((bipartitePairSwap G (A, B)).1 : Set V) = ((A : Set V) ∩ W₁) ∪ ((B : Set V) ∩ W₂) ∧
      ((bipartitePairSwap G (A, B)).2 : Set V) = ((A : Set V) ∩ W₂) ∪ ((B : Set V) ∩ W₁) := by
  classical
  intro W₁ W₂
  constructor
  · ext x
    simp [bipartitePairSwap_def, W₁, W₂, Set.mem_union]
  · ext x
    simp [bipartitePairSwap_def, W₁, W₂, Set.mem_union]

/-- Edge-restriction property on `(A, B) ∈ I(G) × I(G)`: for `W₁ ⊔ W₂ = A ∪ B`, every edge in
`G[A ∪ B]` runs strictly between `S₁ = A ∩ W₁` and `S₄ = B ∩ W₂`, or between `S₂ = A ∩ W₂` and
`S₃ = B ∩ W₁`. -/
lemma bipartitePairSwap_edges_only_cross_cells {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) {u v : V}
    (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) (hadj : G.Adj u v) :
    let W₁ := chosenBipartitionLeft G (A ∪ B)
    let W₂ := (A ∪ B) \ W₁
    let S₁ := A ∩ W₁
    let S₂ := A ∩ W₂
    let S₃ := B ∩ W₁
    let S₄ := B ∩ W₂
    ((u ∈ S₁ ∧ v ∈ S₄) ∨ (u ∈ S₄ ∧ v ∈ S₁)) ∨
      ((u ∈ S₂ ∧ v ∈ S₃) ∨ (u ∈ S₃ ∧ v ∈ S₂)) := by
  intro W₁ W₂ S₁ S₂ S₃ S₄
  obtain ⟨hW₁, hW₂⟩ := isIndepSet_chosenBipartition (IsIndepSet.isBipartite_induce_union hA hB)
  rw [isIndepSet_iff_isIndepBetween_self] at hA hB hW₁ hW₂
  have huW : u ∈ W₁ ∨ u ∈ W₂ := by
    by_cases h : u ∈ W₁
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩
  have hvW : v ∈ W₁ ∨ v ∈ W₂ := by
    by_cases h : v ∈ W₁
    · exact Or.inl h
    · exact Or.inr ⟨hv, h⟩
  rcases hu with huA | huB <;> rcases hv with hvA | hvB
  · exact False.elim (hA huA hvA hadj)
  · rcases huW with hu1 | hu2 <;> rcases hvW with hv1 | hv2
    · exact False.elim (hW₁ hu1 hv1 hadj)
    · exact Or.inl (Or.inl ⟨⟨huA, hu1⟩, ⟨hvB, hv2⟩⟩)
    · exact Or.inr (Or.inl ⟨⟨huA, hu2⟩, ⟨hvB, hv1⟩⟩)
    · exact False.elim (hW₂ hu2 hv2 hadj)
  · rcases huW with hu1 | hu2 <;> rcases hvW with hv1 | hv2
    · exact False.elim (hW₁ hu1 hv1 hadj)
    · exact Or.inr (Or.inr ⟨⟨huB, hu1⟩, ⟨hvA, hv2⟩⟩)
    · exact Or.inl (Or.inr ⟨⟨huB, hu2⟩, ⟨hvA, hv1⟩⟩)
    · exact False.elim (hW₂ hu2 hv2 hadj)
  · exact False.elim (hB huB hvB hadj)

/-- Inverse-side edge-restriction property on `(A', B') ∈ J(G)`: for `W₁ ⊔ W₂ = A' ∪ B'`, every
edge in `G[A' ∪ B']` runs between `S₁ = A' ∩ W₁` and `S₄ = A' ∩ W₂`, or between `S₂ = B' ∩ W₂`
and `S₃ = B' ∩ W₁`. -/
lemma bipartitePairSwap_edges_only_within_parts {G : SimpleGraph V} {A' B' : Set V}
    (hAB : IsBipartiteIndepPair G A' B') {u v : V}
    (hu : u ∈ A' ∪ B') (hv : v ∈ A' ∪ B') (hadj : G.Adj u v) :
    let W₁ := chosenBipartitionLeft G (A' ∪ B')
    let W₂ := (A' ∪ B') \ W₁
    let S₁ := A' ∩ W₁
    let S₄ := A' ∩ W₂
    let S₃ := B' ∩ W₁
    let S₂ := B' ∩ W₂
    ((u ∈ S₁ ∧ v ∈ S₄) ∨ (u ∈ S₄ ∧ v ∈ S₁)) ∨
      ((u ∈ S₂ ∧ v ∈ S₃) ∨ (u ∈ S₃ ∧ v ∈ S₂)) := by
  intro W₁ W₂ S₁ S₄ S₃ S₂
  obtain ⟨hW₁, hW₂⟩ := isIndepSet_chosenBipartition hAB.2
  rw [isIndepSet_iff_isIndepBetween_self] at hW₁ hW₂
  have huW : u ∈ W₁ ∨ u ∈ W₂ := by
    by_cases h : u ∈ W₁
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩
  have hvW : v ∈ W₁ ∨ v ∈ W₂ := by
    by_cases h : v ∈ W₁
    · exact Or.inl h
    · exact Or.inr ⟨hv, h⟩
  rcases hu with huA | huB <;> rcases hv with hvA | hvB
  · rcases huW with hu1 | hu2 <;> rcases hvW with hv1 | hv2
    · exact False.elim (hW₁ hu1 hv1 hadj)
    · exact Or.inl (Or.inl ⟨⟨huA, hu1⟩, ⟨hvA, hv2⟩⟩)
    · exact Or.inl (Or.inr ⟨⟨huA, hu2⟩, ⟨hvA, hv1⟩⟩)
    · exact False.elim (hW₂ hu2 hv2 hadj)
  · exact False.elim (hAB.1 huA hvB hadj)
  · exact False.elim (hAB.1 hvA huB hadj.symm)
  · rcases huW with hu1 | hu2 <;> rcases hvW with hv1 | hv2
    · exact False.elim (hW₁ hu1 hv1 hadj)
    · exact Or.inr (Or.inr ⟨⟨huB, hu1⟩, ⟨hvB, hv2⟩⟩)
    · exact Or.inr (Or.inl ⟨⟨huB, hu2⟩, ⟨hvB, hv1⟩⟩)
    · exact False.elim (hW₂ hu2 hv2 hadj)

/-- Injection $\mathcal{J}(G) \hookrightarrow \mathcal{I}(G \times K_2)$ sending `(A, B)` to
`A.disjSum B`, establishing $|\mathcal{J}(G)| \le i(G \times K_2)$. -/
lemma card_bipartiteIndepPairFinsets_le_bipartiteDoubleCover [Fintype V] (G : SimpleGraph V) :
    (bipartiteIndepPairFinsets G).card ≤ G.bipartiteDoubleCover.merrifieldSimmonsIndex := by
  classical
  rw [merrifieldSimmonsIndex_def]
  refine Finset.card_le_card_of_injOn (fun p ↦ p.1.disjSum p.2) ?_ ?_
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_coe, mem_bipartiteIndepPairFinsets] at hp
    have hAB := hp.1
    rw [Finset.mem_coe, mem_indepFinsets]
    intro x hx y hy _ hadj
    rcases x with u | u <;> rcases y with v | v
    · simp at hadj
    · have hu : u ∈ (A : Set V) := by simpa [Finset.mem_disjSum] using hx
      have hv : v ∈ (B : Set V) := by simpa [Finset.mem_disjSum] using hy
      exact hAB hu hv hadj
    · have hu : u ∈ (B : Set V) := by simpa [Finset.mem_disjSum] using hx
      have hv : v ∈ (A : Set V) := by simpa [Finset.mem_disjSum] using hy
      exact hAB hv hu hadj.symm
    · simp at hadj
  · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ heq
    ext v
    · simpa using Finset.ext_iff.mp heq (.inl v)
    · simpa using Finset.ext_iff.mp heq (.inr v)

/-- **Zhao's Bipartite Double-Cover Inequality**: for every finite graph `G`,
$i(G)^2 \le i(G \times K_2)$. -/
theorem merrifieldSimmonsIndex_bipartiteDoubleCover_ge_sq [Fintype V] (G : SimpleGraph V) :
    G.merrifieldSimmonsIndex ^ 2 ≤ G.bipartiteDoubleCover.merrifieldSimmonsIndex :=
  sq_merrifieldSimmonsIndex_le_bipartiteDoubleCover G

/-- Equality in Zhao's double-cover inequality holds if and only if `G` is bipartite. -/
theorem merrifieldSimmonsIndex_bipartiteDoubleCover_eq_sq_iff [Fintype V] (G : SimpleGraph V) :
    G.merrifieldSimmonsIndex ^ 2 = G.bipartiteDoubleCover.merrifieldSimmonsIndex ↔
      G.IsBipartite :=
  sq_merrifieldSimmonsIndex_eq_bipartiteDoubleCover_iff G

/-- Weighted hard-core double-cover inequality: for `0 ≤ lam`,
$P_G(\lambda)^2 \le P_{G \times K_2}(\lambda)$. -/
theorem aeval_independencePolynomial_bipartiteDoubleCover_ge_sq [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Polynomial.aeval lam G.independencePolynomial) ^ 2 ≤
      Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial :=
  sq_aeval_independencePolynomial_le_bipartiteDoubleCover G hlam

/-- Weighted hard-core double-cover equality criterion: for `0 < lam`,
$P_G(\lambda)^2 = P_{G \times K_2}(\lambda)$ if and only if `G` is bipartite. -/
theorem aeval_independencePolynomial_bipartiteDoubleCover_eq_sq_iff [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) :
    (Polynomial.aeval lam G.independencePolynomial) ^ 2 =
      Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial ↔ G.IsBipartite :=
  sq_aeval_independencePolynomial_eq_bipartiteDoubleCover_iff G hlam

end BipartiteSwapping

/-! ### 2. Alon--Kahn Conjecture and Zhao's Regular Graph Theorem -/

section ZhaoRegularTheorem

variable {V : Type*}

/-- The **Alon--Kahn Conjecture**: for every finite `d`-regular (`0 < d`) graph `G` on `n`
vertices, $i(G) \le i(K_{d,d})^{n / (2d)}$. -/
def AlonKahnRegularConjecture : Prop :=
  ∀ {n d : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
    0 < d → G.IsRegularOfDegree d →
      (G.merrifieldSimmonsIndex : ℝ) ≤
        ((completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) ^
          ((n : ℝ) / (2 * (d : ℝ)))

/-- Definitional unfolding of `AlonKahnRegularConjecture`. -/
theorem alonKahnRegularConjecture_def :
    AlonKahnRegularConjecture =
      ∀ {n d : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
        0 < d → G.IsRegularOfDegree d →
          (G.merrifieldSimmonsIndex : ℝ) ≤
            ((completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) ^
              ((n : ℝ) / (2 * (d : ℝ))) := by
  rfl

/-- Logical characterization of `AlonKahnRegularConjecture`. -/
@[simp]
theorem alonKahnRegularConjecture_iff :
    AlonKahnRegularConjecture ↔
      ∀ {n d : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
        0 < d → G.IsRegularOfDegree d →
          (G.merrifieldSimmonsIndex : ℝ) ≤
            ((completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) ^
              ((n : ℝ) / (2 * (d : ℝ))) := by
  exact Iff.rfl

/-- Universe-polymorphic transfer of `AlonKahnRegularConjecture` to an arbitrary finite vertex
type `V : Type u`. -/
theorem AlonKahnRegularConjecture.le_rpow.{u} (h : AlonKahnRegularConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} [invLF : G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
      ((completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) ^
        ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by simp [H] }
  have hH_reg : H.IsRegularOfDegree d := fun i ↦ by
    have hdeg_G : G.degree (e.symm i) = d := @hreg (e.symm i)
    rw [← H.card_neighborSet_eq_degree, ← hdeg_G,
      ← @SimpleGraph.card_neighborSet_eq_degree V G (e.symm i) (invLF (e.symm i))]
    refine @Fintype.card_congr _ _ _ (invLF (e.symm i))
      { toFun := fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e w, by simpa [H] using hw⟩
        left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.symm_apply_apply w) }
  have hH := h H hd hH_reg
  rwa [iso.merrifieldSimmonsIndex_eq]

/-- **Zhao's Regular Graph Theorem** in explicit $(2^{d+1}-1)^{|V|/(2d)}$ form: proved via
$i(G)^2 \le i(G \times K_2)$ and Kahn's bipartite regular bound on $G \times K_2$. -/
theorem zhao_regular_le_rpow [Fintype V] {G : SimpleGraph V} [invLF : G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
      ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  classical
  have hDC_reg : G.bipartiteDoubleCover.IsRegularOfDegree d :=
    @IsRegularOfDegree.onBipartiteDoubleCover _ G invLF d hreg inferInstance
  have hsq_nat : G.merrifieldSimmonsIndex ^ 2 ≤ G.bipartiteDoubleCover.merrifieldSimmonsIndex :=
    sq_merrifieldSimmonsIndex_le_bipartiteDoubleCover G
  have hsq : (G.merrifieldSimmonsIndex : ℝ) ^ 2 ≤
      (G.bipartiteDoubleCover.merrifieldSimmonsIndex : ℝ) := by
    exact_mod_cast hsq_nat
  have hkahn := kahn_bipartite_regular_le hd hDC_reg G.isBipartite_bipartiteDoubleCover
  have hB_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hexp : (Fintype.card (V ⊕ V) : ℝ) / (2 * (d : ℝ)) =
      ((Fintype.card V : ℝ) / (2 * (d : ℝ))) * 2 := by
    rw [Fintype.card_sum, ← two_mul]
    push_cast
    ring
  rw [hexp, Real.rpow_mul hB_nn, Real.rpow_two] at hkahn
  have hrhs_nn : 0 ≤ ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) :=
    Real.rpow_nonneg hB_nn _
  exact (sq_le_sq₀ (Nat.cast_nonneg _) hrhs_nn).mp (hsq.trans hkahn)

/-- **Zhao's Regular Graph Theorem**: for every finite `d`-regular (`0 < d`) graph `G` on `V`,
$i(G) \le i(K_{d,d})^{|V| / (2d)}$. -/
theorem zhao_regular_le [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
      ((completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) ^
        ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  rw [merrifieldSimmonsIndex_completeBipartiteGraph]
  have hcast : ((2 ^ (d + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (d + 1) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast]
  exact zhao_regular_le_rpow hd hreg

/-- Unconditional power-cleared `ℕ` form of Zhao's regular-graph bound, valid for all `d : ℕ`:
$i(G)^{2d} \le (2^{d+1}-1)^{|V|}$. -/
theorem zhao_regular_pow_le [Fintype V] {G : SimpleGraph V} [invLF : G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.merrifieldSimmonsIndex ^ (2 * d) ≤ (2 ^ (d + 1) - 1) ^ Fintype.card V := by
  classical
  have hDC_reg : G.bipartiteDoubleCover.IsRegularOfDegree d :=
    @IsRegularOfDegree.onBipartiteDoubleCover _ G invLF d hreg inferInstance
  have hkahn := kahn_bipartite_regular_pow_le hDC_reg G.isBipartite_bipartiteDoubleCover
  rw [Fintype.card_sum, ← two_mul, mul_comm 2 (Fintype.card V),
    pow_mul (2 ^ (d + 1) - 1)] at hkahn
  have hsq : (G.merrifieldSimmonsIndex ^ (2 * d)) ^ 2 ≤
      ((2 ^ (d + 1) - 1) ^ Fintype.card V) ^ 2 := by
    calc (G.merrifieldSimmonsIndex ^ (2 * d)) ^ 2
        = (G.merrifieldSimmonsIndex ^ 2) ^ (2 * d) := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ G.bipartiteDoubleCover.merrifieldSimmonsIndex ^ (2 * d) :=
          Nat.pow_le_pow_left (sq_merrifieldSimmonsIndex_le_bipartiteDoubleCover G) (2 * d)
      _ ≤ ((2 ^ (d + 1) - 1) ^ Fintype.card V) ^ 2 := hkahn
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

/-- Resolution of the **Alon--Kahn Conjecture** via Zhao's regular-graph theorem. -/
theorem alonKahnRegularConjecture_holds : AlonKahnRegularConjecture := by
  rw [alonKahnRegularConjecture_iff]
  intro n d G _ hd hreg
  simpa only [Fintype.card_fin] using zhao_regular_le hd hreg

/-- Every graph that is a disjoint union of copies of $K_{d,d}$ is bipartite. -/
theorem isBipartite_of_isDisjointUnionOfKdd {G : SimpleGraph V} {d : ℕ}
    (hG : IsDisjointUnionOfKdd G d) : G.IsBipartite := by
  classical
  let φ : ∀ C : G.ConnectedComponent,
      C.toSimpleGraph ≃g completeBipartiteGraph (Fin d) (Fin d) :=
    fun C ↦ Classical.choice (isDisjointUnionOfKdd_iff.mp hG C)
  let side : Fin d ⊕ Fin d → Fin 2 := fun x ↦ match x with | .inl _ => 0 | .inr _ => 1
  have hcol : ∀ (C₁ C₂ : G.ConnectedComponent) (h : C₁ = C₂) {u v : V}
      (hu : u ∈ C₁.supp) (hv : v ∈ C₂.supp), G.Adj u v →
      side (φ C₁ ⟨u, hu⟩) ≠ side (φ C₂ ⟨v, hv⟩) := by
    rintro C _ rfl u v hu hv hadj
    have hadjK : (completeBipartiteGraph (Fin d) (Fin d)).Adj
        (φ C ⟨u, hu⟩) (φ C ⟨v, hv⟩) := (φ C).map_adj_iff.mpr hadj
    rcases huφ : φ C ⟨u, hu⟩ with _ | _ <;> rcases hvφ : φ C ⟨v, hv⟩ with _ | _ <;>
      simp_all [side]
  refine ⟨Coloring.mk
    (fun v ↦ side (φ (G.connectedComponentMk v) ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩))
    ?_⟩
  intro u v hadj
  exact hcol (G.connectedComponentMk u) (G.connectedComponentMk v)
    (ConnectedComponent.eq.mpr hadj.reachable) _ _ hadj

/-- Sufficiency of equality in Zhao's regular-graph theorem: every disjoint union of copies of
$K_{d,d}$ (`0 < d`) achieves $i(G) = (2^{d+1}-1)^{|V|/(2d)}$. -/
theorem zhao_regular_eq_of_isDisjointUnionOfKdd [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 0 < d) (hG : IsDisjointUnionOfKdd G d) :
    (G.merrifieldSimmonsIndex : ℝ) =
      ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  classical
  exact kahn_bipartite_regular_eq_of_isDisjointUnionOfKdd hd hG

/-- Bipartiteness necessity for equality in Zhao's regular-graph theorem: any finite `d`-regular
(`0 < d`) graph `G` satisfying $i(G) = (2^{d+1}-1)^{|V|/(2d)}$ is bipartite. -/
theorem isBipartite_of_zhao_regular_eq [Fintype V] {G : SimpleGraph V} [invLF : G.LocallyFinite]
    {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    (heq : (G.merrifieldSimmonsIndex : ℝ) =
      ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ)))) :
    G.IsBipartite := by
  classical
  rw [← sq_merrifieldSimmonsIndex_eq_bipartiteDoubleCover_iff G]
  have hDC_reg : G.bipartiteDoubleCover.IsRegularOfDegree d :=
    @IsRegularOfDegree.onBipartiteDoubleCover _ G invLF d hreg inferInstance
  have hkahn := kahn_bipartite_regular_le hd hDC_reg G.isBipartite_bipartiteDoubleCover
  have hB_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hexp : (Fintype.card (V ⊕ V) : ℝ) / (2 * (d : ℝ)) =
      ((Fintype.card V : ℝ) / (2 * (d : ℝ))) * 2 := by
    rw [Fintype.card_sum, ← two_mul]
    push_cast
    ring
  rw [hexp, Real.rpow_mul hB_nn, Real.rpow_two, ← heq] at hkahn
  have hge : G.bipartiteDoubleCover.merrifieldSimmonsIndex ≤ G.merrifieldSimmonsIndex ^ 2 := by
    exact_mod_cast hkahn
  exact le_antisymm (sq_merrifieldSimmonsIndex_le_bipartiteDoubleCover G) hge

end ZhaoRegularTheorem

end Papers.arxiv_2405_18815
