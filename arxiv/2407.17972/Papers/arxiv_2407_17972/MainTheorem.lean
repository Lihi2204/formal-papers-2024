/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meike Weiß, Alice C. Niemeyer, "Strong
   Embeddings of 3-Connected Cubic Planar Graphs on Surfaces of non-negative Euler
   Characteristic", arXiv:2407.17972, https://arxiv.org/abs/2407.17972, DOI:
   https://doi.org/10.46298/dmtcs.16872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17972.StrongKleinBottle
public import Papers.arxiv_2407_17972.CyclicDualObstructions
public import Papers.arxiv_2407_17972.PrismGraph

/-!
# Main Classification Theorem and Existence/Enumeration Results for Strong Embeddings

Assembles the main classification theorem (Theorem 1) and all Section 4 existence,
non-existence, upper-bound, and exponential-multiplicity results of Weiß–Niemeyer
(`arXiv:2407.17972`) under standard Lean axioms:

1. **Theorem 1 (`main_final.tex:66-75`)**: explicit bijections between equivalence
   classes of strong embeddings of a finite 3-connected cubic planar graph $G$ on
   - the projective plane and $K_4$ subgraphs of $G^\ast$ (`strong_projective_equiv`,
     `strong_projective_equiv_planar`),
   - the torus and `Subgraph.IsStrongTorus` subgraphs ($K_{2,2,2}$ or non-adjacent-2-part
     $K_{2,2m}$ for $m \ge 1$) of $G^\ast$ (`strong_torus_equiv`, `strong_torus_equiv_planar`),
   - the Klein bottle and `Subgraph.IsStrongKleinBottle` subgraphs ($A_3, A_5, A_6$, or
     non-adjacent-2-part $K_{2,2m-1}$ for $m \ge 2$) of $G^\ast$ (`strong_kleinBottle_equiv`,
     `strong_kleinBottle_equiv_planar`).
2. **Corollary 21 (Section 4, `main_final.tex:527-536`)**:
   - if $G$ (`5 ≤ Nat.card V` when cyclically 4-edge-connected, or for any bipartite 3-connected
     cubic planar $G$) is bipartite or cyclically 4-edge-connected, it admits no strong embedding
     on the projective plane (`isEmpty_strong_projective_of_isBipartite`,
     `isEmpty_strong_projective_of_isCyclicallyEdgeConnected_four`, and combined disjunction
     `isEmpty_strong_projective_of_bipartite_or_cyclically_four`);
   - if $G$ (`5 ≤ Nat.card V`) is cyclically 5-edge-connected, it admits no strong embedding on the
     torus or the Klein bottle (`isEmpty_strong_torus_of_isCyclicallyEdgeConnected_five`,
     `isEmpty_strong_kleinBottle_of_isCyclicallyEdgeConnected_five`);
   - if $G$ is cyclically 4-edge-connected and not cyclically 5-edge-connected, it admits a strong
     embedding on the torus (`nonempty_strong_torus_of_cyclically_four_not_five`).
3. **Corollary 22 (Section 4, `main_final.tex:551-555`)**: any finite 3-connected cubic planar
graph $G$ has at
   most $|V(G)| / 2 - 1$ inequivalent strong embeddings on the projective plane
   (`natCard_strong_projective_le`).
4. **Theorem 23 (Section 4, `main_final.tex:563-575`)**: for $k \ge 3$ and $t \ge 2$,
   the $k$-prism graph `prismGraph k` admits at least $\binom{k}{2t}$ inequivalent strong torus
   embeddings and at least $\binom{k}{2t-1}$ inequivalent strong Klein-bottle embeddings
   (`choose_le_natCard_strong_torus_prismGraph`,
   `choose_le_natCard_strong_kleinBottle_prismGraph`). Specializing to `prismGraph (4 * t)`
   ($|V| = 8t$, $t \ge 2$) gives an explicit infinite family of 3-connected cubic planar graphs
   admitting at least $2^{|V|/4} = 2^{2t}$ inequivalent strong embeddings on both the torus and the
   Klein bottle simultaneously (`two_pow_le_natCard_strong_torus_prismGraph_four_mul`,
   `two_pow_le_natCard_strong_kleinBottle_prismGraph_four_mul`,
   `exists_cubic_planar_exponential_strong_torus_and_kleinBottle`).

## Main declarations

* `Papers.«arxiv-2407.17972».strong_projective_equiv`,
  `Papers.«arxiv-2407.17972».strong_torus_equiv`,
  `Papers.«arxiv-2407.17972».strong_kleinBottle_equiv`,
  `Papers.«arxiv-2407.17972».strong_projective_equiv_planar`,
  `Papers.«arxiv-2407.17972».strong_torus_equiv_planar`,
  `Papers.«arxiv-2407.17972».strong_kleinBottle_equiv_planar`.
* `Papers.«arxiv-2407.17972».isEmpty_strong_projective_of_isBipartite`,
  `Papers.«arxiv-2407.17972».isEmpty_strong_projective_of_isCyclicallyEdgeConnected_four`,
  `Papers.«arxiv-2407.17972».isEmpty_strong_projective_of_bipartite_or_cyclically_four`,
  `Papers.«arxiv-2407.17972».isEmpty_strong_torus_of_isCyclicallyEdgeConnected_five`,
  `Papers.«arxiv-2407.17972».isEmpty_strong_kleinBottle_of_isCyclicallyEdgeConnected_five`,
  `Papers.«arxiv-2407.17972».nonempty_strong_torus_of_cyclically_four_not_five`.
* `Papers.«arxiv-2407.17972».natCard_strong_projective_le`.
* `Papers.«arxiv-2407.17972».choose_le_natCard_strong_torus_prismGraph`,
  `Papers.«arxiv-2407.17972».choose_le_natCard_strong_kleinBottle_prismGraph`,
  `Papers.«arxiv-2407.17972».two_pow_le_natCard_strong_torus_prismGraph_four_mul`,
  `Papers.«arxiv-2407.17972».two_pow_le_natCard_strong_kleinBottle_prismGraph_four_mul`,
  `Papers.«arxiv-2407.17972».exists_cubic_planar_exponential_strong_torus_and_kleinBottle`.

## Source correspondence

* `main_final.tex`: Theorem 1 (`L66-75`), Corollary 21 (`L527-536`), Corollary 22 (`L551-555`),
  and Theorem 23 (`L563-575`). See `README.md#formalization-notes` for formalization notes on
  boundary-case wording in Theorem 1 item 2, Lemma 19, and Theorem 23.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv TauCeti

/-! ### 1. Theorem 1: Strong Embeddings Classification -/

private noncomputable def strongSurfaceEquiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) {P : EmbeddingScheme.EquivClass G → Prop}
    {P₀ : EmbeddingScheme G → Prop} {Q : (dualGraph M).Subgraph → Prop}
    (hP : ∀ E : EmbeddingScheme G, P (Quotient.mk (EmbeddingScheme.equivSetoid G) E) ↔ P₀ E)
    (hiff : ∀ T : Set (Sym2 V), P₀ (EmbeddingScheme.reembed M T) ↔ Q (twistedSubgraph hM h3 T))
    (hni : ∀ H : (dualGraph M).Subgraph, Q H → ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) :
    {q : EmbeddingScheme.EquivClass G // P q} ≃ {H : (dualGraph M).Subgraph // Q H} :=
  let e := (EmbeddingScheme.cubicReembedEquiv hcubic M).symm.trans (twistedEdgesEquivSubgraph hM h3)
  { toFun := fun q ↦ ⟨(e q.1).1, by
      obtain ⟨T, hT⟩ := (EmbeddingScheme.cubicReembedEquiv hcubic M).surjective q.1
      have hq := q.2
      rw [← hT, EmbeddingScheme.cubicReembedEquiv_apply, hP] at hq
      have heq : (e q.1).1 = twistedSubgraph hM h3 T.1 := by
        dsimp only [e]
        rw [← hT, Equiv.trans_apply, Equiv.symm_apply_apply, twistedEdgesEquivSubgraph_apply]
      exact heq ▸ (hiff T.1).mp hq⟩
    invFun := fun H ↦ ⟨e.symm ⟨H.1, hni H.1 H.2⟩, by
      set T := (twistedEdgesEquivSubgraph hM h3).symm ⟨H.1, hni H.1 H.2⟩
      have htw : twistedSubgraph hM h3 T.1 = H.1 :=
        congrArg Subtype.val ((twistedEdgesEquivSubgraph hM h3).apply_symm_apply _)
      change P (EmbeddingScheme.cubicReembedEquiv hcubic M T)
      rw [EmbeddingScheme.cubicReembedEquiv_apply, hP, hiff T.1, htw]
      exact H.2⟩
    left_inv := fun q ↦ Subtype.ext (e.symm_apply_apply q.1)
    right_inv := fun H ↦ Subtype.ext <| by
      dsimp only
      exact congrArg Subtype.val (e.apply_symm_apply ⟨H.1, hni H.1 H.2⟩) }

/-- **Theorem 1 (part 1, spherical rotation map form)**: one-to-one correspondence between
inequivalent strong embeddings of a finite 3-connected cubic planar graph `G` on the projective
plane and subgraphs of `dualGraph M` isomorphic to $K_4$ (`Subgraph.IsStrongProjective`). -/
noncomputable def strong_projective_equiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnProjectivePlane ∧ q.IsStrong} ≃
      {H : (dualGraph M).Subgraph // Subgraph.IsStrongProjective H} :=
  strongSurfaceEquiv hM h3 hcubic
    (fun E ↦ and_congr (EmbeddingScheme.EquivClass.isOnProjectivePlane_mk E)
      (EmbeddingScheme.EquivClass.isStrong_mk E))
    (reembed_isOnProjectivePlane_and_isStrong_iff_isStrongProjective hM h3 hcubic)
    (fun _ h ↦ h.no_isolated)

/-- **Theorem 1 (part 2, spherical rotation map form)**: one-to-one correspondence between
inequivalent strong embeddings of a finite 3-connected cubic planar graph `G` on the torus and
subgraphs of `dualGraph M` satisfying `Subgraph.IsStrongTorus` ($K_{2,2,2}$ or non-adjacent-2-part
$K_{2,2m}$ for $m \ge 1$). -/
noncomputable def strong_torus_equiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnTorus ∧ q.IsStrong} ≃
      {H : (dualGraph M).Subgraph // Subgraph.IsStrongTorus H} :=
  strongSurfaceEquiv hM h3 hcubic
    (fun E ↦ and_congr (EmbeddingScheme.EquivClass.isOnTorus_mk E)
      (EmbeddingScheme.EquivClass.isStrong_mk E))
    (reembed_isOnTorus_and_isStrong_iff_isStrongTorus hM h3 hcubic)
    (fun _ h ↦ h.no_isolated)

/-- **Theorem 1 (part 3, spherical rotation map form)**: one-to-one correspondence between
inequivalent strong embeddings of a finite 3-connected cubic planar graph `G` on the Klein bottle
and subgraphs of `dualGraph M` satisfying `Subgraph.IsStrongKleinBottle` ($A_3, A_5, A_6$, or
non-adjacent-2-part $K_{2,2m-1}$ for $m \ge 2$). -/
noncomputable def strong_kleinBottle_equiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnKleinBottle ∧ q.IsStrong} ≃
      {H : (dualGraph M).Subgraph // Subgraph.IsStrongKleinBottle H} :=
  strongSurfaceEquiv hM h3 hcubic
    (fun E ↦ and_congr (EmbeddingScheme.EquivClass.isOnKleinBottle_mk E)
      (EmbeddingScheme.EquivClass.isStrong_mk E))
    (reembed_isOnKleinBottle_and_isStrong_iff_isStrongKleinBottle hM h3 hcubic)
    (fun _ h ↦ h.no_isolated)

/-- **Theorem 1 (part 1, `IsWagnerPlanar` form)**: canonical bijection between inequivalent strong
projective-plane embeddings of `G` and $K_4$ subgraphs of `planarDualGraph h3 hplan`. -/
noncomputable def strong_projective_equiv_planar {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3)
    (hplan : G.IsWagnerPlanar) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnProjectivePlane ∧ q.IsStrong} ≃
      {H : (planarDualGraph h3 hplan).Subgraph // Subgraph.IsStrongProjective H} :=
  strong_projective_equiv (planarRotMap_isSpherical h3 hplan) h3 hcubic

/-- **Theorem 1 (part 2, `IsWagnerPlanar` form)**: canonical bijection between inequivalent strong
torus embeddings of `G` and `Subgraph.IsStrongTorus` subgraphs of `planarDualGraph h3 hplan`. -/
noncomputable def strong_torus_equiv_planar {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3)
    (hplan : G.IsWagnerPlanar) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnTorus ∧ q.IsStrong} ≃
      {H : (planarDualGraph h3 hplan).Subgraph // Subgraph.IsStrongTorus H} :=
  strong_torus_equiv (planarRotMap_isSpherical h3 hplan) h3 hcubic

/-- **Theorem 1 (part 3, `IsWagnerPlanar` form)**: canonical bijection between inequivalent strong
Klein-bottle embeddings of `G` and `Subgraph.IsStrongKleinBottle` subgraphs of
`planarDualGraph h3 hplan`. -/
noncomputable def strong_kleinBottle_equiv_planar {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3)
    (hplan : G.IsWagnerPlanar) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnKleinBottle ∧ q.IsStrong} ≃
      {H : (planarDualGraph h3 hplan).Subgraph // Subgraph.IsStrongKleinBottle H} :=
  strong_kleinBottle_equiv (planarRotMap_isSpherical h3 hplan) h3 hcubic

/-! ### 2. Section 4 Corollary 1: Cyclic Connectivity Criteria for Strong Embeddings -/

/-- **Section 4, Corollary 1 (item 1a)**: a finite bipartite 3-connected cubic planar graph admits
no strong embedding on the projective plane. -/
theorem isEmpty_strong_projective_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) (h3 : G.IsVertexConnected 3)
    (hplan : G.IsWagnerPlanar) (hbip : G.IsBipartite) :
    IsEmpty {q : EmbeddingScheme.EquivClass G // q.IsOnProjectivePlane ∧ q.IsStrong} :=
  ⟨fun q ↦ not_isStrongProjective_of_isBipartite_cubic hcubic h3
    (planarRotMap_isSpherical h3 hplan) hbip
    (strong_projective_equiv_planar h3 hcubic hplan q).1
    (strong_projective_equiv_planar h3 hcubic hplan q).2⟩

/-- **Section 4, Corollary 1 (item 1b)**: a finite cyclically 4-edge-connected 3-connected cubic
planar graph with `5 ≤ Nat.card V` admits no strong embedding on the projective plane. -/
theorem isEmpty_strong_projective_of_isCyclicallyEdgeConnected_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar)
    (h4 : G.IsCyclicallyEdgeConnected 4) (hV : 5 ≤ Nat.card V) :
    IsEmpty {q : EmbeddingScheme.EquivClass G // q.IsOnProjectivePlane ∧ q.IsStrong} :=
  ⟨fun q ↦ not_isStrongProjective_of_isCyclicallyEdgeConnected_four hcubic h3 h4 hV
    (planarRotMap_isSpherical h3 hplan)
    (strong_projective_equiv_planar h3 hcubic hplan q).1
    (strong_projective_equiv_planar h3 hcubic hplan q).2⟩

/-- **Section 4, Corollary 1 (item 1, combined)**: if a finite 3-connected cubic planar graph `G`
with `5 ≤ Nat.card V` is bipartite or cyclically 4-edge-connected, then `G` has no strong embedding
on the projective plane. -/
theorem isEmpty_strong_projective_of_bipartite_or_cyclically_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) (hV : 5 ≤ Nat.card V)
    (h : G.IsBipartite ∨ G.IsCyclicallyEdgeConnected 4) :
    IsEmpty {q : EmbeddingScheme.EquivClass G // q.IsOnProjectivePlane ∧ q.IsStrong} :=
  h.elim (isEmpty_strong_projective_of_isBipartite hcubic h3 hplan)
    (fun h4 ↦ isEmpty_strong_projective_of_isCyclicallyEdgeConnected_four hcubic h3 hplan h4 hV)

/-- **Section 4, Corollary 1 (item 2a)**: if a finite 3-connected cubic planar graph `G` with
`5 ≤ Nat.card V` is cyclically 5-edge-connected, then `G` has no strong embedding on the torus. -/
theorem isEmpty_strong_torus_of_isCyclicallyEdgeConnected_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar)
    (h5 : G.IsCyclicallyEdgeConnected 5) (hV : 5 ≤ Nat.card V) :
    IsEmpty {q : EmbeddingScheme.EquivClass G // q.IsOnTorus ∧ q.IsStrong} :=
  ⟨fun q ↦ not_isStrongTorus_of_isCyclicallyEdgeConnected_five hcubic h3 h5 hV
    (planarRotMap_isSpherical h3 hplan)
    (strong_torus_equiv_planar h3 hcubic hplan q).1
    (strong_torus_equiv_planar h3 hcubic hplan q).2⟩

/-- **Section 4, Corollary 1 (item 2b)**: if a finite 3-connected cubic planar graph `G` with
`5 ≤ Nat.card V` is cyclically 5-edge-connected, then `G` has no strong embedding on the Klein
bottle. -/
theorem isEmpty_strong_kleinBottle_of_isCyclicallyEdgeConnected_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar)
    (h5 : G.IsCyclicallyEdgeConnected 5) (hV : 5 ≤ Nat.card V) :
    IsEmpty {q : EmbeddingScheme.EquivClass G // q.IsOnKleinBottle ∧ q.IsStrong} :=
  ⟨fun q ↦ not_isStrongKleinBottle_of_isCyclicallyEdgeConnected_five hcubic h3 h5 hV
    (planarRotMap_isSpherical h3 hplan)
    (strong_kleinBottle_equiv_planar h3 hcubic hplan q).1
    (strong_kleinBottle_equiv_planar h3 hcubic hplan q).2⟩

/-- **Section 4, Corollary 1 (item 3)**: if a finite 3-connected cubic planar graph `G` is
cyclically 4-edge-connected and not cyclically 5-edge-connected, then `G` admits a strong embedding
on the torus. -/
theorem nonempty_strong_torus_of_cyclically_four_not_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar)
    (h4 : G.IsCyclicallyEdgeConnected 4) (hnot5 : ¬ G.IsCyclicallyEdgeConnected 5) :
    Nonempty {q : EmbeddingScheme.EquivClass G // q.IsOnTorus ∧ q.IsStrong} := by
  obtain ⟨H, hH⟩ := exists_isStrongTorus_of_cyclically_four_not_five hcubic h3 h4 hnot5
    (planarRotMap_isSpherical h3 hplan)
  exact ⟨(strong_torus_equiv_planar h3 hcubic hplan).symm ⟨H, hH⟩⟩

/-! ### 3. Section 4 Corollary 2: Linear Upper Bound on Strong Projective-Plane Embeddings -/

/-- **Section 4, Corollary 2**: a finite 3-connected cubic planar graph `G` admits at most
`Nat.card V / 2 - 1` inequivalent strong embeddings on the projective plane. -/
theorem natCard_strong_projective_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) (h3 : G.IsVertexConnected 3)
    (hplan : G.IsWagnerPlanar) :
    Nat.card {q : EmbeddingScheme.EquivClass G // q.IsOnProjectivePlane ∧ q.IsStrong} ≤
      Nat.card V / 2 - 1 := by
  rw [Nat.card_congr (strong_projective_equiv_planar h3 hcubic hplan)]
  exact natCard_isStrongProjective_le_of_cubic hcubic h3 (planarRotMap_isSpherical h3 hplan)

/-! ### 4. Section 4 Theorem: Exponentially Many Strong Torus and Klein-Bottle Embeddings -/

/-- **Section 4 Theorem (torus binomial lower bound)**: for `3 ≤ k` and `2 ≤ t`, `prismGraph k`
admits at least $\binom{k}{2t}$ inequivalent strong embeddings on the torus. -/
theorem choose_le_natCard_strong_torus_prismGraph {k t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) :
    Nat.choose k (2 * t) ≤
      Nat.card {q : EmbeddingScheme.EquivClass (prismGraph k) // q.IsOnTorus ∧ q.IsStrong} := by
  rw [Nat.card_congr (strong_torus_equiv (prismRotMap_isSpherical hk)
    (prismGraph_isVertexConnected_three hk) (prismGraph_isRegularOfDegree_three hk))]
  exact choose_le_card_strongTorus_prismDual hk ht

/-- **Section 4 Theorem (Klein-bottle binomial lower bound)**: for `3 ≤ k` and `2 ≤ t`,
`prismGraph k` admits at least $\binom{k}{2t - 1}$ inequivalent strong embeddings on the Klein
bottle. -/
theorem choose_le_natCard_strong_kleinBottle_prismGraph {k t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) :
    Nat.choose k (2 * t - 1) ≤
      Nat.card {q : EmbeddingScheme.EquivClass (prismGraph k) //
        q.IsOnKleinBottle ∧ q.IsStrong} := by
  rw [Nat.card_congr (strong_kleinBottle_equiv (prismRotMap_isSpherical hk)
    (prismGraph_isVertexConnected_three hk) (prismGraph_isRegularOfDegree_three hk))]
  exact choose_le_card_strongKleinBottle_prismDual hk ht

private lemma two_mul_choose_le_add_two {n k : ℕ} (hk : 1 ≤ k) :
    2 * Nat.choose n k ≤ Nat.choose (n + 2) (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change 2 * Nat.choose n (j + 1) ≤ Nat.choose ((n + 1) + 1) ((j + 1) + 1)
  rw [Nat.choose_succ_succ (n + 1) (j + 1), Nat.choose_succ_succ n (j + 1),
    Nat.choose_succ_succ n j]
  simp only [Nat.succ_eq_add_one]
  omega

private lemma four_mul_choose_le_add_four {n k : ℕ} (hk : 1 ≤ k) :
    4 * Nat.choose n k ≤ Nat.choose (n + 4) (k + 2) := by
  have h1 := two_mul_choose_le_add_two (n := n) hk
  have h2 := two_mul_choose_le_add_two (n := n + 2) (k := k + 1) (by omega)
  rw [show n + 2 + 2 = n + 4 by omega, show k + 1 + 1 = k + 2 by omega] at h2
  omega

private lemma two_pow_two_mul_le_choose_even {t : ℕ} (ht : 2 ≤ t) :
    2 ^ (2 * t) ≤ Nat.choose (4 * t) (2 * t) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep := four_mul_choose_le_add_four (n := 4 * m) (k := 2 * m) (by omega)
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    rw [hpow, show 4 * (m + 1) = 4 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
    omega

private lemma two_pow_two_mul_le_choose_odd {t : ℕ} (ht : 2 ≤ t) :
    2 ^ (2 * t) ≤ Nat.choose (4 * t) (2 * t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep := four_mul_choose_le_add_four (n := 4 * m) (k := 2 * m - 1) (by omega)
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (m * 2) := by
      rw [show 2 * (m + 1) = m * 2 + 2 by omega, pow_add]
      ring
    rw [show m * 2 = 2 * m by omega] at hpow
    rw [hpow, show 4 * (m + 1) = 4 * m + 4 by omega, show 2 * (m + 1) - 1 = 2 * m - 1 + 2 by omega]
    omega

/-- **Section 4 Theorem (explicit exponential torus bound)**: for every `2 ≤ t`, the 3-connected
cubic planar graph `prismGraph (4 * t)` of order `8 * t` admits at least $2^{2t} = 2^{|V|/4}$
inequivalent strong embeddings on the torus. -/
theorem two_pow_le_natCard_strong_torus_prismGraph_four_mul {t : ℕ} (ht : 2 ≤ t) :
    2 ^ (2 * t) ≤
      Nat.card {q : EmbeddingScheme.EquivClass (prismGraph (4 * t)) //
        q.IsOnTorus ∧ q.IsStrong} :=
  (two_pow_two_mul_le_choose_even ht).trans
    (choose_le_natCard_strong_torus_prismGraph (by omega) ht)

/-- **Section 4 Theorem (explicit exponential Klein-bottle bound)**: for every `2 ≤ t`, the
3-connected cubic planar graph `prismGraph (4 * t)` of order `8 * t` admits at least
$2^{2t} = 2^{|V|/4}$ inequivalent strong embeddings on the Klein bottle. -/
theorem two_pow_le_natCard_strong_kleinBottle_prismGraph_four_mul {t : ℕ} (ht : 2 ≤ t) :
    2 ^ (2 * t) ≤
      Nat.card {q : EmbeddingScheme.EquivClass (prismGraph (4 * t)) //
        q.IsOnKleinBottle ∧ q.IsStrong} :=
  (two_pow_two_mul_le_choose_odd ht).trans
    (choose_le_natCard_strong_kleinBottle_prismGraph (by omega) ht)

/-- **Section 4 Theorem (asymptotic / unbounded-order family formulation)**: for every threshold
`N`, there exists a finite 3-connected cubic planar graph `G` with `N ≤ Fintype.card V` admitting at
least $2^{|V|/4}$ inequivalent strong embeddings on both the torus and the Klein bottle. -/
theorem exists_cubic_planar_exponential_strong_torus_and_kleinBottle (N : ℕ) :
    ∃ (k : ℕ) (_ : 3 ≤ k),
      let G := prismGraph k
      N ≤ Fintype.card (Bool × Fin k) ∧
      G.IsVertexConnected 3 ∧
      G.IsRegularOfDegree 3 ∧
      G.IsWagnerPlanar ∧
      2 ^ (Fintype.card (Bool × Fin k) / 4) ≤
        Nat.card {q : EmbeddingScheme.EquivClass G // q.IsOnTorus ∧ q.IsStrong} ∧
      2 ^ (Fintype.card (Bool × Fin k) / 4) ≤
        Nat.card {q : EmbeddingScheme.EquivClass G // q.IsOnKleinBottle ∧ q.IsStrong} := by
  let t : ℕ := max 2 N
  have ht : 2 ≤ t := le_max_left 2 N
  have hk : 3 ≤ 4 * t := by omega
  refine ⟨4 * t, hk, ?_, prismGraph_isVertexConnected_three hk,
    prismGraph_isRegularOfDegree_three hk, prismGraph_isWagnerPlanar hk, ?_, ?_⟩
  · rw [prismGraph_card_verts]
    have hN : N ≤ t := le_max_right 2 N
    omega
  · rw [prismGraph_card_verts, show 2 * (4 * t) / 4 = 2 * t by omega]
    exact two_pow_le_natCard_strong_torus_prismGraph_four_mul ht
  · rw [prismGraph_card_verts, show 2 * (4 * t) / 4 = 2 * t by omega]
    exact two_pow_le_natCard_strong_kleinBottle_prismGraph_four_mul ht

end Papers.arxiv_2407_17972
