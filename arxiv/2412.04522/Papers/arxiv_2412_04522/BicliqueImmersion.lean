module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, Zijian Deng, "A simple proof of
   the existence of complete bipartite graph immersion in graphs with independence number two",
   arXiv:2412.04522, https://arxiv.org/abs/2412.04522. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphImmersion.FourCycleFree
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2412_04522.AlphaCritical
public import Papers.arxiv_2412_04522.Preliminaries

/-!
# Section 2 (Part II): $C_4$-Freeness, Complete Bipartite Immersions, and Chromatic Corollary

Completes the formalization of Rong Chen and Zijian Deng, *"A simple proof of the existence of
complete bipartite graph immersion in graphs with independence number two"* (`arXiv:2412.04522`):

1. **Common-neighbor clique property (Claim 2.5)**:
   `isClique_commonNeighbors_of_isMinBicliqueCounterexample` shows that in an $\alpha$-critical
   vertex-minimal counterexample `(G, ℓ)`, the common neighborhood $C = N(x) \cap N(y)$ of any
   non-adjacent pair $\{x, y\}$ induces a clique in $G$.
2. **$C_4$-freeness of minimal counterexamples**:
   `not_hasInducedCycle_four_of_isMinBicliqueCounterexample` deduces from the clique property of
   common neighborhoods that no $\alpha$-critical vertex-minimal counterexample contains an
   induced $4$-cycle.
3. **Complete bipartite graph immersion theorem (Theorem 1.4)**:
   Combining `exists_isMinBicliqueCounterexample_isAlphaCritical`, $C_4$-freeness, and Quiroz's
   theorem (`SimpleGraph.hasCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four`),
   proves `hasImmersion_completeBipartiteGraph_of_indepNum_eq_two` (plus `Nat.card`,
   `G.indepNum ≤ 2`, arbitrary `(a, b)`, and `IsEdgeLiftImmersion` formulations).
4. **Chromatic Woodall–Seymour immersion corollary**:
   Applying `SimpleGraph.hasImmersion_completeBipartiteGraph_chromaticNumber_of_forall_ceil_half`
   proves `hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two` (and
   `G.indepNum ≤ 2` / `IsEdgeLiftImmersion` formulations): every finite graph with $\alpha(G) = 2$
   contains $K_{\ell, \chi(G) - \ell}$ as an immersion for all $1 \le \ell < \chi(G)$.
5. **Intended-domain and sharpness witnesses**:
   Concrete verifications on the join $C_4 \vee K_5$ (`(cycleGraph 4).join (⊤ : SimpleGraph
   (Fin 5))`, containing an induced $C_4$ with $\alpha = 2$) and boundary sharpness on $K_4$.

## Main declarations

All declarations live in `Papers.arxiv_2412_04522`:

* `isClique_commonNeighbors_of_isMinBicliqueCounterexample`
* `not_hasInducedCycle_four_of_isMinBicliqueCounterexample`
* `hasImmersion_completeBipartiteGraph_of_indepNum_eq_two`
* `hasImmersion_completeBipartiteGraph_natCard_of_indepNum_eq_two`
* `isEdgeLiftImmersion_completeBipartiteGraph_of_indepNum_eq_two`
* `hasImmersion_completeBipartiteGraph_of_indepNum_le_two`
* `isEdgeLiftImmersion_completeBipartiteGraph_of_indepNum_le_two`
* `hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two`
* `hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_le_two`
* `isEdgeLiftImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two`

## Source correspondence

Corresponds to `main.tex`:
* Lines 159–160 (`Theorem \ref{thm4}`) and line 295 —
  `hasImmersion_completeBipartiteGraph_of_indepNum_eq_two`,
  `hasImmersion_completeBipartiteGraph_natCard_of_indepNum_eq_two`,
  `isEdgeLiftImmersion_completeBipartiteGraph_of_indepNum_eq_two`,
  `hasImmersion_completeBipartiteGraph_of_indepNum_le_two`.
* Line 161 (immersion version of Woodall–Seymour for $\alpha(G) = 2$) —
  `hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two`,
  `hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_le_two`,
  `isEdgeLiftImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two`.
* Lines 268–291 (`Claim \ref{claim4}`) —
  `isClique_commonNeighbors_of_isMinBicliqueCounterexample`.
* Line 294 (`C_4`-freeness of minimal counterexample) —
  `not_hasInducedCycle_four_of_isMinBicliqueCounterexample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_04522

open SimpleGraph

/-! ### 1. Common-Neighbor Clique Property and $C_4$-Freeness -/

section CommonNeighborClique

private lemma same_pair_sym2_eq {V : Type*} {A B : Set V} {a₁ a₂ b₁ b₂ : V}
    (hAB : Disjoint A B) (ha₁ : a₁ ∈ A) (hb₂ : b₂ ∈ B)
    (heq : s(a₁, b₁) = s(a₂, b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨ha, hb⟩ | ⟨hab, _⟩
  · exact ⟨ha, hb⟩
  · exact False.elim (Set.disjoint_left.mp hAB ha₁ (hab ▸ hb₂))

private lemma finset_card_toFinset_eq_ncard {V : Type*} (S : Set V) [Fintype S] :
    S.toFinset.card = S.ncard := by
  rw [← Set.ncard_coe_finset S.toFinset, Set.coe_toFinset]

private lemma sym2_fin5_neq {a b c d : Fin 5} (h : s(a, b) = s(c, d))
    (h1 : (a.val == c.val && b.val == d.val) = false)
    (h2 : (a.val == d.val && b.val == c.val) = false) : False := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp at h1
  · simp at h2

private noncomputable def smallCaseWalkLR {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    {u v : V} {L₀ X₁ R₀ Y₁ Z : Finset V} {n₀ k₁ r₀ k₂ q : ℕ}
    (hL₀_sub_X : ∀ w ∈ L₀, w ∈ X) (hX₁_sub_X : ∀ w ∈ X₁, w ∈ X)
    (hR₀_sub_X : ∀ w ∈ R₀, w ∈ X)
    (hX₁_sub : ∀ w ∈ X₁, w ∈ nonCompleteSubset G X {v})
    (hY₁_sub : ∀ w ∈ Y₁, w ∈ nonCompleteSubset G Y {u})
    (hL₀_disj_R₀ : Disjoint L₀ R₀) (hX₁_disj_R₀ : Disjoint X₁ R₀)
    (hY₁_disj_Z : Disjoint Y₁ Z)
    (hZ_sub : ∀ w ∈ Z, w ∈ nonCompleteSubset G Y {v})
    (hL₀_sub : ∀ w ∈ L₀, w ∈ nonCompleteSubset G X {u})
    (hX_clique : G.IsClique X) (hY_clique : G.IsClique Y)
    (hXu_comp_Yu : G.IsCompleteBetween (nonCompleteSubset G X {u}) (nonCompleteSubset G Y {u}))
    (hXv_comp_Yv : G.IsCompleteBetween (nonCompleteSubset G X {v}) (nonCompleteSubset G Y {v}))
    (eL₀ : Fin n₀ ≃ L₀) (eL₁ : Fin k₁ ≃ X₁)
    (eR₀ : Fin r₀ ≃ R₀) (eR₁ : Fin k₂ ≃ Y₁) (eZ : Fin q ≃ Z)
    (hk1_lt_q : k₁ < q) (hk2_lt_q : k₂ < q) :
    ∀ (a : Fin n₀ ⊕ Fin k₁) (b : Fin r₀ ⊕ Fin k₂),
      G.Walk (Sum.elim (fun i ↦ (eL₀ i).1) (fun i ↦ (eL₁ i).1) a)
        (Sum.elim (fun j ↦ (eR₀ j).1) (fun j ↦ (eR₁ j).1) b)
  | .inl i, .inl j =>
      (hX_clique (hL₀_sub_X _ (eL₀ i).2) (hR₀_sub_X _ (eR₀ j).2)
        (fun h ↦ Finset.disjoint_left.mp hL₀_disj_R₀ (eL₀ i).2 (h ▸ (eR₀ j).2))).toWalk
  | .inr i, .inl j =>
      (hX_clique (hX₁_sub_X _ (eL₁ i).2) (hR₀_sub_X _ (eR₀ j).2)
        (fun h ↦ Finset.disjoint_left.mp hX₁_disj_R₀ (eL₁ i).2 (h ▸ (eR₀ j).2))).toWalk
  | .inl i, .inr j =>
      (hXu_comp_Yu (hL₀_sub _ (eL₀ i).2) (hY₁_sub _ (eR₁ j).2)).toWalk
  | .inr i, .inr j =>
      let z := (eZ (Fin.castLE hk1_lt_q.le i + Fin.castLE hk2_lt_q.le j)).1
      let hzZ := (eZ (Fin.castLE hk1_lt_q.le i + Fin.castLE hk2_lt_q.le j)).2
      have hadj1 : G.Adj (eL₁ i).1 z :=
        hXv_comp_Yv (hX₁_sub _ (eL₁ i).2) (hZ_sub _ hzZ)
      have hadj2 : G.Adj z (eR₁ j).1 :=
        hY_clique (hZ_sub _ hzZ).1 (hY₁_sub _ (eR₁ j).2).1
          (fun h ↦ Finset.disjoint_left.mp hY₁_disj_Z (eR₁ j).2 (h ▸ hzZ))
      Walk.cons hadj1 (Walk.cons hadj2 .nil)

private lemma smallCaseWalkLR_isPath {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    {u v : V} {L₀ X₁ R₀ Y₁ Z : Finset V} {n₀ k₁ r₀ k₂ q : ℕ}
    (hL₀_sub_X : ∀ w ∈ L₀, w ∈ X) (hX₁_sub_X : ∀ w ∈ X₁, w ∈ X)
    (hR₀_sub_X : ∀ w ∈ R₀, w ∈ X)
    (hX₁_sub : ∀ w ∈ X₁, w ∈ nonCompleteSubset G X {v})
    (hY₁_sub : ∀ w ∈ Y₁, w ∈ nonCompleteSubset G Y {u})
    (hL₀_disj_R₀ : Disjoint L₀ R₀) (hX₁_disj_R₀ : Disjoint X₁ R₀)
    (hY₁_disj_Z : Disjoint Y₁ Z)
    (hX_disj_Y₁ : Disjoint X (Y₁ : Set V)) (hX_disj_Z : Disjoint X (Z : Set V))
    (hZ_sub : ∀ w ∈ Z, w ∈ nonCompleteSubset G Y {v})
    (hL₀_sub : ∀ w ∈ L₀, w ∈ nonCompleteSubset G X {u})
    (hX_clique : G.IsClique X) (hY_clique : G.IsClique Y)
    (hXu_comp_Yu : G.IsCompleteBetween (nonCompleteSubset G X {u}) (nonCompleteSubset G Y {u}))
    (hXv_comp_Yv : G.IsCompleteBetween (nonCompleteSubset G X {v}) (nonCompleteSubset G Y {v}))
    (eL₀ : Fin n₀ ≃ L₀) (eL₁ : Fin k₁ ≃ X₁)
    (eR₀ : Fin r₀ ≃ R₀) (eR₁ : Fin k₂ ≃ Y₁) (eZ : Fin q ≃ Z)
    (hk1_lt_q : k₁ < q) (hk2_lt_q : k₂ < q)
    (a : Fin n₀ ⊕ Fin k₁) (b : Fin r₀ ⊕ Fin k₂) :
    (smallCaseWalkLR hL₀_sub_X hX₁_sub_X hR₀_sub_X hX₁_sub hY₁_sub hL₀_disj_R₀ hX₁_disj_R₀
      hY₁_disj_Z hZ_sub hL₀_sub hX_clique hY_clique hXu_comp_Yu hXv_comp_Yv
      eL₀ eL₁ eR₀ eR₁ eZ hk1_lt_q hk2_lt_q a b).IsPath := by
  rcases a with i | i <;> rcases b with j | j
  · exact Walk.IsPath.of_adj _
  · exact Walk.IsPath.of_adj _
  · exact Walk.IsPath.of_adj _
  · rw [Walk.isPath_def]
    dsimp only [smallCaseWalkLR, Sum.elim]
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨?_, ?_⟩
    · rintro (h | h)
      · exact Set.disjoint_left.mp hX_disj_Z (hX₁_sub_X _ (eL₁ i).2) (h ▸ (eZ _).2)
      · exact Set.disjoint_left.mp hX_disj_Y₁ (hX₁_sub_X _ (eL₁ i).2) (h ▸ (eR₁ j).2)
    · intro h
      exact Finset.disjoint_left.mp hY₁_disj_Z (h ▸ (eR₁ j).2) (eZ _).2

private lemma smallCaseWalkLR_disj {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    {u v : V} {L₀ X₁ R₀ Y₁ Z : Finset V} {n₀ k₁ r₀ k₂ q : ℕ}
    (hL₀_sub_X : ∀ w ∈ L₀, w ∈ X) (hX₁_sub_X : ∀ w ∈ X₁, w ∈ X)
    (hR₀_sub_X : ∀ w ∈ R₀, w ∈ X)
    (hX₁_sub : ∀ w ∈ X₁, w ∈ nonCompleteSubset G X {v})
    (hY₁_sub : ∀ w ∈ Y₁, w ∈ nonCompleteSubset G Y {u})
    (hL₀_disj_X₁ : Disjoint L₀ X₁) (hL₀_disj_R₀ : Disjoint L₀ R₀)
    (hX₁_disj_R₀ : Disjoint X₁ R₀) (hY₁_disj_Z : Disjoint Y₁ Z)
    (hX_disj_Y₁ : Disjoint X (Y₁ : Set V)) (hX_disj_Z : Disjoint X (Z : Set V))
    (hZ_sub : ∀ w ∈ Z, w ∈ nonCompleteSubset G Y {v})
    (hL₀_sub : ∀ w ∈ L₀, w ∈ nonCompleteSubset G X {u})
    (hX_clique : G.IsClique X) (hY_clique : G.IsClique Y)
    (hXu_comp_Yu : G.IsCompleteBetween (nonCompleteSubset G X {u}) (nonCompleteSubset G Y {u}))
    (hXv_comp_Yv : G.IsCompleteBetween (nonCompleteSubset G X {v}) (nonCompleteSubset G Y {v}))
    (eL₀ : Fin n₀ ≃ L₀) (eL₁ : Fin k₁ ≃ X₁)
    (eR₀ : Fin r₀ ≃ R₀) (eR₁ : Fin k₂ ≃ Y₁) (eZ : Fin q ≃ Z)
    (hk1_lt_q : k₁ < q) (hk2_lt_q : k₂ < q)
    {a₁ a₂ : Fin n₀ ⊕ Fin k₁} {b₁ b₂ : Fin r₀ ⊕ Fin k₂} {e : Sym2 V}
    (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂)
    (he₁ : e ∈ (smallCaseWalkLR hL₀_sub_X hX₁_sub_X hR₀_sub_X hX₁_sub hY₁_sub hL₀_disj_R₀
      hX₁_disj_R₀ hY₁_disj_Z hZ_sub hL₀_sub hX_clique hY_clique hXu_comp_Yu hXv_comp_Yv
      eL₀ eL₁ eR₀ eR₁ eZ hk1_lt_q hk2_lt_q a₁ b₁).edges)
    (he₂ : e ∈ (smallCaseWalkLR hL₀_sub_X hX₁_sub_X hR₀_sub_X hX₁_sub hY₁_sub hL₀_disj_R₀
      hX₁_disj_R₀ hY₁_disj_Z hZ_sub hL₀_sub hX_clique hY_clique hXu_comp_Yu hXv_comp_Yv
      eL₀ eL₁ eR₀ eR₁ eZ hk1_lt_q hk2_lt_q a₂ b₂).edges) : False := by
  classical
  let zMid (i : Fin k₁) (j : Fin k₂) : V :=
    (eZ (Fin.castLE hk1_lt_q.le i + Fin.castLE hk2_lt_q.le j)).1
  have hzMid_inj_right : ∀ i j₁ j₂, zMid i j₁ = zMid i j₂ → j₁ = j₂ := fun i j₁ j₂ heq ↦
    Fin.ext (by simpa using congrArg Fin.val (add_left_cancel (eZ.injective (Subtype.ext heq))))
  have hzMid_inj_left : ∀ i₁ i₂ j, zMid i₁ j = zMid i₂ j → i₁ = i₂ := fun i₁ i₂ j heq ↦
    Fin.ext (by simpa using congrArg Fin.val (add_right_cancel (eZ.injective (Subtype.ext heq))))
  let pairTag : V → Fin 5 := fun w ↦
    if w ∈ L₀ then 0 else if w ∈ X₁ then 1 else if w ∈ R₀ then 2 else if w ∈ Y₁ then 3 else 4
  have htag_L0 : ∀ {w}, w ∈ L₀ → pairTag w = 0 := fun {w} hw ↦ by simp [pairTag, hw]
  have htag_L1 : ∀ {w}, w ∈ X₁ → pairTag w = 1 := fun {w} hw ↦ by
    have h0 : w ∉ L₀ := fun h ↦ Finset.disjoint_left.mp hL₀_disj_X₁ h hw
    simp [pairTag, h0, hw]
  have htag_R0 : ∀ {w}, w ∈ R₀ → pairTag w = 2 := fun {w} hw ↦ by
    have h0 : w ∉ L₀ := fun h ↦ Finset.disjoint_left.mp hL₀_disj_R₀ h hw
    have h1 : w ∉ X₁ := fun h ↦ Finset.disjoint_left.mp hX₁_disj_R₀ h hw
    simp [pairTag, h0, h1, hw]
  have htag_R1 : ∀ {w}, w ∈ Y₁ → pairTag w = 3 := fun {w} hw ↦ by
    have hX : w ∉ X := fun h ↦ Set.disjoint_left.mp hX_disj_Y₁ h hw
    have h0 : w ∉ L₀ := fun h ↦ hX (hL₀_sub_X _ h)
    have h1 : w ∉ X₁ := fun h ↦ hX (hX₁_sub_X _ h)
    have h2 : w ∉ R₀ := fun h ↦ hX (hR₀_sub_X _ h)
    simp [pairTag, h0, h1, h2, hw]
  have htag_Z : ∀ {w}, w ∈ Z → pairTag w = 4 := fun {w} hw ↦ by
    have hX : w ∉ X := fun h ↦ Set.disjoint_left.mp hX_disj_Z h hw
    have h0 : w ∉ L₀ := fun h ↦ hX (hL₀_sub_X _ h)
    have h1 : w ∉ X₁ := fun h ↦ hX (hX₁_sub_X _ h)
    have h2 : w ∉ R₀ := fun h ↦ hX (hR₀_sub_X _ h)
    have h3 : w ∉ Y₁ := fun h ↦ Finset.disjoint_left.mp hY₁_disj_Z h hw
    simp [pairTag, h0, h1, h2, h3]
  have hwalkLR_edge : ∀ {a b e'},
      e' ∈ (smallCaseWalkLR hL₀_sub_X hX₁_sub_X hR₀_sub_X hX₁_sub hY₁_sub hL₀_disj_R₀
        hX₁_disj_R₀ hY₁_disj_Z hZ_sub hL₀_sub hX_clique hY_clique hXu_comp_Yu hXv_comp_Yv
        eL₀ eL₁ eR₀ eR₁ eZ hk1_lt_q hk2_lt_q a b).edges →
      (∃ i j, a = .inl i ∧ b = .inl j ∧ e' = s((eL₀ i).1, (eR₀ j).1) ∧
        Sym2.map pairTag e' = s(0, 2)) ∨
      (∃ i j, a = .inr i ∧ b = .inl j ∧ e' = s((eL₁ i).1, (eR₀ j).1) ∧
        Sym2.map pairTag e' = s(1, 2)) ∨
      (∃ i j, a = .inl i ∧ b = .inr j ∧ e' = s((eL₀ i).1, (eR₁ j).1) ∧
        Sym2.map pairTag e' = s(0, 3)) ∨
      (∃ i j, a = .inr i ∧ b = .inr j ∧ e' = s((eL₁ i).1, zMid i j) ∧
        Sym2.map pairTag e' = s(1, 4)) ∨
      (∃ i j, a = .inr i ∧ b = .inr j ∧ e' = s(zMid i j, (eR₁ j).1) ∧
        Sym2.map pairTag e' = s(4, 3)) := by
    rintro (i | i) (j | j) e' he'
    · dsimp only [smallCaseWalkLR, Sum.elim] at he'
      simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he'
      subst he'
      refine Or.inl ⟨i, j, rfl, rfl, rfl, ?_⟩
      change s(pairTag (eL₀ i).1, pairTag (eR₀ j).1) = s(0, 2)
      rw [htag_L0 (eL₀ i).2, htag_R0 (eR₀ j).2]
    · dsimp only [smallCaseWalkLR, Sum.elim] at he'
      simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he'
      subst he'
      refine Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl, ?_⟩))
      change s(pairTag (eL₀ i).1, pairTag (eR₁ j).1) = s(0, 3)
      rw [htag_L0 (eL₀ i).2, htag_R1 (eR₁ j).2]
    · dsimp only [smallCaseWalkLR, Sum.elim] at he'
      simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he'
      subst he'
      refine Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl, ?_⟩)
      change s(pairTag (eL₁ i).1, pairTag (eR₀ j).1) = s(1, 2)
      rw [htag_L1 (eL₁ i).2, htag_R0 (eR₀ j).2]
    · dsimp only [smallCaseWalkLR, Sum.elim] at he'
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl, ?_⟩)))
        change s(pairTag (eL₁ i).1, pairTag (eZ _).1) = s(1, 4)
        rw [htag_L1 (eL₁ i).2, htag_Z (eZ _).2]
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl, rfl, ?_⟩)))
        change s(pairTag (eZ _).1, pairTag (eR₁ j).1) = s(4, 3)
        rw [htag_Z (eZ _).2, htag_R1 (eR₁ j).2]
  have hL₀_disj_Y₁ : Disjoint (L₀ : Set V) (Y₁ : Set V) := by
    rw [Set.disjoint_left]; intro w h0 h1
    exact Set.disjoint_left.mp hX_disj_Y₁ (hL₀_sub_X _ h0) h1
  have hL₁_disj_Z : Disjoint (X₁ : Set V) (Z : Set V) := by
    rw [Set.disjoint_left]; intro w h1 hZ
    exact Set.disjoint_left.mp hX_disj_Z (hX₁_sub_X _ h1) hZ
  have hZ_disj_Y₁ : Disjoint (Z : Set V) (Y₁ : Set V) :=
    Finset.disjoint_coe.mpr hY₁_disj_Z.symm
  rcases hwalkLR_edge he₁ with ⟨i₁, j₁, rfl, rfl, rfl, ht₁⟩ | ⟨i₁, j₁, rfl, rfl, rfl, ht₁⟩ |
    ⟨i₁, j₁, rfl, rfl, rfl, ht₁⟩ | ⟨i₁, j₁, rfl, rfl, rfl, ht₁⟩ | ⟨i₁, j₁, rfl, rfl, rfl, ht₁⟩ <;>
    rcases hwalkLR_edge he₂ with ⟨i₂, j₂, ha₂, hb₂, heq, ht₂⟩ |
    ⟨i₂, j₂, ha₂, hb₂, heq, ht₂⟩ | ⟨i₂, j₂, ha₂, hb₂, heq, ht₂⟩ |
    ⟨i₂, j₂, ha₂, hb₂, heq, ht₂⟩ | ⟨i₂, j₂, ha₂, hb₂, heq, ht₂⟩ <;>
    try exact sym2_fin5_neq (ht₁.symm.trans ht₂) rfl rfl
  · obtain ⟨hi, hj⟩ := same_pair_sym2_eq (Finset.disjoint_coe.mpr hL₀_disj_R₀)
      (eL₀ i₁).2 (eR₀ j₂).2 heq
    have hi' : i₁ = i₂ := eL₀.injective (Subtype.ext hi)
    have hj' : j₁ = j₂ := eR₀.injective (Subtype.ext hj)
    rcases hne with h | h <;> exact h (by simp [ha₂, hb₂, hi', hj'])
  · obtain ⟨hi, hj⟩ := same_pair_sym2_eq (Finset.disjoint_coe.mpr hX₁_disj_R₀)
      (eL₁ i₁).2 (eR₀ j₂).2 heq
    have hi' : i₁ = i₂ := eL₁.injective (Subtype.ext hi)
    have hj' : j₁ = j₂ := eR₀.injective (Subtype.ext hj)
    rcases hne with h | h <;> exact h (by simp [ha₂, hb₂, hi', hj'])
  · obtain ⟨hi, hj⟩ := same_pair_sym2_eq hL₀_disj_Y₁ (eL₀ i₁).2 (eR₁ j₂).2 heq
    have hi' : i₁ = i₂ := eL₀.injective (Subtype.ext hi)
    have hj' : j₁ = j₂ := eR₁.injective (Subtype.ext hj)
    rcases hne with h | h <;> exact h (by simp [ha₂, hb₂, hi', hj'])
  · obtain ⟨hi, hz⟩ := same_pair_sym2_eq hL₁_disj_Z (eL₁ i₁).2 (eZ _).2 heq
    have hi' : i₁ = i₂ := eL₁.injective (Subtype.ext hi)
    subst hi'
    have hj' : j₁ = j₂ := hzMid_inj_right i₁ j₁ j₂ hz
    rcases hne with h | h <;> exact h (by simp [ha₂, hb₂, hj'])
  · obtain ⟨hz, hj⟩ := same_pair_sym2_eq hZ_disj_Y₁ (eZ _).2 (eR₁ j₂).2 heq
    have hj' : j₁ = j₂ := eR₁.injective (Subtype.ext hj)
    subst hj'
    have hi' : i₁ = i₂ := hzMid_inj_left i₁ i₂ j₁ hz
    rcases hne with h | h <;> exact h (by simp [ha₂, hb₂, hi'])

private lemma smallCase_hasImmersion_finish {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Set V}
    {u v : V} {ℓ : ℕ} (hmin : IsMinBicliqueCounterexample G ℓ)
    {L₀ X₁ R₀ Y₁ Z : Finset V} {n₀ k₁ r₀ k₂ q : ℕ}
    (hn0 : n₀ + k₁ = ℓ) (hr0 : r₀ + k₂ = (Fintype.card V + 1) / 2 - ℓ)
    (hL₀_sub_X : ∀ w ∈ L₀, w ∈ X) (hX₁_sub_X : ∀ w ∈ X₁, w ∈ X)
    (hR₀_sub_X : ∀ w ∈ R₀, w ∈ X)
    (hX₁_sub : ∀ w ∈ X₁, w ∈ nonCompleteSubset G X {v})
    (hY₁_sub : ∀ w ∈ Y₁, w ∈ nonCompleteSubset G Y {u})
    (hL₀_disj_X₁ : Disjoint L₀ X₁) (hL₀_disj_R₀ : Disjoint L₀ R₀)
    (hX₁_disj_R₀ : Disjoint X₁ R₀) (hY₁_disj_Z : Disjoint Y₁ Z)
    (hX_disj_Y₁ : Disjoint X (Y₁ : Set V)) (hX_disj_Z : Disjoint X (Z : Set V))
    (hZ_sub : ∀ w ∈ Z, w ∈ nonCompleteSubset G Y {v})
    (hL₀_sub : ∀ w ∈ L₀, w ∈ nonCompleteSubset G X {u})
    (hX_clique : G.IsClique X) (hY_clique : G.IsClique Y)
    (hXu_comp_Yu : G.IsCompleteBetween (nonCompleteSubset G X {u}) (nonCompleteSubset G Y {u}))
    (hXv_comp_Yv : G.IsCompleteBetween (nonCompleteSubset G X {v}) (nonCompleteSubset G Y {v}))
    (eL₀ : Fin n₀ ≃ L₀) (eL₁ : Fin k₁ ≃ X₁)
    (eR₀ : Fin r₀ ≃ R₀) (eR₁ : Fin k₂ ≃ Y₁) (eZ : Fin q ≃ Z)
    (hk1_lt_q : k₁ < q) (hk2_lt_q : k₂ < q) : False := by
  let fL : Fin n₀ ⊕ Fin k₁ → V := Sum.elim (fun i ↦ (eL₀ i).1) (fun i ↦ (eL₁ i).1)
  let fR : Fin r₀ ⊕ Fin k₂ → V := Sum.elim (fun j ↦ (eR₀ j).1) (fun j ↦ (eR₁ j).1)
  let f : (Fin n₀ ⊕ Fin k₁) ⊕ (Fin r₀ ⊕ Fin k₂) → V := Sum.elim fL fR
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    rcases u₁ with (i₁ | i₁) | (j₁ | j₁) <;> rcases u₂ with (i₂ | i₂) | (j₂ | j₂) <;>
      dsimp only [f, fL, fR, Sum.elim] at heq
    · exact congrArg (Sum.inl ∘ Sum.inl) (eL₀.injective (Subtype.ext heq))
    · exact False.elim (Finset.disjoint_left.mp hL₀_disj_X₁ (eL₀ i₁).2 (heq ▸ (eL₁ i₂).2))
    · exact False.elim (Finset.disjoint_left.mp hL₀_disj_R₀ (eL₀ i₁).2 (heq ▸ (eR₀ j₂).2))
    · exact False.elim (Set.disjoint_left.mp hX_disj_Y₁ (hL₀_sub_X _ (eL₀ i₁).2)
        (heq ▸ (eR₁ j₂).2))
    · exact False.elim (Finset.disjoint_left.mp hL₀_disj_X₁ (heq ▸ (eL₀ i₂).2) (eL₁ i₁).2)
    · exact congrArg (Sum.inl ∘ Sum.inr) (eL₁.injective (Subtype.ext heq))
    · exact False.elim (Finset.disjoint_left.mp hX₁_disj_R₀ (eL₁ i₁).2 (heq ▸ (eR₀ j₂).2))
    · exact False.elim (Set.disjoint_left.mp hX_disj_Y₁ (hX₁_sub_X _ (eL₁ i₁).2)
        (heq ▸ (eR₁ j₂).2))
    · exact False.elim (Finset.disjoint_left.mp hL₀_disj_R₀ (heq.symm ▸ (eL₀ i₂).2) (eR₀ j₁).2)
    · exact False.elim (Finset.disjoint_left.mp hX₁_disj_R₀ (heq.symm ▸ (eL₁ i₂).2) (eR₀ j₁).2)
    · exact congrArg (Sum.inr ∘ Sum.inl) (eR₀.injective (Subtype.ext heq))
    · exact False.elim (Set.disjoint_left.mp hX_disj_Y₁ (hR₀_sub_X _ (eR₀ j₁).2)
        (heq ▸ (eR₁ j₂).2))
    · exact False.elim (Set.disjoint_left.mp hX_disj_Y₁ (hL₀_sub_X _ (eL₀ i₂).2)
        (heq.symm ▸ (eR₁ j₁).2))
    · exact False.elim (Set.disjoint_left.mp hX_disj_Y₁ (hX₁_sub_X _ (eL₁ i₂).2)
        (heq.symm ▸ (eR₁ j₁).2))
    · exact False.elim (Set.disjoint_left.mp hX_disj_Y₁ (hR₀_sub_X _ (eR₀ j₂).2)
        (heq.symm ▸ (eR₁ j₁).2))
    · exact congrArg (Sum.inr ∘ Sum.inr) (eR₁.injective (Subtype.ext heq))
  let walkLR := smallCaseWalkLR hL₀_sub_X hX₁_sub_X hR₀_sub_X hX₁_sub hY₁_sub hL₀_disj_R₀
    hX₁_disj_R₀ hY₁_disj_Z hZ_sub hL₀_sub hX_clique hY_clique hXu_comp_Yu hXv_comp_Yv
    eL₀ eL₁ eR₀ eR₁ eZ hk1_lt_q hk2_lt_q
  let K := completeBipartiteGraph (Fin n₀ ⊕ Fin k₁) (Fin r₀ ⊕ Fin k₂)
  let P : ∀ ⦃a b : (Fin n₀ ⊕ Fin k₁) ⊕ (Fin r₀ ⊕ Fin k₂)⦄,
      K.Adj a b → G.Walk (f a) (f b)
    | .inl a, .inr b, _ => walkLR a b
    | .inr b, .inl a, _ => (walkLR a b).reverse
    | .inl _, .inl _, h => False.elim (by simp [K] at h)
    | .inr _, .inr _, h => False.elim (by simp [K] at h)
  have hP_path : ∀ ⦃a b⦄ (h : K.Adj a b), (P h).IsPath := by
    intro a b h
    rcases a with a' | b' <;> rcases b with a'' | b''
    · exact False.elim (by simp [K] at h)
    · exact smallCaseWalkLR_isPath hL₀_sub_X hX₁_sub_X hR₀_sub_X hX₁_sub hY₁_sub hL₀_disj_R₀
        hX₁_disj_R₀ hY₁_disj_Z hX_disj_Y₁ hX_disj_Z hZ_sub hL₀_sub hX_clique hY_clique
        hXu_comp_Yu hXv_comp_Yv eL₀ eL₁ eR₀ eR₁ eZ hk1_lt_q hk2_lt_q a' b''
    · exact (smallCaseWalkLR_isPath hL₀_sub_X hX₁_sub_X hR₀_sub_X hX₁_sub hY₁_sub hL₀_disj_R₀
        hX₁_disj_R₀ hY₁_disj_Z hX_disj_Y₁ hX_disj_Z hZ_sub hL₀_sub hX_clique hY_clique
        hXu_comp_Yu hXv_comp_Yv eL₀ eL₁ eR₀ eR₁ eZ hk1_lt_q hk2_lt_q a'' b').reverse
    · exact False.elim (by simp [K] at h)
  have hP_edge : ∀ {a b} (h : K.Adj a b) {e : Sym2 V}, e ∈ (P h).edges →
      ∃ a' b', s(a, b) = s(.inl a', .inr b') ∧ e ∈ (walkLR a' b').edges := by
    intro a b h e he
    rcases a with a' | b' <;> rcases b with a'' | b''
    · exact False.elim (by simp [K] at h)
    · exact ⟨a', b'', rfl, he⟩
    · change e ∈ (walkLR a'' b').reverse.edges at he
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact ⟨a'', b', Sym2.eq_swap, he⟩
    · exact False.elim (by simp [K] at h)
  have hP_disj : ∀ ⦃u₁ v₁ u₂ v₂⦄ (h₁ : K.Adj u₁ v₁) (h₂ : K.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne e he₁ he₂
    obtain ⟨a₁, b₁, hs₁, he₁'⟩ := hP_edge h₁ he₁
    obtain ⟨a₂, b₂, hs₂, he₂'⟩ := hP_edge h₂ he₂
    have hne_ab : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
      by_contra hboth
      push Not at hboth
      exact hne (hs₁.trans (hs₂ ▸ hboth.1 ▸ hboth.2 ▸ rfl))
    exact smallCaseWalkLR_disj hL₀_sub_X hX₁_sub_X hR₀_sub_X hX₁_sub hY₁_sub hL₀_disj_X₁
      hL₀_disj_R₀ hX₁_disj_R₀ hY₁_disj_Z hX_disj_Y₁ hX_disj_Z hZ_sub hL₀_sub hX_clique hY_clique
      hXu_comp_Yu hXv_comp_Yv eL₀ eL₁ eR₀ eR₁ eZ hk1_lt_q hk2_lt_q hne_ab he₁' he₂'
  have hsum_imm : G.HasImmersion K :=
    ⟨f, IsImmersion.of_unsymmetrized hf_inj P hP_path hP_disj⟩
  let eLeft : Fin n₀ ⊕ Fin k₁ ≃ Fin ℓ := finSumFinEquiv.trans (finCongr hn0)
  let eRight : Fin r₀ ⊕ Fin k₂ ≃ Fin ((Fintype.card V + 1) / 2 - ℓ) :=
    finSumFinEquiv.trans (finCongr hr0)
  exact hmin.1.2.2.2
    ((Iso.hasImmersion_iff_right (G := G) (completeBipartiteGraphCongr eLeft eRight)).mp hsum_imm)

private lemma commonNeighbors_not_adj_case_small {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ : ℕ} (hmin : IsMinBicliqueCounterexample G ℓ)
    (hcrit : IsAlphaCritical G) {x y u v : V}
    (hxy : x ≠ y) (hna : ¬ G.Adj x y)
    (hu : u ∈ pairCommonNeighbors G x y) (hv : v ∈ pairCommonNeighbors G x y)
    (huv : u ≠ v) (hna_uv : ¬ G.Adj u v)
    (hX_le : (pairLeftPart G y).ncard ≤ (Fintype.card V - 1) / 2)
    (hXu_lt : (nonCompleteSubset G (pairLeftPart G y) {u}).ncard < ℓ)
    (hXY : (nonCompleteSubset G (pairRightPart G x) {v}).ncard ≤
      (nonCompleteSubset G (pairLeftPart G y) {v}).ncard) : False := by
  classical
  let m := (Fintype.card V - 1) / 2
  let C := pairCommonNeighbors G x y
  let X := pairLeftPart G y
  let Y := pairRightPart G x
  let Xu := nonCompleteSubset G X {u}
  let Xv := nonCompleteSubset G X {v}
  let Yu := nonCompleteSubset G Y {u}
  let Yv := nonCompleteSubset G Y {v}
  have hα : G.indepNum = 2 := hmin.1.1
  obtain ⟨hodd, h4l⟩ := odd_order_of_isMinBicliqueCounterexample hmin
  have hn : Fintype.card V = 2 * m + 1 := by rcases hodd with ⟨k, hk⟩; omega
  have hhalf : (Fintype.card V + 1) / 2 = m + 1 := by omega
  have hC_le : C.ncard ≤ ℓ - 2 := (ncard_commonNeighbor_le_of_not_adj hmin hxy hna).2
  have h2l : 2 ≤ ℓ := (ncard_commonNeighbor_le_of_not_adj hmin hxy hna).1
  have hb_u := ncard_neighborPartition_bounds hmin hcrit hxy hna hu
  have hb_v := ncard_neighborPartition_bounds hmin hcrit hxy hna hv
  have hsum := ncard_pairCommonNeighbors_add_left_add_right hα.le hxy hna
  have hpartXu := ncard_completeSubset_add_nonCompleteSubset G X {u}
  have hpartYv := ncard_completeSubset_add_nonCompleteSubset G Y {v}
  dsimp only [C, X, Y, Xu, Xv, Yu, Yv, m] at *
  have hXu_Yv_ge : ℓ + 5 ≤ Xu.ncard + Yv.ncard := by
    dsimp only [Xu, Yv, X, Y]; omega
  let k₁ := ℓ - Xu.ncard
  let k₂ := m + 1 - X.ncard
  let q := Yv.ncard
  have hk1_lt_q : k₁ < q := by dsimp only [k₁, q, Xu, Yv, X, Y]; omega
  have hk2_lt_q : k₂ < q := by dsimp only [k₂, q, Yv, X, Y, m]; omega
  have hk1_le_Xv : k₁ ≤ Xv.ncard := by dsimp only [k₁, Xu, Xv, X]; omega
  have hk2_le_Yu : k₂ ≤ Yu.ncard := by dsimp only [k₂, Yu, X, Y, m]; omega
  obtain ⟨X₁, hX₁_sub, hX₁_card⟩ :=
    Finset.exists_subset_card_eq (finset_card_toFinset_eq_ncard Xv ▸ hk1_le_Xv)
  obtain ⟨Y₁, hY₁_sub, hY₁_card⟩ :=
    Finset.exists_subset_card_eq (finset_card_toFinset_eq_ncard Yu ▸ hk2_le_Yu)
  let L₀ : Finset V := Xu.toFinset
  let Z : Finset V := Yv.toFinset
  have hL₀_card : L₀.card = Xu.ncard := finset_card_toFinset_eq_ncard Xu
  have hZ_card : Z.card = q := finset_card_toFinset_eq_ncard Yv
  have hX_clique : G.IsClique X := isClique_pairLeftPart hα.le y
  have hY_clique : G.IsClique Y := isClique_pairRightPart hα.le x
  have hXY_disj : Disjoint X Y := disjoint_pairLeftPart_pairRightPart hα.le hxy hna
  have hXu_disj_Xv : Disjoint Xu Xv :=
    disjoint_nonCompleteSubset_left_of_not_adj hα.le hu hv huv hna_uv
  have hYu_disj_Yv : Disjoint Yu Yv :=
    disjoint_nonCompleteSubset_right_of_not_adj hα.le hu hv huv hna_uv
  have hXu_comp_Yu : G.IsCompleteBetween Xu Yu :=
    isCompleteBetween_nonCompleteSubset_singleton hα.le hxy hna hu
  have hXv_comp_Yv : G.IsCompleteBetween Xv Yv :=
    isCompleteBetween_nonCompleteSubset_singleton hα.le hxy hna hv
  have hL₀_sub_X : ∀ w ∈ L₀, w ∈ X := fun z hz ↦ (Set.mem_toFinset.mp hz).1
  have hX₁_sub_X : ∀ w ∈ X₁, w ∈ X := fun z hz ↦ (Set.mem_toFinset.mp (hX₁_sub hz)).1
  have hL₀_disj_X₁ : Disjoint L₀ X₁ := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    have h1 := hX₁_sub hz1
    rw [Set.mem_toFinset] at hz0 h1
    exact Set.disjoint_left.mp hXu_disj_Xv hz0 h1
  have hL_card : (L₀ ∪ X₁).card = ℓ := by
    rw [Finset.card_union_of_disjoint hL₀_disj_X₁, hL₀_card, hX₁_card]
    dsimp only [k₁]
    exact Nat.add_sub_of_le hXu_lt.le
  have hL_sub_X : L₀ ∪ X₁ ⊆ X.toFinset :=
    Finset.union_subset (fun z hz ↦ Set.mem_toFinset.mpr (hL₀_sub_X z hz))
      (fun z hz ↦ Set.mem_toFinset.mpr (hX₁_sub_X z hz))
  have hl_le_X : ℓ ≤ X.ncard := by
    simpa [hL_card, finset_card_toFinset_eq_ncard X] using Finset.card_le_card hL_sub_X
  let R₀ := X.toFinset \ (L₀ ∪ X₁)
  have hR₀_sub_X : ∀ w ∈ R₀, w ∈ X := fun w hw ↦
    Set.mem_toFinset.mp (Finset.sdiff_subset hw)
  have hL₀_disj_R₀ : Disjoint L₀ R₀ := by
    rw [Finset.disjoint_left]; intro w h0 hR
    exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left _ h0)
  have hX₁_disj_R₀ : Disjoint X₁ R₀ := by
    rw [Finset.disjoint_left]; intro w h1 hR
    exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _ h1)
  have hR₀_card : R₀.card = X.ncard - ℓ := by
    rw [Finset.card_sdiff_of_subset hL_sub_X, hL_card, finset_card_toFinset_eq_ncard X]
  have hY₁_disj_Z : Disjoint Y₁ Z := by
    rw [Finset.disjoint_left]
    intro z hz1 hzZ
    have h1 := hY₁_sub hz1
    rw [Set.mem_toFinset] at h1 hzZ
    exact Set.disjoint_left.mp hYu_disj_Yv h1 hzZ
  have hX_disj_Y₁ : Disjoint X (Y₁ : Set V) := by
    rw [Set.disjoint_left]
    intro z hzX hz1
    have h1 := hY₁_sub hz1
    rw [Set.mem_toFinset] at h1
    exact Set.disjoint_left.mp hXY_disj hzX h1.1
  have hX_disj_Z : Disjoint X (Z : Set V) := by
    rw [Set.disjoint_left]
    intro z hzX hzZ
    rw [Finset.mem_coe, Set.mem_toFinset] at hzZ
    exact Set.disjoint_left.mp hXY_disj hzX hzZ.1
  let eL₀ : Fin Xu.ncard ≃ L₀ := (Fintype.equivFinOfCardEq (by simp [hL₀_card])).symm
  let eL₁ : Fin k₁ ≃ X₁ := (Fintype.equivFinOfCardEq (by simp [hX₁_card])).symm
  let eR₀ : Fin (X.ncard - ℓ) ≃ R₀ := (Fintype.equivFinOfCardEq (by simp [hR₀_card])).symm
  let eR₁ : Fin k₂ ≃ Y₁ := (Fintype.equivFinOfCardEq (by simp [hY₁_card])).symm
  let eZ : Fin q ≃ Z := (Fintype.equivFinOfCardEq (by simp [hZ_card])).symm
  have hn0_eq : Xu.ncard + k₁ = ℓ := by
    dsimp only [k₁]; exact Nat.add_sub_of_le hXu_lt.le
  have hr0_eq : (X.ncard - ℓ) + k₂ = (Fintype.card V + 1) / 2 - ℓ := by
    have hX_le' : X.ncard ≤ (Fintype.card V - 1) / 2 := hX_le
    dsimp only [k₂, m]
    rw [hhalf]
    omega
  exact smallCase_hasImmersion_finish hmin (u := u) (v := v)
    hn0_eq hr0_eq hL₀_sub_X hX₁_sub_X hR₀_sub_X
    (fun w hw ↦ Set.mem_toFinset.mp (hX₁_sub hw))
    (fun w hw ↦ Set.mem_toFinset.mp (hY₁_sub hw))
    hL₀_disj_X₁ hL₀_disj_R₀ hX₁_disj_R₀ hY₁_disj_Z hX_disj_Y₁ hX_disj_Z
    (fun w hw ↦ Set.mem_toFinset.mp hw) (fun w hw ↦ Set.mem_toFinset.mp hw)
    hX_clique hY_clique hXu_comp_Yu hXv_comp_Yv eL₀ eL₁ eR₀ eR₁ eZ hk1_lt_q hk2_lt_q

private lemma commonNeighbors_not_adj_contradiction {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ : ℕ} (hmin : IsMinBicliqueCounterexample G ℓ)
    (hcrit : IsAlphaCritical G) {x y u v : V}
    (hxy : x ≠ y) (hna : ¬ G.Adj x y)
    (hu : u ∈ pairCommonNeighbors G x y) (hv : v ∈ pairCommonNeighbors G x y)
    (huv : u ≠ v) (hna_uv : ¬ G.Adj u v)
    (hXY : (nonCompleteSubset G (pairRightPart G x) {v}).ncard ≤
      (nonCompleteSubset G (pairLeftPart G y) {v}).ncard) : False := by
  classical
  let m := (Fintype.card V - 1) / 2
  let X := pairLeftPart G y
  let Y := pairRightPart G x
  let Xu := nonCompleteSubset G X {u}
  let Yu := nonCompleteSubset G Y {u}
  have hα : G.indepNum = 2 := hmin.1.1
  obtain ⟨hodd, h4l⟩ := odd_order_of_isMinBicliqueCounterexample hmin
  have hn : Fintype.card V = 2 * m + 1 := by rcases hodd with ⟨k, hk⟩; omega
  have hhalf : (Fintype.card V + 1) / 2 = m + 1 := by omega
  have h2l : 2 * ℓ ≤ m + 1 := by have := hmin.1.2.2.1; omega
  have hX_clique : G.IsClique X := isClique_pairLeftPart hα.le y
  by_cases hX_big : m + 1 ≤ X.ncard
  · obtain ⟨s, hs_sub, hs_card⟩ :=
      Finset.exists_subset_card_eq (finset_card_toFinset_eq_ncard X ▸ hX_big)
    have hs_clique : G.IsNClique (m + 1) s :=
      ⟨fun a ha b hb hab ↦ hX_clique (Set.mem_toFinset.mp (hs_sub ha))
        (Set.mem_toFinset.mp (hs_sub hb)) hab, hs_card⟩
    have hK := (HasCliqueImmersion.of_isNClique hs_clique).hasImmersion_completeBipartiteGraph
      (by omega : ℓ + ((Fintype.card V + 1) / 2 - ℓ) ≤ m + 1)
    exact hmin.1.2.2.2 hK
  · have hX_le : X.ncard ≤ m := by omega
    by_cases hXu_big : ℓ ≤ Xu.ncard
    · obtain ⟨L', hL'_sub, hL'_card⟩ :=
        Finset.exists_subset_card_eq (finset_card_toFinset_eq_ncard Xu ▸ hXu_big)
      have hL'_sub_X : L' ⊆ X.toFinset := fun z hz ↦ by
        have h1 := hL'_sub hz; rw [Set.mem_toFinset] at h1 ⊢; exact h1.1
      have hℓ_le_X : ℓ ≤ X.ncard := by
        simpa [hL'_card, finset_card_toFinset_eq_ncard X] using Finset.card_le_card hL'_sub_X
      have hb_u := ncard_neighborPartition_bounds hmin hcrit hxy hna hu
      have hk2_le_Yu : m + 1 - X.ncard ≤ Yu.ncard := by
        dsimp only [Yu, X, Y, m] at hb_u ⊢
        omega
      obtain ⟨Y₁, hY₁_sub, hY₁_card⟩ :=
        Finset.exists_subset_card_eq (finset_card_toFinset_eq_ncard Yu ▸ hk2_le_Yu)
      let R₀ := X.toFinset \ L'
      have hR₀_card : R₀.card = X.ncard - ℓ := by
        rw [Finset.card_sdiff_of_subset hL'_sub_X, hL'_card, finset_card_toFinset_eq_ncard X]
      have hXY_disj : Disjoint X Y := disjoint_pairLeftPart_pairRightPart hα.le hxy hna
      have hXu_comp_Yu : G.IsCompleteBetween Xu Yu :=
        isCompleteBetween_nonCompleteSubset_singleton hα.le hxy hna hu
      have hX_disj_Y₁ : Disjoint X.toFinset Y₁ := by
        rw [Finset.disjoint_left]
        intro z hzX hz1
        have h1 := hY₁_sub hz1; rw [Set.mem_toFinset] at hzX h1
        exact Set.disjoint_left.mp hXY_disj hzX h1.1
      let eL : Fin ℓ ≃ L' := (Fintype.equivFinOfCardEq (by simp [hL'_card])).symm
      let eR₀ : Fin (X.ncard - ℓ) ≃ R₀ := (Fintype.equivFinOfCardEq (by simp [hR₀_card])).symm
      let eR₁ : Fin (m + 1 - X.ncard) ≃ Y₁ :=
        (Fintype.equivFinOfCardEq (by simp [hY₁_card])).symm
      let f : Fin ℓ ⊕ (Fin (X.ncard - ℓ) ⊕ Fin (m + 1 - X.ncard)) → V
        | .inl i => (eL i).1
        | .inr (.inl j) => (eR₀ j).1
        | .inr (.inr j) => (eR₁ j).1
      have hf_inj : Function.Injective f := by
        intro u₁ u₂ heq
        rcases u₁ with i₁ | (j₁ | j₁) <;> rcases u₂ with i₂ | (j₂ | j₂) <;>
          dsimp only [f] at heq
        · exact congrArg Sum.inl (eL.injective (Subtype.ext heq))
        · exact False.elim ((Finset.mem_sdiff.mp (heq ▸ (eR₀ j₂).2)).2 (eL i₁).2)
        · exact False.elim (Finset.disjoint_left.mp hX_disj_Y₁ (hL'_sub_X (eL i₁).2)
            (heq ▸ (eR₁ j₂).2))
        · exact False.elim ((Finset.mem_sdiff.mp (eR₀ j₁).2).2 (heq.symm ▸ (eL i₂).2))
        · exact congrArg (Sum.inr ∘ Sum.inl) (eR₀.injective (Subtype.ext heq))
        · exact False.elim (Finset.disjoint_left.mp hX_disj_Y₁
            (Finset.sdiff_subset (eR₀ j₁).2) (heq ▸ (eR₁ j₂).2))
        · exact False.elim (Finset.disjoint_left.mp hX_disj_Y₁ (hL'_sub_X (eL i₂).2)
            (heq.symm ▸ (eR₁ j₁).2))
        · exact False.elim (Finset.disjoint_left.mp hX_disj_Y₁
            (Finset.sdiff_subset (eR₀ j₂).2) (heq.symm ▸ (eR₁ j₁).2))
        · exact congrArg (Sum.inr ∘ Sum.inr) (eR₁.injective (Subtype.ext heq))
      have hadj_lr : ∀ i j, G.Adj (f (.inl i)) (f (.inr j)) := by
        intro i j
        rcases j with j | j
        · exact hX_clique (Set.mem_toFinset.mp (hL'_sub_X (eL i).2))
            (Set.mem_toFinset.mp (Finset.sdiff_subset (eR₀ j).2))
            (fun h ↦ (Finset.mem_sdiff.mp (eR₀ j).2).2
              ((show (eL i).1 = (eR₀ j).1 from h) ▸ (eL i).2))
        · exact hXu_comp_Yu (Set.mem_toFinset.mp (hL'_sub (eL i).2))
            (Set.mem_toFinset.mp (hY₁_sub (eR₁ j).2))
      let φ : completeBipartiteGraph (Fin ℓ) (Fin (X.ncard - ℓ) ⊕ Fin (m + 1 - X.ncard)) →g G :=
        ⟨f, fun {u₁ u₂} h ↦ by
          cases u₁ with
          | inl i => cases u₂ with
            | inl _ => exact False.elim (by simp at h)
            | inr j => exact hadj_lr i j
          | inr j => cases u₂ with
            | inl i => exact (hadj_lr i j).symm
            | inr _ => exact False.elim (by simp at h)⟩
      have hsum_imm : G.HasImmersion
          (completeBipartiteGraph (Fin ℓ) (Fin (X.ncard - ℓ) ⊕ Fin (m + 1 - X.ncard))) :=
        (Copy.hasStrongTotallyOddImmersion ⟨φ, hf_inj⟩).hasImmersion
      have heR_card : (X.ncard - ℓ) + (m + 1 - X.ncard) = (Fintype.card V + 1) / 2 - ℓ := by omega
      let eR : Fin (X.ncard - ℓ) ⊕ Fin (m + 1 - X.ncard) ≃ Fin ((Fintype.card V + 1) / 2 - ℓ) :=
        finSumFinEquiv.trans (finCongr heR_card)
      exact hmin.1.2.2.2 ((Iso.hasImmersion_iff_right (G := G)
        (completeBipartiteGraphCongr (Equiv.refl (Fin ℓ)) eR)).mp hsum_imm)
    · dsimp only [X, Xu] at hXu_big
      exact commonNeighbors_not_adj_case_small hmin hcrit hxy hna hu hv huv hna_uv hX_le
        (by omega) hXY

/-- In an $\alpha$-critical vertex-minimal counterexample `(G, ℓ)`, for every pair of distinct
non-adjacent vertices `x ≠ y`, the common neighborhood `N(x) ∩ N(y)` induces a clique in `G`. -/
theorem isClique_commonNeighbors_of_isMinBicliqueCounterexample
    {V : Type*} [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hmin : IsMinBicliqueCounterexample G ℓ) (hcrit : IsAlphaCritical G)
    {x y : V} (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    G.IsClique (pairCommonNeighbors G x y) := by
  intro u hu v hv huv
  by_contra hna_uv
  rcases le_total
      (nonCompleteSubset G (pairRightPart G x) {v}).ncard
      (nonCompleteSubset G (pairLeftPart G y) {v}).ncard with hle | hle
  · exact commonNeighbors_not_adj_contradiction hmin hcrit hxy hna hu hv huv hna_uv hle
  · have hu' : u ∈ pairCommonNeighbors G y x := ⟨hu.2, hu.1⟩
    have hv' : v ∈ pairCommonNeighbors G y x := ⟨hv.2, hv.1⟩
    exact commonNeighbors_not_adj_contradiction hmin hcrit hxy.symm (fun h ↦ hna h.symm)
      hu' hv' huv hna_uv hle

/-- Every $\alpha$-critical vertex-minimal counterexample `(G, ℓ)` contains no induced `4`-cycle.
-/
theorem not_hasInducedCycle_four_of_isMinBicliqueCounterexample
    {V : Type*} [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hmin : IsMinBicliqueCounterexample G ℓ) (hcrit : IsAlphaCritical G) :
    ¬ G.HasInducedCycle 4 := by
  rintro ⟨f⟩
  have h02_ne : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13_ne : f 1 ≠ f 3 := f.injective.ne (by decide)
  have h02_na : ¬ G.Adj (f 0) (f 2) := mt f.map_adj_iff.mp (by decide)
  have h13_na : ¬ G.Adj (f 1) (f 3) := mt f.map_adj_iff.mp (by decide)
  have h1_mem : f 1 ∈ pairCommonNeighbors G (f 0) (f 2) :=
    ⟨f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide)⟩
  have h3_mem : f 3 ∈ pairCommonNeighbors G (f 0) (f 2) :=
    ⟨f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide)⟩
  exact h13_na
    (isClique_commonNeighbors_of_isMinBicliqueCounterexample hmin hcrit h02_ne h02_na
      h1_mem h3_mem h13_ne)

end CommonNeighborClique

/-! ### 2. Main Complete Bipartite Graph Immersion Theorem and Chromatic Corollary -/

section MainTheorems

private lemma hasImmersion_completeBipartiteGraph_zero_left' {V : Type*} [Fintype V]
    (G : SimpleGraph V) {b : ℕ} (hb : b ≤ Fintype.card V) :
    G.HasImmersion (completeBipartiteGraph (Fin 0) (Fin b)) := by
  have hle : Fintype.card (Fin 0 ⊕ Fin b) ≤ Fintype.card V := by
    simpa [Fintype.card_sum, Fintype.card_fin] using hb
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨f, IsImmersion.of_unsymmetrized f.injective
    (fun u v hadj ↦ ?_) (fun u v hadj ↦ ?_) (fun u₁ v₁ _ _ hadj₁ _ _ _ _ ↦ ?_)⟩
  · cases u with
    | inl i => exact Fin.elim0 i
    | inr _ => cases v with
      | inl j => exact Fin.elim0 j
      | inr _ => exact False.elim (by simp at hadj)
  · cases u with
    | inl i => exact Fin.elim0 i
    | inr _ => cases v with
      | inl j => exact Fin.elim0 j
      | inr _ => exact False.elim (by simp at hadj)
  · cases u₁ with
    | inl i => exact Fin.elim0 i
    | inr _ => cases v₁ with
      | inl j => exact Fin.elim0 j
      | inr _ => exact False.elim (by simp at hadj₁)

private lemma hasImmersion_completeBipartiteGraph_zero_right' {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a : ℕ} (ha : a ≤ Fintype.card V) :
    G.HasImmersion (completeBipartiteGraph (Fin a) (Fin 0)) :=
  (hasImmersion_completeBipartiteGraph_zero_left' G ha).completeBipartiteGraph_symm

private lemma eq_top_of_indepNum_le_one_bi {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 1) : G = ⊤ := by
  classical
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  by_contra hna
  have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact hab rfl
  have h2 : 2 ≤ G.indepNum := by
    simpa [Finset.card_pair hne] using hind.card_le_indepNum
  omega

/-- Every finite simple graph `G` on `n = Fintype.card V` vertices with `G.indepNum = 2`
contains `completeBipartiteGraph (Fin ℓ) (Fin ((n + 1) / 2 - ℓ))` as an immersion for any
positive integer `ℓ` with `2 * ℓ ≤ (n + 1) / 2`. -/
theorem hasImmersion_completeBipartiteGraph_of_indepNum_eq_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hα : G.indepNum = 2)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : 2 * ℓ ≤ (Fintype.card V + 1) / 2) :
    G.HasImmersion (completeBipartiteGraph (Fin ℓ) (Fin ((Fintype.card V + 1) / 2 - ℓ))) := by
  by_contra hno
  let e := Fintype.equivFin V
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  have hα_fin : (G.comap e.symm).indepNum = 2 := (indepNum_congr iso).trans hα
  have hcard : (Fintype.card (Fin (Fintype.card V)) + 1) / 2 = (Fintype.card V + 1) / 2 := by
    rw [Fintype.card_fin]
  have himm_fin : ¬ (G.comap e.symm).HasImmersion
      (completeBipartiteGraph (Fin ℓ)
        (Fin ((Fintype.card (Fin (Fintype.card V)) + 1) / 2 - ℓ))) := by
    rw [hcard]
    exact fun hc ↦ hno (iso.hasImmersion_iff.mp hc)
  have hcex : ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (ℓ' : ℕ), IsBicliqueCounterexample H ℓ' :=
    ⟨Fintype.card V, G.comap e.symm, ℓ, hα_fin, h1, hcard ▸ h2, himm_fin⟩
  obtain ⟨n, H, ℓ', hmin, hcrit⟩ := exists_isMinBicliqueCounterexample_isAlphaCritical hcex
  have hC4 := not_hasInducedCycle_four_of_isMinBicliqueCounterexample hmin hcrit
  have hK := hasCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four hmin.1.1.le hC4
  exact hmin.1.2.2.2 (hK.hasImmersion_completeBipartiteGraph (by have := hmin.1.2.2.1; omega))

/-- `Nat.card` formulation of the complete bipartite graph immersion theorem over `[Finite V]`. -/
theorem hasImmersion_completeBipartiteGraph_natCard_of_indepNum_eq_two
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum = 2)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : 2 * ℓ ≤ (Nat.card V + 1) / 2) :
    G.HasImmersion (completeBipartiteGraph (Fin ℓ) (Fin ((Nat.card V + 1) / 2 - ℓ))) := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at h2 ⊢
  exact hasImmersion_completeBipartiteGraph_of_indepNum_eq_two hα h1 h2

/-- Edge-lift immersion formulation: every finite simple graph `G` with `G.indepNum = 2` admits an
edge-lift immersion of `completeBipartiteGraph (Fin ℓ) (Fin ((Nat.card V + 1) / 2 - ℓ))` for any
positive integer `ℓ` with `2 * ℓ ≤ (Nat.card V + 1) / 2`. -/
theorem isEdgeLiftImmersion_completeBipartiteGraph_of_indepNum_eq_two
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum = 2)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : 2 * ℓ ≤ (Nat.card V + 1) / 2) :
    IsEdgeLiftImmersion G
      (completeBipartiteGraph (Fin ℓ) (Fin ((Nat.card V + 1) / 2 - ℓ))) :=
  (isEdgeLiftImmersion_iff_hasImmersion G _).mpr
    (hasImmersion_completeBipartiteGraph_natCard_of_indepNum_eq_two hα h1 h2)

/-- General complete bipartite immersion theorem for `G.indepNum ≤ 2` and arbitrary part sizes
`a + b ≤ (Fintype.card V + 1) / 2` (covering `α ≤ 1`, empty parts, and `b < a`). -/
theorem hasImmersion_completeBipartiteGraph_of_indepNum_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {a b : ℕ} (hab : a + b ≤ (Fintype.card V + 1) / 2) :
    G.HasImmersion (completeBipartiteGraph (Fin a) (Fin b)) := by
  have hhalf_le : (Fintype.card V + 1) / 2 ≤ Fintype.card V := by omega
  by_cases ha0 : a = 0
  · subst ha0; exact hasImmersion_completeBipartiteGraph_zero_left' G (by omega)
  by_cases hb0 : b = 0
  · subst hb0; exact hasImmersion_completeBipartiteGraph_zero_right' G (by omega)
  by_cases hα2 : G.indepNum = 2
  · by_cases hle : a ≤ b
    · exact (hasImmersion_completeBipartiteGraph_of_indepNum_eq_two hα2
        (by omega) (by omega)).completeBipartiteGraph_anti_le le_rfl (by omega)
    · exact ((hasImmersion_completeBipartiteGraph_of_indepNum_eq_two hα2
        (by omega) (by omega)).completeBipartiteGraph_anti_le le_rfl
          (by omega)).completeBipartiteGraph_symm
  · have htop : G = ⊤ := eq_top_of_indepNum_le_one_bi (by omega)
    subst htop
    have hk : a + b ≤ (⊤ : SimpleGraph V).cliqueNum := by
      rw [cliqueNum_top, Nat.card_eq_fintype_card]; omega
    exact (HasCliqueImmersion.of_le_cliqueNum hk).hasImmersion_completeBipartiteGraph le_rfl

/-- Edge-lift immersion formulation for `G.indepNum ≤ 2` and arbitrary
`a + b ≤ (Nat.card V + 1) / 2`. -/
theorem isEdgeLiftImmersion_completeBipartiteGraph_of_indepNum_le_two
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {a b : ℕ} (hab : a + b ≤ (Nat.card V + 1) / 2) :
    IsEdgeLiftImmersion G (completeBipartiteGraph (Fin a) (Fin b)) := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hab
  exact (isEdgeLiftImmersion_iff_hasImmersion G _).mpr
    (hasImmersion_completeBipartiteGraph_of_indepNum_le_two hα hab)

/-- Chromatic Woodall–Seymour immersion corollary: every finite simple graph `G` with
`G.indepNum = 2` contains `completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))` as
an immersion for every natural number `ℓ < G.chromaticNumber.toNat`. -/
theorem hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum = 2)
    {ℓ : ℕ} (hlt : ℓ < G.chromaticNumber.toNat) :
    G.HasImmersion (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))) :=
  hasImmersion_completeBipartiteGraph_chromaticNumber_of_forall_ceil_half
    (fun _ _ _ _ hH hab ↦
      hasImmersion_completeBipartiteGraph_of_indepNum_le_two hH.le
        (by simpa [Fintype.card_fin] using hab))
    hα.le (by omega)

/-- Chromatic biclique immersion theorem for `G.indepNum ≤ 2` and arbitrary
`a + b ≤ G.chromaticNumber.toNat`. -/
theorem hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_le_two
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {a b : ℕ} (hab : a + b ≤ G.chromaticNumber.toNat) :
    G.HasImmersion (completeBipartiteGraph (Fin a) (Fin b)) :=
  hasImmersion_completeBipartiteGraph_chromaticNumber_of_forall_ceil_half
    (fun _ _ _ _ hH hab' ↦
      hasImmersion_completeBipartiteGraph_of_indepNum_le_two hH.le
        (by simpa [Fintype.card_fin] using hab'))
    hα hab

/-- Edge-lift chromatic biclique immersion corollary: every finite simple graph `G` with
`G.indepNum = 2` admits an edge-lift immersion of `K_{ℓ, χ(G) - ℓ}` for every natural number
`ℓ < χ(G)`. -/
theorem isEdgeLiftImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two
    {V : Type*} [Finite V] {G : SimpleGraph V} (hα : G.indepNum = 2)
    {ℓ : ℕ} (hlt : ℓ < G.chromaticNumber.toNat) :
    IsEdgeLiftImmersion G
      (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))) :=
  (isEdgeLiftImmersion_iff_hasImmersion G _).mpr
    (hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two hα hlt)

end MainTheorems

/-! ### 3. Intended-Domain Witnesses and Boundary Sharpness -/

section Witnesses

/-- The join `C₄ ∨ K₅` on `Fin 4 ⊕ Fin 5`: contains an induced `4`-cycle and has
`indepNum = 2` on `9` vertices. -/
def c4JoinK5Graph : SimpleGraph (Fin 4 ⊕ Fin 5) :=
  (cycleGraph 4).join (⊤ : SimpleGraph (Fin 5))

/-- `c4JoinK5Graph` contains an induced `4`-cycle on the left summand `Fin 4`. -/
theorem c4JoinK5Graph_hasInducedCycle_four : c4JoinK5Graph.HasInducedCycle 4 :=
  ⟨Embedding.joinInl⟩

/-- `c4JoinK5Graph` has independence number `2`. -/
theorem c4JoinK5Graph_indepNum_eq_two : c4JoinK5Graph.indepNum = 2 := by
  classical
  have h2 : 2 ≤ c4JoinK5Graph.indepNum := by
    have hna02 : ¬ c4JoinK5Graph.Adj (.inl 0) (.inl 2) := by
      rw [c4JoinK5Graph, join_adj_inl]; decide
    have hind : c4JoinK5Graph.IsIndepSet
        (({Sum.inl (0 : Fin 4), Sum.inl 2} : Finset (Fin 4 ⊕ Fin 5)) : Set (Fin 4 ⊕ Fin 5)) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hna02 hadj
      · exact hna02 hadj.symm
      · exact hab rfl
    have hcard : ({Sum.inl (0 : Fin 4), Sum.inl 2} : Finset (Fin 4 ⊕ Fin 5)).card = 2 :=
      Finset.card_pair (by decide)
    simpa [hcard] using hind.card_le_indepNum
  have hle : c4JoinK5Graph.indepNum ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ c4JoinK5Graph.indepNum := by omega
    obtain ⟨s, hs⟩ := c4JoinK5Graph.exists_isNIndepSet_indepNum
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (h3.trans hs.card_eq.ge)
    have ht_ind : c4JoinK5Graph.IsIndepSet (t : Set (Fin 4 ⊕ Fin 5)) :=
      fun a ha b hb hab ↦ hs.isIndepSet (hts ha) (hts hb) hab
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht
    have hna1 : ¬ c4JoinK5Graph.Adj a b := ht_ind (by simp) (by simp) hab
    have hna2 : ¬ c4JoinK5Graph.Adj a c := ht_ind (by simp) (by simp) hac
    have hna3 : ¬ c4JoinK5Graph.Adj b c := ht_ind (by simp) (by simp) hbc
    dsimp only [c4JoinK5Graph] at hna1 hna2 hna3
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
    · have hc4 : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
          ¬ (cycleGraph 4).Adj x y → ¬ (cycleGraph 4).Adj x z → ¬ (cycleGraph 4).Adj y z →
          False := by decide
      rw [join_adj_inl] at hna1 hna2 hna3
      exact hc4 a b c (fun h ↦ hab (congrArg Sum.inl h)) (fun h ↦ hac (congrArg Sum.inl h))
        (fun h ↦ hbc (congrArg Sum.inl h)) hna1 hna2 hna3
    · exact hna2 (join_adj_inl_inr a c)
    · exact hna1 (join_adj_inl_inr a b)
    · exact hna1 (join_adj_inl_inr a b)
    · exact hna1 (join_adj_inr_inl a b)
    · exact hna2 (join_adj_inr.mpr (fun h ↦ hac (congrArg Sum.inr h)))
    · exact hna1 (join_adj_inr.mpr (fun h ↦ hab (congrArg Sum.inr h)))
    · exact hna1 (join_adj_inr.mpr (fun h ↦ hab (congrArg Sum.inr h)))
  exact le_antisymm hle h2

/-- Intended-domain non-vacuity witness: `c4JoinK5Graph` (`9` vertices, `α = 2`, contains `C₄`)
satisfies all hypotheses of the main theorem and therefore contains `K_{2, 3}` as both a
path-system and edge-lift immersion. -/
theorem c4JoinK5Graph_hasImmersion_k23 :
    c4JoinK5Graph.HasInducedCycle 4 ∧
      c4JoinK5Graph.indepNum = 2 ∧
      c4JoinK5Graph.HasImmersion (completeBipartiteGraph (Fin 2) (Fin 3)) ∧
      IsEdgeLiftImmersion c4JoinK5Graph (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  have h1 := c4JoinK5Graph_hasInducedCycle_four
  have h2 := c4JoinK5Graph_indepNum_eq_two
  have hcard : (Fintype.card (Fin 4 ⊕ Fin 5) + 1) / 2 - 2 = 3 := by decide
  have himm : c4JoinK5Graph.HasImmersion (completeBipartiteGraph (Fin 2) (Fin 3)) := by
    have h0 := hasImmersion_completeBipartiteGraph_of_indepNum_eq_two h2
      (by decide : 1 ≤ 2) (by decide : 2 * 2 ≤ (Fintype.card (Fin 4 ⊕ Fin 5) + 1) / 2)
    rwa [hcard] at h0
  exact ⟨h1, h2, himm, (isEdgeLiftImmersion_iff_hasImmersion c4JoinK5Graph _).mpr himm⟩

/-- Sharpness of `hab : a + b ≤ ⌈n/2⌉`: `K₄` (`indepNum = 1`) on `4` vertices has no immersion of
`K_{2, 3}` (needs `5 > 4` branch vertices). -/
theorem not_hasImmersion_completeBipartiteGraph_two_three_k4 :
    ¬ (⊤ : SimpleGraph (Fin 4)).HasImmersion (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  intro h
  have hcard := h.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

end Witnesses

end Papers.arxiv_2412_04522
