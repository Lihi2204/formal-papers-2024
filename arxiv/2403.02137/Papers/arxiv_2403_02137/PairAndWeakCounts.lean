module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.Defs

/-!
# Large-Component Pair Counts, Strongly Isolated Vertices, and Weak Connectivity

This module formalizes the finite combinatorial decompositions and weak-connectivity structures of
`arXiv:2403.02137v1` (*Are giants in random digraphs `almost' local?* by Remco van der Hofstad
and Manish Pandey):

1. **Large-component vertex and pair counts**:
   `largeInOutCount` ($Z_{\ge k}$), `largeClusterSqSum`, `largePairCount` ($N_n^k$), and
   `oneWayLargePairCount` ($N_n^k(2)$), proving the exact square decomposition
   (`largeInOutCount_sq_eq`, eq. 3.7), the two-sided comparison
   `oneWayLargePairCount_le_and_le_two_mul` (`lem: relation between two counts`), and cluster-size
   sandwich bounds relating `maxSCCSize`, `secondSCCSize`, `largeInOutCount`, and
   `largeClusterSqSum`.
2. **Strongly isolated vertices and SCC count bounds**:
   `stronglyIsolatedSet` ($V_1(G)$), `stronglyIsolatedCount`, and `stronglyIsolatedProp`
   ($\alpha_1(n)$, `def: Strongly isolated vertices`), together with
   `sccCount_le_card_sub_maxSCCSize_add_one` (`eq: upper bound no. scc`) and strongly isolated
   upper bounds.
3. **Weak component notions and sensitivity**:
   maximum in- and out-component sizes `maxInCompSize` / `maxOutCompSize`, the transitive-chain
   witness `exists_acyclic_linear_in_out_unit_scc` for Figure 1 (`Figure: representation`), and
   the Graham-Knuth-Motzkin weak component equivalence relation `gkmWeakSetoid` with its
   single-isolated-vertex collapse `gkm_collapse_fin_three` (`sec-large-weak-components`).

## Main declarations

- `Papers.«arxiv-2403.02137».largeInOutCount`, `Papers.«arxiv-2403.02137».largeClusterSqSum`,
  `Papers.«arxiv-2403.02137».largePairCount`, `Papers.«arxiv-2403.02137».oneWayLargePairCount`,
  `Papers.«arxiv-2403.02137».largeInOutCount_sq_eq`,
  `Papers.«arxiv-2403.02137».oneWayLargePairCount_le_and_le_two_mul`
- `Papers.«arxiv-2403.02137».stronglyIsolatedSet`,
  `Papers.«arxiv-2403.02137».stronglyIsolatedCount`,
  `Papers.«arxiv-2403.02137».stronglyIsolatedProp`,
  `Papers.«arxiv-2403.02137».sccCount_le_card_sub_maxSCCSize_add_one`
- `Papers.«arxiv-2403.02137».maxInCompSize`, `Papers.«arxiv-2403.02137».maxOutCompSize`,
  `Papers.«arxiv-2403.02137».exists_acyclic_linear_in_out_unit_scc`,
  `Papers.«arxiv-2403.02137».gkmWeakSetoid`, `Papers.«arxiv-2403.02137».gkm_collapse_fin_three`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `eq: squaring part 2` (lines 624-635): `largeInOutCount_sq_eq`.
  - `lem: relation between two counts` (lines 692-711): `oneWayLargePairCount_le_and_le_two_mul`.
  - `def: Strongly isolated vertices` (lines 914-922): `stronglyIsolatedSet`,
    `stronglyIsolatedCount`, `stronglyIsolatedProp`.
  - `eq: upper bound no. scc` (lines 444-446, 1155-1157):
    `sccCount_le_card_sub_maxSCCSize_add_one`.
  - `sec-large-weak-components` (lines 1177-1250): `maxInCompSize`, `maxOutCompSize`,
    `exists_acyclic_linear_in_out_unit_scc`, `gkmWeakSetoid`, `gkm_collapse_fin_three`.

## Formalization notes

- In `def: Strongly isolated vertices` (line 915), the unnormalized expression
  `$\alpha_1(n) = |V_1(G)|$` is written in prose, whereas `lem: Upper bound strongly isolated
  vertices` (line 934), `lem: number of strongly isolated vertices in locally tree-like graphs`
  (lines 1123 and 1131), and line 1152 use the normalized proportion
  `$\alpha_1(n) = |V_1(G_n)| / n$`. Both `stronglyIsolatedCount` and `stronglyIsolatedProp` are
  provided explicitly; see `README.md#formalization-notes`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2403_02137

section LargePairCounts
variable {V : Type*} [Fintype V]

/-- Number `Z_{\ge k}` of vertices in `D` whose in-component and out-component both have size at
least `k`. -/
noncomputable def largeInOutCount (D : Digraph V) (k : ℕ) : ℕ := by
  classical
  exact #{v : V | k ≤ inCompCard D v ∧ k ≤ outCompCard D v}

theorem largeInOutCount_le_card (D : Digraph V) (k : ℕ) :
    largeInOutCount D k ≤ Fintype.card V := by
  classical
  exact Finset.card_filter_le _ _

theorem largeInOutCount_eq_sum_ite (D : Digraph V) (k : ℕ) :
    (largeInOutCount D k : ℝ) =
      ∑ v : V, by
        classical exact if k ≤ inCompCard D v ∧ k ≤ outCompCard D v then (1 : ℝ) else 0 := by
  classical
  rw [largeInOutCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

@[simp]
theorem largeInOutCount_zero (D : Digraph V) :
    largeInOutCount D 0 = Fintype.card V := by
  classical
  simp [largeInOutCount]

/-- Sum of squared sizes `∑_C |C|^2 1_{|C^-| ≥ k, |C^+| ≥ k}` over SCCs with large in- and
out-components. -/
noncomputable def largeClusterSqSum (D : Digraph V) (k : ℕ) : ℕ := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  exact ∑ C : D.SCC,
    if k ≤ (sccInCompSet C).ncard ∧ k ≤ (sccOutCompSet C).ncard then C.finset.card ^ 2 else 0

/-- Number `N_n^k` of ordered vertex pairs `(x, y)` with `|\mathscr{C}^\pm_x|, |\mathscr{C}^\pm_y|
≥ k` belonging to distinct strongly connected components (`x \nleftrightarrow y`). -/
noncomputable def largePairCount (D : Digraph V) (k : ℕ) : ℕ := by
  classical
  exact #{p : V × V |
    k ≤ inCompCard D p.1 ∧ k ≤ outCompCard D p.1 ∧
    k ≤ inCompCard D p.2 ∧ k ≤ outCompCard D p.2 ∧ D.toSCC p.1 ≠ D.toSCC p.2}

/-- Asymmetric count `N_n^k(2)` of ordered vertex pairs `(x, y)` with
`|\mathscr{C}^\pm_x|, |\mathscr{C}^\pm_y| ≥ k` and no directed path from `x` to `y`. -/
noncomputable def oneWayLargePairCount (D : Digraph V) (k : ℕ) : ℕ := by
  classical
  exact #{p : V × V |
    k ≤ inCompCard D p.1 ∧ k ≤ outCompCard D p.1 ∧
    k ≤ inCompCard D p.2 ∧ k ≤ outCompCard D p.2 ∧ ¬ ReflTransGen D.Adj p.1 p.2}

theorem largePairCount_le_card_sq (D : Digraph V) (k : ℕ) :
    largePairCount D k ≤ (Fintype.card V) ^ 2 := by
  classical
  calc largePairCount D k ≤ Fintype.card (V × V) := Finset.card_filter_le _ _
    _ = (Fintype.card V) ^ 2 := by rw [Fintype.card_prod, sq]

theorem largePairCount_anti (D : Digraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    largePairCount D k₂ ≤ largePairCount D k₁ := by
  classical
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hk.trans hp.1, hk.trans hp.2.1, hk.trans hp.2.2.1, hk.trans hp.2.2.2.1, hp.2.2.2.2⟩

theorem oneWayLargePairCount_anti (D : Digraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    oneWayLargePairCount D k₂ ≤ oneWayLargePairCount D k₁ := by
  classical
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hk.trans hp.1, hk.trans hp.2.1, hk.trans hp.2.2.1, hk.trans hp.2.2.2.1, hp.2.2.2.2⟩

/-- Exact algebraic decomposition `Z_{\ge k}^2 = largeClusterSqSum D k + N_n^k` (`eq: squaring part
2`). -/
theorem largeInOutCount_sq_eq (D : Digraph V) (k : ℕ) :
    (largeInOutCount D k) ^ 2 = largeClusterSqSum D k + largePairCount D k := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  let P : V → Prop := fun v ↦ k ≤ inCompCard D v ∧ k ≤ outCompCard D v
  let S : Finset V := Finset.univ.filter P
  have hZ : largeInOutCount D k = S.card := by simp [largeInOutCount, S, P]
  have hprod : S.card ^ 2 = (S ×ˢ S).card := by rw [sq, Finset.card_product]
  have hsplit : S ×ˢ S =
      (S ×ˢ S).filter (fun p ↦ D.toSCC p.1 = D.toSCC p.2) ∪
      (S ×ˢ S).filter (fun p ↦ D.toSCC p.1 ≠ D.toSCC p.2) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((S ×ˢ S).filter fun p ↦ D.toSCC p.1 = D.toSCC p.2)
      ((S ×ˢ S).filter fun p ↦ D.toSCC p.1 ≠ D.toSCC p.2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hN : ((S ×ˢ S).filter fun p ↦ D.toSCC p.1 ≠ D.toSCC p.2).card = largePairCount D k := by
    simp only [largePairCount, S, P]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  have hdiag : ((S ×ˢ S).filter fun p ↦ D.toSCC p.1 = D.toSCC p.2).card =
      largeClusterSqSum D k := by
    let Q : D.SCC → Prop := fun C ↦ k ≤ (sccInCompSet C).ncard ∧ k ≤ (sccOutCompSet C).ncard
    have hPQ : ∀ v : V, P v ↔ Q (D.toSCC v) := by
      intro v
      simp [P, Q, inCompCard_def, outCompCard_def]
    have hbi : ((S ×ˢ S).filter fun p ↦ D.toSCC p.1 = D.toSCC p.2) =
        (Finset.univ.filter Q).biUnion (fun C ↦ C.finset ×ˢ C.finset) := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Digraph.SCC.mem_finset]
      constructor
      · rintro ⟨⟨hx, _⟩, hxy⟩
        exact ⟨D.toSCC x, (hPQ x).mp hx, rfl, hxy.symm⟩
      · rintro ⟨C, hC, rfl, hy⟩
        exact ⟨⟨(hPQ x).mpr hC, (hPQ y).mpr (hy.symm ▸ hC)⟩, hy.symm⟩
    rw [hbi, Finset.card_biUnion]
    · simp only [largeClusterSqSum, Q, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      split_ifs <;> simp [sq]
    · intro C₁ _ C₂ _ hne
      refine Finset.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 ↦ hne ?_
      have h1 := Digraph.SCC.mem_finset.mp (Finset.mem_product.mp hx1).1
      have h2 := Digraph.SCC.mem_finset.mp (Finset.mem_product.mp hx2).1
      exact h1.symm.trans h2
  rw [hZ, hprod, hsplit, Finset.card_union_of_disjoint hdisj, hdiag, hN]

/-- **Lemma 3.2** (`lem: relation between two counts`):
`N_n^k(2) ≤ N_n^k` and `N_n^k ≤ 2 * N_n^k(2)`. -/
theorem oneWayLargePairCount_le_and_le_two_mul (D : Digraph V) (k : ℕ) :
    oneWayLargePairCount D k ≤ largePairCount D k ∧
      largePairCount D k ≤ 2 * oneWayLargePairCount D k := by
  classical
  let L : V → Prop := fun v ↦ k ≤ inCompCard D v ∧ k ≤ outCompCard D v
  let A : Finset (V × V) := Finset.univ.filter fun p ↦ L p.1 ∧ L p.2 ∧ ¬ ReflTransGen D.Adj p.1 p.2
  let B : Finset (V × V) := Finset.univ.filter fun p ↦ L p.1 ∧ L p.2 ∧ ¬ ReflTransGen D.Adj p.2 p.1
  let U : Finset (V × V) := Finset.univ.filter fun p ↦ L p.1 ∧ L p.2 ∧ D.toSCC p.1 ≠ D.toSCC p.2
  have hU : U = A ∪ B := by
    ext ⟨x, y⟩
    simp only [U, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Digraph.toSCC_eq_iff, not_and_or]
    tauto
  have hAB : B.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2⟩
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      exact Prod.swap_injective h
    · intro ⟨x, y⟩ hp
      refine ⟨(y, x), ?_, rfl⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2⟩
  have hA_eq : A.card = oneWayLargePairCount D k := by
    simp only [A, L, oneWayLargePairCount]
    congr 1; ext ⟨x, y⟩; simp; tauto
  have hU_eq : U.card = largePairCount D k := by
    simp only [U, L, largePairCount]
    congr 1; ext ⟨x, y⟩; simp; tauto
  rw [← hA_eq, ← hU_eq, hU]
  exact ⟨Finset.card_le_card Finset.subset_union_left,
    (Finset.card_union_le A B).trans_eq (by rw [hAB, two_mul])⟩

/-- Upper bound `largeClusterSqSum D k ≤ maxSCCSize D * largeInOutCount D k` (`eq: using sum of
square to bound giant from below`). -/
theorem largeClusterSqSum_le_maxSCCSize_mul_largeInOutCount (D : Digraph V) (k : ℕ) :
    largeClusterSqSum D k ≤ maxSCCSize D * largeInOutCount D k := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  let Q : D.SCC → Prop := fun C ↦ k ≤ (sccInCompSet C).ncard ∧ k ≤ (sccOutCompSet C).ncard
  have hZ : largeInOutCount D k = ∑ C : D.SCC, if Q C then C.finset.card else 0 := by
    have hpart : (Finset.univ : Finset V).filter
        (fun v ↦ k ≤ inCompCard D v ∧ k ≤ outCompCard D v) =
        (Finset.univ.filter Q).biUnion Digraph.SCC.finset := by
      ext v
      simp [Q, inCompCard_def, outCompCard_def, Digraph.SCC.mem_finset]
    simp only [largeInOutCount, hpart]
    rw [Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ Digraph.SCC.disjoint_finset_of_ne hne),
      Finset.sum_filter]
  rw [hZ, Finset.mul_sum, largeClusterSqSum]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  split_ifs with hC
  · rw [sq]
    exact Nat.mul_le_mul_right _ (card_finset_le_maxSCCSize C)
  · simp

/-- If `k ≤ maxSCCSize D` (`1 ≤ k`), then `maxSCCSize D ^ 2 ≤ largeClusterSqSum D k`. -/
theorem maxSCCSize_sq_le_largeClusterSqSum {D : Digraph V} {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ maxSCCSize D) : (maxSCCSize D) ^ 2 ≤ largeClusterSqSum D k := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  have hpos : 0 < maxSCCSize D := lt_of_lt_of_le hk1 hk
  have hNE : Nonempty V := by
    by_contra hE
    have hle := maxSCCSize_le_card D
    have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hE)
    omega
  obtain ⟨C, hC⟩ := @exists_scc_card_eq_maxSCCSize V _ hNE D
  have hQ : k ≤ (sccInCompSet C).ncard ∧ k ≤ (sccOutCompSet C).ncard := by
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C
    rw [← sccCard_def] at hC
    simp only [sccInCompSet_toSCC, sccOutCompSet_toSCC, ← inCompCard_def, ← outCompCard_def]
    exact ⟨hk.trans (hC ▸ sccCard_le_inCompCard D v),
      hk.trans (hC ▸ sccCard_le_outCompCard D v)⟩
  rw [← hC, largeClusterSqSum]
  refine Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C) |>.trans' ?_
  simp [hQ]

/-- Every maximum-SCC subset `S` with `k ≤ maxSCCSize D` lies inside the large in- and
out-component vertex set, yielding `maxSCCSize D ≤ largeInOutCount D k`. -/
theorem subset_largeInOut_of_isMaxSCCFinset {D : Digraph V} {S : Finset V}
    (hS : IsMaxSCCFinset D S) {k : ℕ} (hk : k ≤ maxSCCSize D) {v : V} (hv : v ∈ S) :
    k ≤ inCompCard D v ∧ k ≤ outCompCard D v := by
  obtain ⟨C, rfl, hC⟩ := (isMaxSCCFinset_def D S).mp hS
  have hvC : D.toSCC v = C := Digraph.SCC.mem_finset.mp hv
  have hcard : sccCard D v = maxSCCSize D := by rw [sccCard_def, hvC, hC]
  exact ⟨hk.trans (hcard ▸ sccCard_le_inCompCard D v),
    hk.trans (hcard ▸ sccCard_le_outCompCard D v)⟩

theorem maxSCCSize_le_largeInOutCount {D : Digraph V} {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ maxSCCSize D) : maxSCCSize D ≤ largeInOutCount D k := by
  classical
  have hpos : 0 < maxSCCSize D := lt_of_lt_of_le hk1 hk
  have hNE : Nonempty V := by
    by_contra hE
    have hle := maxSCCSize_le_card D
    have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hE)
    omega
  have hS := @isMaxSCCFinset_maxSCCFinset V _ hNE D
  rw [← hS.card_eq, largeInOutCount]
  refine Finset.card_le_card fun v hv ↦ ?_
  simp [subset_largeInOut_of_isMaxSCCFinset hS hk hv]

/-- When `1 ≤ k` and `k ≤ secondSCCSize D`, the largest SCC and another distinct SCC of size at
least `k` lie disjointly inside `largeInOutCount D k`, yielding
`maxSCCSize D + secondSCCSize D ≤ largeInOutCount D k`. -/
theorem maxSCCSize_add_secondSCCSize_le_largeInOutCount {D : Digraph V} {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ secondSCCSize D) :
    maxSCCSize D + secondSCCSize D ≤ largeInOutCount D k := by
  classical
  have h2pos : 1 ≤ secondSCCSize D := hk1.trans hk2
  obtain ⟨A, B, hAB, hA, hB⟩ := exists_ne_scc_of_le_secondSCCSize h2pos le_rfl
  have hNE : Nonempty V := by
    obtain ⟨v, _⟩ := D.toSCC_surjective A; exact ⟨v⟩
  obtain ⟨Cmax, hCmax⟩ := @exists_scc_card_eq_maxSCCSize V _ hNE D
  obtain ⟨C₂, hne, hC₂⟩ : ∃ C₂ : D.SCC, Cmax ≠ C₂ ∧ secondSCCSize D ≤ C₂.finset.card := by
    by_cases hCA : Cmax = A
    · exact ⟨B, hCA ▸ hAB, hB⟩
    · exact ⟨A, hCA, hA⟩
  have hdisj := Digraph.SCC.disjoint_finset_of_ne hne
  have hsub : Cmax.finset ∪ C₂.finset ⊆
      Finset.univ.filter (fun v ↦ k ≤ inCompCard D v ∧ k ≤ outCompCard D v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · have hvC : sccCard D v = maxSCCSize D := by
        rw [sccCard_def, Digraph.SCC.mem_finset.mp hv1, hCmax]
      have hk_max : k ≤ maxSCCSize D := hk2.trans (secondSCCSize_le_maxSCCSize D)
      exact ⟨hk_max.trans (hvC ▸ sccCard_le_inCompCard D v),
        hk_max.trans (hvC ▸ sccCard_le_outCompCard D v)⟩
    · have hvC : secondSCCSize D ≤ sccCard D v := by
        rw [sccCard_def, Digraph.SCC.mem_finset.mp hv2]; exact hC₂
      exact ⟨(hk2.trans hvC).trans (sccCard_le_inCompCard D v),
        (hk2.trans hvC).trans (sccCard_le_outCompCard D v)⟩
  calc maxSCCSize D + secondSCCSize D
      ≤ Cmax.finset.card + C₂.finset.card := by omega
    _ = (Cmax.finset ∪ C₂.finset).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ largeInOutCount D k := Finset.card_le_card hsub

/-- Unconditional deterministic bound `maxSCCSize D ^ 2 ≤ largeClusterSqSum D k + k ^ 2` used in the
necessity direction of Theorem 1.2 (`eq: gives a contradiction`). -/
theorem maxSCCSize_sq_le_largeClusterSqSum_add_sq (D : Digraph V) (k : ℕ) :
    (maxSCCSize D) ^ 2 ≤ largeClusterSqSum D k + k ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [sq, zero_mul, add_zero]
    by_cases hm : maxSCCSize D = 0
    · simp [hm]
    · have h1 : 1 ≤ maxSCCSize D := Nat.pos_of_ne_zero hm
      have hsub := maxSCCSize_sq_le_largeClusterSqSum (D := D) (k := 1) le_rfl h1
      rw [← sq]
      refine hsub.trans ?_
      classical
      let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
      refine Finset.sum_le_sum fun C _ ↦ ?_
      split_ifs with h0 h1' <;> simp_all
  · by_cases hk : k ≤ maxSCCSize D
    · exact (maxSCCSize_sq_le_largeClusterSqSum hkpos hk).trans (Nat.le_add_right _ _)
    · push Not at hk
      exact (Nat.pow_le_pow_left hk.le 2).trans (Nat.le_add_left _ _)

end LargePairCounts

section StronglyIsolatedAndWeak
variable {V : Type*}

/-- Set `V_1(D)` of strongly isolated vertices `{v : V | sccVertexSet D v = {v}}`
(`def: Strongly isolated vertices`). -/
def stronglyIsolatedSet (D : Digraph V) : Set V :=
  {v : V | sccVertexSet D v = {v}}

lemma stronglyIsolatedSet_def (D : Digraph V) :
    stronglyIsolatedSet D = {v : V | sccVertexSet D v = {v}} := by rfl

@[simp, grind =]
theorem mem_stronglyIsolatedSet_iff {D : Digraph V} {v : V} :
    v ∈ stronglyIsolatedSet D ↔ sccVertexSet D v = {v} := by rfl

/-- Unnormalized count `|V_1(D)|` of strongly isolated vertices in `D` (`0` if infinite). -/
noncomputable def stronglyIsolatedCount (D : Digraph V) : ℕ :=
  (stronglyIsolatedSet D).ncard

lemma stronglyIsolatedCount_def (D : Digraph V) :
    stronglyIsolatedCount D = (stronglyIsolatedSet D).ncard := by rfl

/-- Normalized proportion `\alpha_1(n) = |V_1(D)| / |V|` of strongly isolated vertices in a finite
digraph `D` (`0` when `V` is empty). -/
noncomputable def stronglyIsolatedProp [Fintype V] (D : Digraph V) : ℝ :=
  (stronglyIsolatedCount D : ℝ) / (Fintype.card V : ℝ)

lemma stronglyIsolatedProp_def [Fintype V] (D : Digraph V) :
    stronglyIsolatedProp D = (stronglyIsolatedCount D : ℝ) / (Fintype.card V : ℝ) := by rfl

theorem mem_stronglyIsolatedSet_iff_sccCard_eq_one [Fintype V] {D : Digraph V} {v : V} :
    v ∈ stronglyIsolatedSet D ↔ sccCard D v = 1 := by
  rw [mem_stronglyIsolatedSet_iff, sccCard_def, sccVertexSet_eq_carrier,
    ← Digraph.SCC.coe_finset, Finset.card_eq_one]
  constructor
  · intro h
    refine ⟨v, Finset.coe_inj.mp ?_⟩
    simpa using h
  · rintro ⟨w, hw⟩
    have hmem : v ∈ (D.toSCC v).finset := Digraph.SCC.mem_finset.mpr rfl
    rw [hw, Finset.mem_singleton] at hmem
    subst hmem
    simp [hw]

/-- Each strongly isolated vertex forms a distinct singleton SCC, so `|V_1(D)| ≤ sccCount D`. -/
theorem stronglyIsolatedCount_le_sccCount [Finite V] (D : Digraph V) :
    stronglyIsolatedCount D ≤ sccCount D := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  rw [stronglyIsolatedCount_def, Set.ncard_eq_toFinset_card', sccCount_def,
    Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn D.toSCC (fun _ _ ↦ Finset.mem_univ _) ?_
  intro u hu v _ huv
  have hu' : sccVertexSet D u = {u} := by simpa using hu
  have hv' : v ∈ sccVertexSet D u := by
    rw [sccVertexSet_eq_carrier, Digraph.SCC.mem_carrier]
    exact huv.symm
  rw [hu', Set.mem_singleton_iff] at hv'
  exact hv'.symm

/-- Finite upper bound `sccCount D ≤ |V| - maxSCCSize D + 1` (`eq: upper bound no. scc`). -/
theorem sccCount_le_card_sub_maxSCCSize_add_one [Fintype V] [Nonempty V] (D : Digraph V) :
    sccCount D ≤ Fintype.card V - maxSCCSize D + 1 := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  obtain ⟨C₀, hC₀⟩ := exists_scc_card_eq_maxSCCSize D
  have hsum := Digraph.SCC.sum_card_finset (D := D)
  rw [← Finset.add_sum_erase Finset.univ (fun C : D.SCC ↦ C.finset.card) (Finset.mem_univ C₀),
    hC₀] at hsum
  have hrest : (Finset.univ.erase C₀).card ≤
      ∑ C ∈ Finset.univ.erase C₀, C.finset.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun C _ ↦ C.card_finset_pos
  have hcard : sccCount D = (Finset.univ.erase C₀).card + 1 := by
    rw [sccCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_erase_of_mem (Finset.mem_univ C₀)]
    have hpos : 0 < (Finset.univ : Finset D.SCC).card :=
      Finset.card_pos.mpr ⟨C₀, Finset.mem_univ C₀⟩
    omega
  omega

/-- When `2 ≤ maxSCCSize D`, no vertex of a largest SCC is strongly isolated, so
`stronglyIsolatedCount D ≤ |V| - maxSCCSize D`. -/
theorem stronglyIsolatedCount_le_card_sub_maxSCCSize [Fintype V] {D : Digraph V}
    (h2 : 2 ≤ maxSCCSize D) :
    stronglyIsolatedCount D ≤ Fintype.card V - maxSCCSize D := by
  classical
  have hNE : Nonempty V := by
    by_contra hE
    have hle := maxSCCSize_le_card D
    have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hE)
    omega
  obtain ⟨C₀, hC₀⟩ := @exists_scc_card_eq_maxSCCSize V _ hNE D
  rw [stronglyIsolatedCount_def, Set.ncard_eq_toFinset_card']
  have hsub : (stronglyIsolatedSet D).toFinset ⊆ Finset.univ \ C₀.finset := by
    intro v hv
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, fun hvC ↦ ?_⟩
    have h1 := mem_stronglyIsolatedSet_iff_sccCard_eq_one.mp (Set.mem_toFinset.mp hv)
    rw [sccCard_def, Digraph.SCC.mem_finset.mp hvC, hC₀] at h1
    omega
  calc (stronglyIsolatedSet D).toFinset.card
      ≤ (Finset.univ \ C₀.finset).card := Finset.card_le_card hsub
    _ = Fintype.card V - maxSCCSize D := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hC₀]

/-- Unconditional bound `stronglyIsolatedCount D ≤ |V| - maxSCCSize D + 1` on nonempty finite
digraphs (sharp at `maxSCCSize D = 1` on `⊥`). -/
theorem stronglyIsolatedCount_le_card_sub_maxSCCSize_add_one [Fintype V] [Nonempty V]
    (D : Digraph V) :
    stronglyIsolatedCount D ≤ Fintype.card V - maxSCCSize D + 1 :=
  (stronglyIsolatedCount_le_sccCount D).trans (sccCount_le_card_sub_maxSCCSize_add_one D)

/-- Maximum in-component size `\mathscr{I}_{\max} = \max_{v \in V} |\mathscr{C}^-_v|`
(`sec-large-weak-components`). -/
noncomputable def maxInCompSize [Fintype V] (D : Digraph V) : ℕ :=
  (Finset.univ : Finset V).sup (inCompCard D)

lemma maxInCompSize_def [Fintype V] (D : Digraph V) :
    maxInCompSize D = (Finset.univ : Finset V).sup (inCompCard D) := by rfl

/-- Maximum out-component size `\mathscr{O}_{\max} = \max_{v \in V} |\mathscr{C}^+_v|`
(`sec-large-weak-components`). -/
noncomputable def maxOutCompSize [Fintype V] (D : Digraph V) : ℕ :=
  (Finset.univ : Finset V).sup (outCompCard D)

lemma maxOutCompSize_def [Fintype V] (D : Digraph V) :
    maxOutCompSize D = (Finset.univ : Finset V).sup (outCompCard D) := by rfl

theorem maxSCCSize_le_maxInCompSize [Fintype V] (D : Digraph V) :
    maxSCCSize D ≤ maxInCompSize D := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · obtain ⟨C, hC⟩ := exists_scc_card_eq_maxSCCSize D
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C
    rw [← hC, ← sccCard_def]
    exact (sccCard_le_inCompCard D v).trans (Finset.le_sup (Finset.mem_univ v))

theorem maxSCCSize_le_maxOutCompSize [Fintype V] (D : Digraph V) :
    maxSCCSize D ≤ maxOutCompSize D := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · obtain ⟨C, hC⟩ := exists_scc_card_eq_maxSCCSize D
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C
    rw [← hC, ← sccCard_def]
    exact (sccCard_le_outCompCard D v).trans (Finset.le_sup (Finset.mem_univ v))

/-- Formalizes Figure 1 (`Figure: representation`): for every `n ≥ 1`, the transitive chain on
`Fin n` has largest SCC of size `1` while its largest in-component and largest out-component both
have full linear size `n`. -/
theorem exists_acyclic_linear_in_out_unit_scc {n : ℕ} (hn : 1 ≤ n) :
    ∃ D : Digraph (Fin n), D.IsAcyclic ∧ maxSCCSize D = 1 ∧
      maxInCompSize D = n ∧ maxOutCompSize D = n := by
  classical
  let D : Digraph (Fin n) := ⟨fun u v ↦ u < v⟩
  have htrans : ∀ {u w : Fin n}, TransGen D.Adj u w → u < w := by
    intro u w h
    induction h with
    | single h => exact h
    | tail _ h ih => exact ih.trans h
  have hacyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hvv
    exact lt_irrefl v (htrans hvv)
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨D, hacyc, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [maxSCCSize_le_iff]
      intro C
      obtain ⟨v, rfl⟩ := D.toSCC_surjective C
      have h1 : (D.toSCC v).finset = {v} := by
        ext x
        rw [Digraph.SCC.mem_finset, Finset.mem_singleton, Digraph.toSCC_eq_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ hacyc.eq_of_reflTransGen h1 h2, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩
      simp [h1]
    · exact maxSCCSize_pos D
  · apply le_antisymm
    · rw [maxInCompSize_def]
      exact Finset.sup_le fun v _ ↦ (inCompCard_le_card D v).trans_eq (Fintype.card_fin n)
    · let last : Fin n := ⟨n - 1, by omega⟩
      have hall : inCompSet D last = Set.univ := by
        ext x
        simp only [mem_inCompSet_iff_reflTransGen, Set.mem_univ, iff_true]
        have hxle : x ≤ last := Fin.le_def.mpr (Nat.le_sub_one_of_lt x.isLt)
        rcases eq_or_lt_of_le hxle with rfl | hlt
        · exact .refl
        · exact .single hlt
      calc n = inCompCard D last := by rw [inCompCard_def, hall]; simp
        _ ≤ maxInCompSize D := by
          rw [maxInCompSize_def]; exact Finset.le_sup (f := inCompCard D) (Finset.mem_univ last)
  · apply le_antisymm
    · rw [maxOutCompSize_def]
      exact Finset.sup_le fun v _ ↦ (outCompCard_le_card D v).trans_eq (Fintype.card_fin n)
    · let first : Fin n := ⟨0, by omega⟩
      have hall : outCompSet D first = Set.univ := by
        ext x
        simp only [mem_outCompSet_iff_reflTransGen, Set.mem_univ, iff_true]
        have hxle : first ≤ x := Fin.le_def.mpr (Nat.zero_le _)
        rcases eq_or_lt_of_le hxle with h | hlt
        · exact h ▸ .refl
        · exact .single hlt
      calc n = outCompCard D first := by rw [outCompCard_def, hall]; simp
        _ ≤ maxOutCompSize D := by
          rw [maxOutCompSize_def]; exact Finset.le_sup (f := outCompCard D) (Finset.mem_univ first)

/-- Single-step Graham-Knuth-Motzkin compatibility `u ≈ v`: either `u` and `v` are mutually
reachable (`max(d(u, v), d(v, u)) < ∞`) or neither can reach the other
(`min(d(u, v), d(v, u)) = ∞`). -/
def gkmStepRel (D : Digraph V) (u v : V) : Prop :=
  max (D.edist u v) (D.edist v u) < ⊤ ∨ min (D.edist u v) (D.edist v u) = ⊤

lemma gkmStepRel_def (D : Digraph V) (u v : V) :
    gkmStepRel D u v ↔
      (max (D.edist u v) (D.edist v u) < ⊤ ∨ min (D.edist u v) (D.edist v u) = ⊤) := by rfl

theorem gkmStepRel_refl (D : Digraph V) (v : V) : gkmStepRel D v v :=
  .inl (by simp)

theorem gkmStepRel_symm {D : Digraph V} {u v : V} (h : gkmStepRel D u v) :
    gkmStepRel D v u := by
  simpa [gkmStepRel, max_comm, min_comm] using h

/-- Graham-Knuth-Motzkin weak component `Setoid` defined as the transitive closure of `gkmStepRel`
(`sec-large-weak-components`, lines 1242-1250). -/
def gkmWeakSetoid (D : Digraph V) : Setoid V where
  r := ReflTransGen (gkmStepRel D)
  iseqv := ⟨fun _ ↦ .refl,
    fun h ↦ by
      induction h with
      | refl => exact .refl
      | tail _ hxy ih => exact .head (gkmStepRel_symm hxy) ih,
    fun h1 h2 ↦ h1.trans h2⟩

/-- Formalizes the non-locality sensitivity noted in Section 6.2 (line 1249): on the two-vertex
single-arc digraph `0 → 1`, vertices `0` and `1` lie in distinct Graham-Knuth-Motzkin weak
components, whereas adding a single isolated vertex `2` merges all vertices into one component. -/
theorem gkm_collapse_fin_three :
    let D₂ : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    let D₃ : Digraph (Fin 3) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    ¬ (gkmWeakSetoid D₂).r 0 1 ∧ ∀ u v : Fin 3, (gkmWeakSetoid D₃).r u v := by
  intro D₂ D₃
  have h01_le : D₂.edist 0 1 ≤ 1 := Digraph.edist_le_of_adj ⟨rfl, rfl⟩
  have h10_top : D₂.edist 1 0 = ⊤ := by
    rw [Digraph.edist_eq_top_iff_not_reflTransGen]
    intro hp
    have h1 : ∀ z : Fin 2, ReflTransGen D₂.Adj 1 z → z = 1 := by
      intro z hz
      induction hz with
      | refl => rfl
      | tail _ hxy ih =>
        subst ih
        exact absurd hxy.1 (by decide)
    exact absurd (h1 0 hp) (by decide)
  have hnot01 : ¬ gkmStepRel D₂ 0 1 := by
    rintro (hmax | hmin)
    · rw [h10_top, max_top_right] at hmax; exact lt_irrefl ⊤ hmax
    · have hle : min (D₂.edist 0 1) (D₂.edist 1 0) ≤ 1 := min_le_of_left_le h01_le
      simp [hmin] at hle
  have hD₂_not : ∀ u v : Fin 2, gkmStepRel D₂ u v → u = v := by
    intro u v h
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
      · rfl
      · rw [Fin.eq_zero v'] at h
        exact False.elim (hnot01 h)
    · rw [Fin.eq_zero u'] at h ⊢
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
      · exact False.elim (hnot01 (gkmStepRel_symm h))
      · rw [Fin.eq_zero v']
  refine ⟨fun h01 ↦ ?_, ?_⟩
  · have heq : ∀ z : Fin 2, ReflTransGen (gkmStepRel D₂) 0 z → z = 0 := by
      intro z hz
      induction hz with
      | refl => rfl
      | tail _ hxy ih =>
        subst ih
        exact (hD₂_not _ _ hxy).symm
    exact absurd (heq 1 h01) (by decide)
  · have hiso : ∀ u : Fin 3, u ≠ 2 → gkmStepRel D₃ u 2 := by
      intro u hu
      refine .inr ?_
      have hu2 : D₃.edist u 2 = ⊤ := by
        rw [Digraph.edist_eq_top_iff_not_reflTransGen]
        intro hp
        cases hp with
        | refl => exact hu rfl
        | tail _ hxy => exact absurd hxy.2 (by decide)
      have h2u : D₃.edist 2 u = ⊤ := by
        rw [Digraph.edist_eq_top_iff_not_reflTransGen]
        intro hp
        have h2 : ∀ z : Fin 3, ReflTransGen D₃.Adj 2 z → z = 2 := by
          intro z hz
          induction hz with
          | refl => rfl
          | tail _ hxy ih =>
            subst ih
            exact absurd hxy.1 (by decide)
        exact hu (h2 u hp)
      simp [hu2, h2u]
    have h2 : ∀ u : Fin 3, (gkmWeakSetoid D₃).r u 2 := by
      intro u
      by_cases hu : u = 2
      · subst hu; exact .refl
      · exact .single (hiso u hu)
    intro u v
    exact (gkmWeakSetoid D₃).iseqv.trans (h2 u) ((gkmWeakSetoid D₃).iseqv.symm (h2 v))

end StronglyIsolatedAndWeak

end Papers.arxiv_2403_02137
