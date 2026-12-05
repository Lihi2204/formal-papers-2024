module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Artificial intelligence and
   machine learning generated conjectures with TxGraffiti", arXiv:2407.02731 (v1),
   https://arxiv.org/abs/2407.02731v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02731.ConjecturingPipeline
public import Papers.arxiv_2407_02731.GraphDefs
public import Papers.arxiv_2407_02731.ZeroForcingBound

/-!
# Concrete Graph-Database Instantiations of the TxGraffiti Pipeline

This module instantiates the `FeatureTable`, `AffineConjecture`, `theoFilter`, and
`txGraffitiFilter` framework on finite simple graph databases for Equations (1)–(2), Conjectures
2–4, and Table 1 Rows 1–5 of Randy Davila, *Artificial intelligence and machine learning generated
conjectures with TxGraffiti* (`arXiv:2407.02731v1`).

## Main declarations

- **Universal database validity**:
  - `Papers.arxiv_2407_02731.holdsOn_conjIndepOrder`,
    `Papers.arxiv_2407_02731.holdsOn_conjIndepOrderConnected`,
    `Papers.arxiv_2407_02731.holdsOn_conjZeroForcingVertexCoverClawFree`,
    `Papers.arxiv_2407_02731.holdsOn_conjIndepTotalDomCubic`,
    `Papers.arxiv_2407_02731.holdsOn_conjIndepTwoDomClawFree`,
    `Papers.arxiv_2407_02731.holdsOn_conjEdgeDomMatchingCubic`,
    `Papers.arxiv_2407_02731.holdsOn_conjAlphaMuPosRegular`,
    `Papers.arxiv_2407_02731.holdsOn_conjAlphaMuCubic`.
- **Theo generality elimination and concrete feature-table witnesses**:
  - `Papers.arxiv_2407_02731.isConnectedPosRegularBool_of_isConnectedCubicBool`,
    `Papers.arxiv_2407_02731.ineqRelation_conjAlphaMuCubic_eq`,
    `Papers.arxiv_2407_02731.hypothesisObjects_conjAlphaMuCubic_subset`,
    `Papers.arxiv_2407_02731.theoFilter_eliminates_conjAlphaMuCubic`,
    `Papers.arxiv_2407_02731.connected_cycleGraph_four`,
    `Papers.arxiv_2407_02731.sharpOn_conjZeroForcingVertexCoverClawFree_c4_k4_database`,
    `Papers.arxiv_2407_02731.theoFilter_k4_c4_database`,
    `Papers.arxiv_2407_02731.theoFilter_k33_k6_database`,
    `Papers.arxiv_2407_02731.txGraffitiFilter_k33_k6_star_featureTable`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02731v1`), Sections 1, 3.3,
and 4.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2407_02731

open scoped Papers.arxiv_2407_02731

/-! ### 1. Universal Database Validity of Formalized Conjectures -/

section ConcreteValidity

/-- Equation (1) (`conjIndepOrder`) holds on every finite database `db` of simple graphs on `V`. -/
theorem holdsOn_conjIndepOrder {V : Type*} [Fintype V] (db : Finset (SimpleGraph V)) :
    (conjIndepOrder V).HoldsOn db evalGraphInvariant := by
  rw [conjIndepOrder_def, AffineConjecture.holdsOn_iff, isBoundingOn_upper_iff]
  intro G _
  simp only [evalGraphInvariant_indep, evalGraphInvariant_order, affineFun_apply,
    one_mul, add_zero, Nat.cast_le]
  exact indepNum_le_card G

/-- Equation (2) (`conjIndepOrderConnected`) holds on every finite database `db` of simple graphs
on a finite nontrivial vertex type `V`. -/
theorem holdsOn_conjIndepOrderConnected {V : Type*} [Fintype V] [Nontrivial V]
    (db : Finset (SimpleGraph V)) :
    (conjIndepOrderConnected V).HoldsOn db evalGraphInvariant := by
  rw [conjIndepOrderConnected_def, AffineConjecture.holdsOn_iff, isBoundingOn_upper_iff]
  intro G hG
  rw [mem_hypothesisSlice, isConnectedBool_eq_true_iff] at hG
  have hle := indepNum_add_one_le_card_of_connected hG.2
  have hleR : (G.indepNum : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hle
  simp only [evalGraphInvariant_indep, evalGraphInvariant_order, affineFun_apply, one_mul]
  linarith

/-- Table 1 Row 2 (`conjZeroForcingVertexCoverClawFree`) holds on every finite database `db` of
simple graphs on `V`. -/
theorem holdsOn_conjZeroForcingVertexCoverClawFree {V : Type*} [Fintype V]
    (db : Finset (SimpleGraph V)) :
    (conjZeroForcingVertexCoverClawFree V).HoldsOn db evalGraphInvariant := by
  rw [conjZeroForcingVertexCoverClawFree_def, AffineConjecture.holdsOn_iff,
    isBoundingOn_upper_iff]
  intro G hG
  rw [mem_hypothesisSlice, isNoIsolatedClawFreeBool_eq_true_iff] at hG
  simp only [evalGraphInvariant_zeroForcing, evalGraphInvariant_vertexCover, affineFun_apply,
    one_mul, add_zero, Nat.cast_le]
  exact zeroForcingNumber_le_vertexCoverNum_toNat_of_isClawFree hG.2.2 hG.2.1

/-- Every connected cubic ($3$-regular) graph is connected and $r$-regular with $r = 3 > 0$. -/
theorem isConnectedPosRegularBool_of_isConnectedCubicBool {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : isConnectedCubicBool G = true) :
    isConnectedPosRegularBool G = true := by
  classical
  obtain ⟨hconn, hreg⟩ := (isConnectedCubicBool_eq_true_iff G).mp h
  exact (isConnectedPosRegularBool_eq_true_iff G).mpr ⟨hconn, 3, by decide, hreg⟩

/-- Table 1 Row 3 (`conjIndepTotalDomCubic`) holds on every finite database `db` of simple graphs
on `V`. -/
theorem holdsOn_conjIndepTotalDomCubic {V : Type*} [Fintype V] (db : Finset (SimpleGraph V)) :
    (conjIndepTotalDomCubic V).HoldsOn db evalGraphInvariant := by
  classical
  rw [conjIndepTotalDomCubic_def, AffineConjecture.holdsOn_iff, isBoundingOn_upper_iff]
  intro G hG
  rw [mem_hypothesisSlice, isConnectedCubicBool_eq_true_iff] at hG
  simp only [evalGraphInvariant_indep, evalGraphInvariant_totalDom, affineFun_apply, add_zero]
  exact indepNum_le_three_halves_totalDominationNumber_of_isCubic ((isCubic_iff G).mpr hG.2.2)

/-- Table 1 Row 4 (`conjIndepTwoDomClawFree`) holds on every finite database `db` of simple graphs
on `V`. -/
theorem holdsOn_conjIndepTwoDomClawFree {V : Type*} [Fintype V] (db : Finset (SimpleGraph V)) :
    (conjIndepTwoDomClawFree V).HoldsOn db evalGraphInvariant := by
  rw [conjIndepTwoDomClawFree_def, AffineConjecture.holdsOn_iff, isBoundingOn_upper_iff]
  intro G hG
  rw [mem_hypothesisSlice, isClawFreeBool_eq_true_iff] at hG
  simp only [evalGraphInvariant_indep, evalGraphInvariant_twoDom, affineFun_apply,
    one_mul, add_zero, Nat.cast_le]
  exact indepNum_le_multiDominationNumber_two_of_isClawFree hG.2

/-- Table 1 Row 5 (`conjEdgeDomMatchingCubic`) holds on every finite database `db` of simple graphs
on `V`. -/
theorem holdsOn_conjEdgeDomMatchingCubic {V : Type*} [Fintype V] (db : Finset (SimpleGraph V)) :
    (conjEdgeDomMatchingCubic V).HoldsOn db evalGraphInvariant := by
  classical
  rw [conjEdgeDomMatchingCubic_def, AffineConjecture.holdsOn_iff, isBoundingOn_lower_iff]
  intro G hG
  rw [mem_hypothesisSlice, isConnectedCubicBool_eq_true_iff] at hG
  simp only [evalGraphInvariant_edgeDom, evalGraphInvariant_matching, affineFun_apply, add_zero]
  exact three_fifths_matchingNumber_le_edgeDominationNumber_of_isCubic ((isCubic_iff G).mpr hG.2.2)

/-- Conjecture 2 (`conjAlphaMuCubic`) and Conjecture 3 (`conjAlphaMuPosRegular`) have the exact
same inequality relation $\alpha(G) \le 1 \cdot \mu(G) + 0$. -/
theorem ineqRelation_conjAlphaMuCubic_eq (V : Type*) [Fintype V] :
    (conjAlphaMuCubic V).ineqRelation = (conjAlphaMuPosRegular V).ineqRelation := by
  simp [conjAlphaMuCubic_def, conjAlphaMuPosRegular_def]

/-- By Theorem 5 (`indepNum_le_matchingNumber_of_isRegularOfDegree`), Conjecture 3
(`conjAlphaMuPosRegular`) holds on **every** finite database `db` of simple graphs on `V`. -/
theorem holdsOn_conjAlphaMuPosRegular {V : Type*} [Fintype V]
    (db : Finset (SimpleGraph V)) :
    (conjAlphaMuPosRegular V).HoldsOn db evalGraphInvariant := by
  classical
  rw [conjAlphaMuPosRegular_def, AffineConjecture.holdsOn_iff, isBoundingOn_upper_iff]
  intro G hG
  rw [mem_hypothesisSlice, isConnectedPosRegularBool_eq_true_iff] at hG
  obtain ⟨_, _, ⟨r, hr, hreg⟩⟩ := hG
  simp only [evalGraphInvariant_indep, evalGraphInvariant_matching, affineFun_apply,
    one_mul, add_zero, Nat.cast_le]
  exact indepNum_le_matchingNumber_of_isRegularOfDegree hreg hr

/-- For any database `db` of simple graphs on `V`, the hypothesis set of Conjecture 2
(`conjAlphaMuCubic`) is contained in the hypothesis set of Conjecture 3
(`conjAlphaMuPosRegular`). -/
theorem hypothesisObjects_conjAlphaMuCubic_subset {V : Type*} [Fintype V]
    (db : Finset (SimpleGraph V)) :
    (conjAlphaMuCubic V).hypothesisObjects db ⊆ (conjAlphaMuPosRegular V).hypothesisObjects db := by
  rw [AffineConjecture.hypothesisObjects_def, AffineConjecture.hypothesisObjects_def,
    conjAlphaMuCubic_def, conjAlphaMuPosRegular_def]
  exact hypothesisSlice_mono fun G _ ↦ isConnectedPosRegularBool_of_isConnectedCubicBool G

/-- By Theo's deduction principle (`holdsOn_of_ineqRelation_eq_of_hypothesisObjects_subset`) and
Theorem 5, Conjecture 2 (`conjAlphaMuCubic`) holds on **every** finite database `db` of simple
graphs on `V`. -/
theorem holdsOn_conjAlphaMuCubic {V : Type*} [Fintype V]
    (db : Finset (SimpleGraph V)) :
    (conjAlphaMuCubic V).HoldsOn db evalGraphInvariant :=
  holdsOn_of_ineqRelation_eq_of_hypothesisObjects_subset
    (ineqRelation_conjAlphaMuCubic_eq V).symm
    (hypothesisObjects_conjAlphaMuCubic_subset db)
    (holdsOn_conjAlphaMuPosRegular db)

end ConcreteValidity

/-! ### 2. Theo Elimination and End-to-End Feature-Table Witnesses -/

section ConcreteWitnesses

/-- **Theo Elimination of Conjecture 2 in Favor of Conjecture 3 (`\label{subsec:filter}`,
lines 380–395)**: on any database `db` of simple graphs on `V` containing at least one connected
non-cubic regular graph `G_reg` of positive degree ($r \ne 3$, $r > 0$), the hypothesis set of
Conjecture 2 is a strict subset of the hypothesis set of Conjecture 3, and `theoFilter` removes
Conjecture 2 while retaining Conjecture 3. -/
theorem theoFilter_eliminates_conjAlphaMuCubic {V : Type*} [Fintype V]
    (db : Finset (SimpleGraph V)) {G_reg : SimpleGraph V} [DecidableRel G_reg.Adj] {r : ℕ}
    (hmem : G_reg ∈ db) (hconn : G_reg.Connected) (hreg : G_reg.IsRegularOfDegree r)
    (hr : 0 < r) (hne3 : r ≠ 3) :
    theoFilter db [conjAlphaMuCubic V, conjAlphaMuPosRegular V] = [conjAlphaMuPosRegular V] := by
  classical
  have hssub : (conjAlphaMuCubic V).hypothesisObjects db ⊂
      (conjAlphaMuPosRegular V).hypothesisObjects db := by
    refine (Finset.ssubset_iff_of_subset (hypothesisObjects_conjAlphaMuCubic_subset db)).mpr
      ⟨G_reg, ?_, ?_⟩
    · rw [AffineConjecture.hypothesisObjects_def, conjAlphaMuPosRegular_def, mem_hypothesisSlice,
        isConnectedPosRegularBool_eq_true_iff]
      exact ⟨hmem, hconn, r, hr, hreg⟩
    · rw [AffineConjecture.hypothesisObjects_def, conjAlphaMuCubic_def, mem_hypothesisSlice,
        isConnectedCubicBool_eq_true_iff]
      rintro ⟨_, _, hreg3⟩
      obtain ⟨v⟩ : Nonempty V := hconn.nonempty
      have h1 := hreg v
      have h2 := hreg3 v
      exact hne3 (h1.symm.trans h2)
  have hsub_cubic : IsTheoSubsumed db [conjAlphaMuCubic V, conjAlphaMuPosRegular V]
      (conjAlphaMuCubic V) :=
    (isTheoSubsumed_iff ..).mpr
      ⟨conjAlphaMuPosRegular V, by simp, (ineqRelation_conjAlphaMuCubic_eq V).symm, hssub⟩
  have hnotsub_reg : ¬ IsTheoSubsumed db [conjAlphaMuCubic V, conjAlphaMuPosRegular V]
      (conjAlphaMuPosRegular V) := by
    intro hsub
    obtain ⟨c', hc', _, hssub'⟩ := (isTheoSubsumed_iff ..).mp hsub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact not_lt_of_ge (hypothesisObjects_conjAlphaMuCubic_subset db) hssub'
    · exact ssubset_irrefl _ hssub'
  rw [theoFilter_def]
  simp [hsub_cubic, hnotsub_reg]

/-- The $4$-cycle $C_4$ (`cycleGraph 4`) is connected. -/
theorem connected_cycleGraph_four : (cycleGraph 4).Connected := by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have hreach : ∀ v : Fin 4, (cycleGraph 4).Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨0⟩ }

/-- Concrete Table 1 Row 2 witness on `V = Fin 4`: on the feature table
`T = graphFeatureTable {C_4, K_4}`, `conjZeroForcingVertexCoverClawFree (Fin 4)` is valid and sharp
on `(T.objects, T.numProp)`, attaining equality $Z(C_4) = 2 = \beta(C_4)$ on $C_4$. -/
theorem sharpOn_conjZeroForcingVertexCoverClawFree_c4_k4_database :
    ∃ db : Finset (SimpleGraph (Fin 4)),
      (∀ G, G ∈ db ↔ G = cycleGraph 4 ∨ G = ⊤) ∧
      let T := graphFeatureTable db
      (conjZeroForcingVertexCoverClawFree (Fin 4)).IsSharpOn T.objects T.numProp := by
  classical
  let db : Finset (SimpleGraph (Fin 4)) := {cycleGraph 4, ⊤}
  refine ⟨db, fun G ↦ by simp [db], ?_⟩
  dsimp only
  rw [graphFeatureTable_objects, graphFeatureTable_numProp, AffineConjecture.isSharpOn_iff,
    isSharpBoundingOn_iff_exists_eq]
  refine ⟨(AffineConjecture.holdsOn_iff ..).mp (holdsOn_conjZeroForcingVertexCoverClawFree db),
    cycleGraph 4, ?_, ?_⟩
  · rw [conjZeroForcingVertexCoverClawFree_def, mem_hypothesisSlice,
      isNoIsolatedClawFreeBool_eq_true_iff]
    exact ⟨by simp [db], zeroForcingNumber_eq_vertexCoverNum_cycleGraph_four.2.1,
      zeroForcingNumber_eq_vertexCoverNum_cycleGraph_four.1⟩
  · have hZ := zeroForcingNumber_eq_vertexCoverNum_cycleGraph_four.2.2.2
    have hβ : (cycleGraph 4).vertexCoverNum.toNat = 2 := by
      have h1 := zeroForcingNumber_eq_vertexCoverNum_cycleGraph_four.2.2.1
      rw [hZ] at h1
      have h2 : (cycleGraph 4).vertexCoverNum = 2 := h1.symm
      rw [h2]
      rfl
    simp [conjZeroForcingVertexCoverClawFree_def, hZ, hβ]

/-- Concrete witness on `V = Fin 4`: on the feature table `T = graphFeatureTable {K_4, C_4}`,
where $K_4$ is connected and cubic ($3$-regular) and $C_4$ is connected and $2$-regular with
$\alpha(C_4) = 2 = \mu(C_4)$, Conjecture 2 holds on `T.objects`, Conjecture 3 is valid and sharp
on `(T.objects, T.numProp)`, and `theoFilter` eliminates Conjecture 2 and outputs
`[conjAlphaMuPosRegular (Fin 4)]`. -/
theorem theoFilter_k4_c4_database :
    ∃ db : Finset (SimpleGraph (Fin 4)),
      (∀ G, G ∈ db ↔ G = ⊤ ∨ G = cycleGraph 4) ∧
      let T := graphFeatureTable db
      (conjAlphaMuCubic (Fin 4)).HoldsOn T.objects T.numProp ∧
        (conjAlphaMuPosRegular (Fin 4)).IsSharpOn T.objects T.numProp ∧
        theoFilter T.objects [conjAlphaMuCubic (Fin 4), conjAlphaMuPosRegular (Fin 4)] =
          [conjAlphaMuPosRegular (Fin 4)] := by
  classical
  let db : Finset (SimpleGraph (Fin 4)) := {⊤, cycleGraph 4}
  have hC4_conn : (cycleGraph 4).Connected := connected_cycleGraph_four
  have hC4_reg : (cycleGraph 4).IsRegularOfDegree 2 := fun v ↦
    cycleGraph_degree_three_le (n := 1) (v := v)
  have hC4_α : (cycleGraph 4).indepNum = 2 :=
    indepNum_eq_multiDominationNumber_two_cycleGraph_four.2.1.trans
      indepNum_eq_multiDominationNumber_two_cycleGraph_four.2.2
  have hC4_μ : (cycleGraph 4).matchingNumber = 2 := by
    refine le_antisymm ?_
      (hC4_α.symm.trans_le (indepNum_le_matchingNumber_of_isRegularOfDegree hC4_reg (by decide)))
    have hle := matchingNumber_le_card_div_two (cycleGraph 4)
    rw [Nat.card_fin] at hle
    omega
  refine ⟨db, fun G ↦ by simp [db], ?_⟩
  dsimp only
  rw [graphFeatureTable_objects, graphFeatureTable_numProp]
  refine ⟨holdsOn_conjAlphaMuCubic db, ?_,
    theoFilter_eliminates_conjAlphaMuCubic db (G_reg := cycleGraph 4) (r := 2)
      (by simp [db]) hC4_conn hC4_reg (by decide) (by decide)⟩
  rw [AffineConjecture.isSharpOn_iff, isSharpBoundingOn_iff_exists_eq]
  refine ⟨(AffineConjecture.holdsOn_iff ..).mp (holdsOn_conjAlphaMuPosRegular db),
    cycleGraph 4, ?_, ?_⟩
  · rw [conjAlphaMuPosRegular_def, mem_hypothesisSlice, isConnectedPosRegularBool_eq_true_iff]
    exact ⟨by simp [db], hC4_conn, 2, by decide, hC4_reg⟩
  · simp [conjAlphaMuPosRegular_def, hC4_α, hC4_μ]

/-- Concrete witness on `V = Fin 3 ⊕ Fin 3` ($6$ vertices): on the feature table
`T = graphFeatureTable {K_{3,3}, K_6}`, where $K_{3,3}$ is connected and cubic with
$\alpha(K_{3,3}) = 3 = \mu(K_{3,3})$ and $K_6$ is connected and $5$-regular, **both** Conjecture 2
and Conjecture 3 are valid and sharp on `T`, `(1, 0) ∈ T.lpUpperFeasibleSet .connectedPosRegular
.indep .matching`, and `theoFilter` eliminates Conjecture 2 in favor of Conjecture 3. -/
theorem theoFilter_k33_k6_database :
    ∃ db : Finset (SimpleGraph (Fin 3 ⊕ Fin 3)),
      (∀ G, G ∈ db ↔ G = completeBipartiteGraph (Fin 3) (Fin 3) ∨ G = ⊤) ∧
      let T := graphFeatureTable db
      (conjAlphaMuCubic (Fin 3 ⊕ Fin 3)).IsSharpOn T.objects T.numProp ∧
        (conjAlphaMuPosRegular (Fin 3 ⊕ Fin 3)).IsSharpOn T.objects T.numProp ∧
        (1, 0) ∈ T.lpUpperFeasibleSet .connectedPosRegular .indep .matching ∧
        theoFilter T.objects
          [conjAlphaMuCubic (Fin 3 ⊕ Fin 3), conjAlphaMuPosRegular (Fin 3 ⊕ Fin 3)] =
          [conjAlphaMuPosRegular (Fin 3 ⊕ Fin 3)] := by
  classical
  let K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)
  let db : Finset (SimpleGraph (Fin 3 ⊕ Fin 3)) := {K33, ⊤}
  have hK33_conn : K33.Connected := connected_completeBipartiteGraph_fin (by decide)
  have hK33_reg : K33.IsRegularOfDegree 3 := isRegularOfDegree_completeBipartiteGraph_fin 3
  have hK33_α : K33.indepNum = 3 := indepNum_completeBipartiteGraph_fin (by decide)
  have hK33_μ : K33.matchingNumber = 3 := matchingNumber_completeBipartiteGraph_fin 3
  have hK6_conn : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)).Connected := connected_top
  have hK6_reg : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)).IsRegularOfDegree 5 := fun v ↦ by simp
  refine ⟨db, fun G ↦ by simp [db, K33], ?_⟩
  dsimp only
  rw [graphFeatureTable_objects, graphFeatureTable_numProp]
  refine ⟨?_, ?_, ?_,
    theoFilter_eliminates_conjAlphaMuCubic db (G_reg := ⊤) (r := 5)
      (by simp [db]) hK6_conn hK6_reg (by decide) (by decide)⟩
  · rw [AffineConjecture.isSharpOn_iff, isSharpBoundingOn_iff_exists_eq]
    refine ⟨(AffineConjecture.holdsOn_iff ..).mp (holdsOn_conjAlphaMuCubic db), K33, ?_, ?_⟩
    · rw [conjAlphaMuCubic_def, mem_hypothesisSlice, isConnectedCubicBool_eq_true_iff]
      exact ⟨by simp [db], hK33_conn, hK33_reg⟩
    · simp [conjAlphaMuCubic_def, hK33_α, hK33_μ]
  · rw [AffineConjecture.isSharpOn_iff, isSharpBoundingOn_iff_exists_eq]
    refine ⟨(AffineConjecture.holdsOn_iff ..).mp (holdsOn_conjAlphaMuPosRegular db), K33, ?_, ?_⟩
    · rw [conjAlphaMuPosRegular_def, mem_hypothesisSlice, isConnectedPosRegularBool_eq_true_iff]
      exact ⟨by simp [db], hK33_conn, 3, by decide, hK33_reg⟩
    · simp [conjAlphaMuPosRegular_def, hK33_α, hK33_μ]
  · rw [FeatureTable.mem_lpUpperFeasibleSet]
    intro G hG
    have hhold := holdsOn_conjAlphaMuPosRegular db
    rw [conjAlphaMuPosRegular_def, AffineConjecture.holdsOn_iff, isBoundingOn_upper_iff] at hhold
    have hG' : G ∈ hypothesisSlice db isConnectedPosRegularBool := by
      simpa [FeatureTable.hypothesisSlice_def, db, K33] using hG
    simpa [affineFun_apply] using hhold G hG'

/-- **End-to-end TxGraffiti pipeline witness on `T = graphFeatureTable {K_{3,3}, K_6, K_{1,5}}`**:
demonstrates all three filtering stages (`sortByTouchNumber`, `theoFilter`, `dalmatianStaticFilter`)
operating together on a concrete graph feature table:
- `conjAlphaMuCubic` is eliminated by **Theo** in favor of `conjAlphaMuPosRegular` (since $K_6$ is
  connected $5$-regular and not cubic),
- `conjIndepTotalDomCubic` is eliminated by **Dalmatian-Static** (its touch set $\{K_{3,3}\}$ is
  already covered by `conjAlphaMuPosRegular`), and
- `conjIndepOrderConnected` is retained by **Dalmatian-Static** because the star graph $K_{1,5}$
  provides a novel equality witness ($\alpha(K_{1,5}) = 5 = 6 - 1$) not in $\{K_{3,3}\}$. -/
theorem txGraffitiFilter_k33_k6_star_featureTable :
    let V := Fin 3 ⊕ Fin 3
    let K33 : SimpleGraph V := completeBipartiteGraph (Fin 3) (Fin 3)
    let S6 : SimpleGraph V := starGraph (Sum.inl (0 : Fin 3))
    ∃ db : Finset (SimpleGraph V),
      (∀ G, G ∈ db ↔ G = K33 ∨ G = ⊤ ∨ G = S6) ∧
      let T := graphFeatureTable db
      let cs := [conjAlphaMuCubic V, conjAlphaMuPosRegular V,
        conjIndepTotalDomCubic V, conjIndepOrderConnected V]
      txGraffitiFilter T.objects T.numProp cs =
        [conjAlphaMuPosRegular V, conjIndepOrderConnected V] := by
  classical
  let V := Fin 3 ⊕ Fin 3
  let K33 : SimpleGraph V := completeBipartiteGraph (Fin 3) (Fin 3)
  let S6 : SimpleGraph V := starGraph (Sum.inl (0 : Fin 3))
  let db : Finset (SimpleGraph V) := {K33, ⊤, S6}
  refine ⟨db, fun G ↦ by simp [db, K33, S6], ?_⟩
  have hK33_conn : K33.Connected := connected_completeBipartiteGraph_fin (by decide)
  have hK33_reg : K33.IsRegularOfDegree 3 := isRegularOfDegree_completeBipartiteGraph_fin 3
  have hK33_α : K33.indepNum = 3 := indepNum_completeBipartiteGraph_fin (by decide)
  have hK33_μ : K33.matchingNumber = 3 := matchingNumber_completeBipartiteGraph_fin 3
  have hK33_γt : K33.totalDominationNumber = 2 :=
    totalDominationNumber_completeBipartiteGraph_fin (by decide)
  have hK6_conn : (⊤ : SimpleGraph V).Connected := connected_top
  have hK6_reg : (⊤ : SimpleGraph V).IsRegularOfDegree 5 := fun v ↦ by
    change (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)).degree v = 5
    simp
  have hK6_α : (⊤ : SimpleGraph V).indepNum = 1 := by
    refine le_antisymm ?_ (one_le_indepNum_of_connected hK6_conn)
    obtain ⟨s, hs⟩ := (⊤ : SimpleGraph V).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    refine Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hne
      exact hs.isIndepSet ha hb hne hne
  have hK6_μ : (⊤ : SimpleGraph V).matchingNumber = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := matchingNumber_le_card_div_two (⊤ : SimpleGraph V)
      rw [Nat.card_eq_fintype_card] at hle
      have hcardV : Fintype.card V = 6 := by simp [V]
      omega
    · exact (matchingNumber_completeBipartiteGraph_fin 3).symm.trans_le
        (matchingNumber_mono le_top)
  have hS6_conn : S6.Connected := connected_starGraph (Sum.inl (0 : Fin 3))
  have hS6_α : S6.indepNum = 5 := by
    simpa [S6, V] using indepNum_starGraph (V := V) (Sum.inl (0 : Fin 3))
  have hS6_not_reg : ∀ r > 0, ¬ S6.IsRegularOfDegree r := by
    intro r _ hreg
    have h0 : S6.degree (Sum.inl (0 : Fin 3)) = 5 := by
      have hN : S6.neighborFinset (Sum.inl (0 : Fin 3)) =
          Finset.univ.erase (Sum.inl (0 : Fin 3)) := by
        ext x
        simp [S6, starGraph_adj, eq_comm]
      rw [← card_neighborFinset_eq_degree, hN, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      simp [V]
    have h1 : S6.degree (Sum.inr (0 : Fin 3)) = 1 := by
      have hN : S6.neighborFinset (Sum.inr (0 : Fin 3)) = {Sum.inl (0 : Fin 3)} := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_singleton, S6, starGraph_adj]
        constructor
        · rintro ⟨_, h1 | h2⟩
          · exact absurd h1 (by simp)
          · exact h2
        · rintro rfl
          exact ⟨by simp, Or.inr rfl⟩
      rw [← card_neighborFinset_eq_degree, hN, Finset.card_singleton]
    have := (hreg (Sum.inl (0 : Fin 3))).trans (hreg (Sum.inr (0 : Fin 3))).symm
    omega
  have hS6_not_cubic : ¬ S6.IsRegularOfDegree 3 := hS6_not_reg 3 (by decide)
  have hK6_not_cubic : ¬ (⊤ : SimpleGraph V).IsRegularOfDegree 3 := fun h ↦ by
    have := (h (Sum.inl (0 : Fin 3))).symm.trans (hK6_reg (Sum.inl (0 : Fin 3)))
    omega
  have hS6_ne_K33 : S6 ≠ K33 := fun h ↦ by
    have := congrArg SimpleGraph.indepNum h
    omega
  have htouch_cubic : (conjAlphaMuCubic V).touchObjects db evalGraphInvariant = {K33} := by
    ext G
    rw [AffineConjecture.mem_touchObjects, AffineConjecture.hypothesisObjects_def,
      conjAlphaMuCubic_def, mem_hypothesisSlice, isConnectedCubicBool_eq_true_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hmem, _, hcub⟩, _⟩
      simp only [db, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · rfl
      · exact False.elim (hK6_not_cubic (by intro v; convert hcub v))
      · exact False.elim (hS6_not_cubic (by intro v; convert hcub v))
    · rintro rfl
      exact ⟨⟨by simp [db], hK33_conn, by intro v; convert hK33_reg v⟩, by simp [hK33_α, hK33_μ]⟩
  have htouch_reg : (conjAlphaMuPosRegular V).touchObjects db evalGraphInvariant = {K33} := by
    ext G
    rw [AffineConjecture.mem_touchObjects, AffineConjecture.hypothesisObjects_def,
      conjAlphaMuPosRegular_def, mem_hypothesisSlice, isConnectedPosRegularBool_eq_true_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hmem, _, r, hr, hreg⟩, heq⟩
      simp only [db, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · rfl
      · simp [hK6_α, hK6_μ] at heq
      · exact False.elim (hS6_not_reg r hr (by intro v; convert hreg v))
    · rintro rfl
      exact ⟨⟨by simp [db], hK33_conn, 3, by decide, by intro v; convert hK33_reg v⟩,
        by simp [hK33_α, hK33_μ]⟩
  have htouch_td : (conjIndepTotalDomCubic V).touchObjects db evalGraphInvariant = {K33} := by
    ext G
    rw [AffineConjecture.mem_touchObjects, AffineConjecture.hypothesisObjects_def,
      conjIndepTotalDomCubic_def, mem_hypothesisSlice, isConnectedCubicBool_eq_true_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hmem, _, hcub⟩, _⟩
      simp only [db, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · rfl
      · exact False.elim (hK6_not_cubic (by intro v; convert hcub v))
      · exact False.elim (hS6_not_cubic (by intro v; convert hcub v))
    · rintro rfl
      refine ⟨⟨by simp [db], hK33_conn, by intro v; convert hK33_reg v⟩, ?_⟩
      simp [hK33_α, hK33_γt]
  have htouch_ord : (conjIndepOrderConnected V).touchObjects db evalGraphInvariant = {S6} := by
    ext G
    rw [AffineConjecture.mem_touchObjects, AffineConjecture.hypothesisObjects_def,
      conjIndepOrderConnected_def, mem_hypothesisSlice, isConnectedBool_eq_true_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hmem, _⟩, heq⟩
      simp only [db, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · simp [hK33_α, V] at heq; norm_num at heq
      · simp [hK6_α, V] at heq; norm_num at heq
      · rfl
    · rintro rfl
      refine ⟨⟨by simp [db], hS6_conn⟩, ?_⟩
      simp [hS6_α, V]
      norm_num
  have hcnt1 : (conjAlphaMuCubic V).touchCount db evalGraphInvariant = 1 := by
    rw [AffineConjecture.touchCount_def, htouch_cubic, Finset.card_singleton]
  have hcnt2 : (conjAlphaMuPosRegular V).touchCount db evalGraphInvariant = 1 := by
    rw [AffineConjecture.touchCount_def, htouch_reg, Finset.card_singleton]
  have hcnt3 : (conjIndepTotalDomCubic V).touchCount db evalGraphInvariant = 1 := by
    rw [AffineConjecture.touchCount_def, htouch_td, Finset.card_singleton]
  have hcnt4 : (conjIndepOrderConnected V).touchCount db evalGraphInvariant = 1 := by
    rw [AffineConjecture.touchCount_def, htouch_ord, Finset.card_singleton]
  let cs := [conjAlphaMuCubic V, conjAlphaMuPosRegular V,
    conjIndepTotalDomCubic V, conjIndepOrderConnected V]
  have hsort : sortByTouchNumber db evalGraphInvariant cs = cs := by
    rw [sortByTouchNumber_def]
    refine List.mergeSort_of_pairwise ?_
    simp [cs, hcnt1, hcnt2, hcnt3, hcnt4]
  have hssub : (conjAlphaMuCubic V).hypothesisObjects db ⊂
      (conjAlphaMuPosRegular V).hypothesisObjects db := by
    refine (Finset.ssubset_iff_of_subset (hypothesisObjects_conjAlphaMuCubic_subset db)).mpr
      ⟨⊤, ?_, ?_⟩
    · rw [AffineConjecture.hypothesisObjects_def, conjAlphaMuPosRegular_def, mem_hypothesisSlice,
        isConnectedPosRegularBool_eq_true_iff]
      exact ⟨by simp [db], hK6_conn, 5, by decide, hK6_reg⟩
    · rw [AffineConjecture.hypothesisObjects_def, conjAlphaMuCubic_def, mem_hypothesisSlice,
        isConnectedCubicBool_eq_true_iff]
      rintro ⟨_, _, hcub⟩
      exact hK6_not_cubic hcub
  have hsub_c1 : IsTheoSubsumed db cs (conjAlphaMuCubic V) :=
    (isTheoSubsumed_iff ..).mpr
      ⟨conjAlphaMuPosRegular V, by simp [cs], (ineqRelation_conjAlphaMuCubic_eq V).symm, hssub⟩
  have hne_td_reg : (conjIndepTotalDomCubic V).ineqRelation ≠
      (conjAlphaMuPosRegular V).ineqRelation := by
    simp [conjIndepTotalDomCubic_def, conjAlphaMuPosRegular_def]
  have hne_ord_reg : (conjIndepOrderConnected V).ineqRelation ≠
      (conjAlphaMuPosRegular V).ineqRelation := by
    simp [conjIndepOrderConnected_def, conjAlphaMuPosRegular_def]
  have hne_td_ord : (conjIndepTotalDomCubic V).ineqRelation ≠
      (conjIndepOrderConnected V).ineqRelation := by
    simp [conjIndepTotalDomCubic_def, conjIndepOrderConnected_def]
  have hnotsub_c2 : ¬ IsTheoSubsumed db cs (conjAlphaMuPosRegular V) := by
    intro hsub
    obtain ⟨c', hc', hineq, hssub'⟩ := (isTheoSubsumed_iff ..).mp hsub
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl
    · exact not_lt_of_ge (hypothesisObjects_conjAlphaMuCubic_subset db) hssub'
    · exact ssubset_irrefl _ hssub'
    · exact hne_td_reg hineq
    · exact hne_ord_reg hineq
  have hnotsub_c3 : ¬ IsTheoSubsumed db cs (conjIndepTotalDomCubic V) := by
    intro hsub
    obtain ⟨c', hc', hineq, hssub'⟩ := (isTheoSubsumed_iff ..).mp hsub
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl
    · exact hne_td_reg (hineq.symm.trans (ineqRelation_conjAlphaMuCubic_eq V))
    · exact hne_td_reg hineq.symm
    · exact ssubset_irrefl _ hssub'
    · exact hne_td_ord hineq.symm
  have hnotsub_c4 : ¬ IsTheoSubsumed db cs (conjIndepOrderConnected V) := by
    intro hsub
    obtain ⟨c', hc', hineq, hssub'⟩ := (isTheoSubsumed_iff ..).mp hsub
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl
    · exact hne_ord_reg (hineq.symm.trans (ineqRelation_conjAlphaMuCubic_eq V))
    · exact hne_ord_reg hineq.symm
    · exact hne_td_ord hineq
    · exact ssubset_irrefl _ hssub'
  have htheo : theoFilter db cs =
      [conjAlphaMuPosRegular V, conjIndepTotalDomCubic V, conjIndepOrderConnected V] := by
    rw [theoFilter_def]
    simp [cs, hsub_c1, hnotsub_c2, hnotsub_c3, hnotsub_c4]
  dsimp only
  rw [graphFeatureTable_objects, graphFeatureTable_numProp, txGraffitiFilter_def]
  change dalmatianStaticFilter db evalGraphInvariant
    (theoFilter db (sortByTouchNumber db evalGraphInvariant cs)) =
    [conjAlphaMuPosRegular V, conjIndepOrderConnected V]
  have hnot_sub : ¬ (({S6} : Finset (SimpleGraph V)) ⊆ {K33}) := by
    intro h
    exact hS6_ne_K33 (Finset.mem_singleton.mp (h (Finset.mem_singleton_self S6)))
  rw [hsort, htheo]
  simp [htouch_reg, htouch_td, htouch_ord, hnot_sub]

end ConcreteWitnesses

end Papers.arxiv_2407_02731
