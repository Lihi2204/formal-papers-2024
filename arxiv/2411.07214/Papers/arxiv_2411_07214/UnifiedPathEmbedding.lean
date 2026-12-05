module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.UnifiedPathDefs

/-!
# Associated-Graph Vertex Embedding of a Unified Path (Section 7)

Defines the index sets and explicit vertex map `pathToSet P` embedding the disjoint union
$P_{n+1} \sqcup t K_2 \sqcup t' P_3$ into `unifiedIndex H` for any `P : UnifiedPath H`, and
proves injectivity `pathToSet_injective`.

All results are proved in Lean with standard axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 7 (`\label{sec7}`,
  lines 688--725): proof of Theorem 7.2.

## Formalization Notes

None for the vertex embedding and injectivity; see `UnifiedPathSpectrum.lean` for Section 7
Theorem 7.2 and Corollary 7.2 notes.
-/

public section

open scoped Finset

namespace Papers.arxiv_2411_07214

/-! ### 1. Component Index Types and Canonical Representatives -/

section PathEmbeddingDefs

variable {V E : Type*} {H : MultiHypergraph V E}

/-- Complementary mixed pairs across consecutive parts `S_i` and `S_{i+1}` of a unified path. -/
abbrev pathK2Pairs (P : UnifiedPath H) (i : Fin P.n) : Type _ :=
  {Q : Finset (Finset V) // Q ∈ mixedComplPairs (P.parts i.castSucc) (P.parts i.succ)}

/-- Proper nonempty subsets of the initial part `S₀`. -/
abbrev pathEnd0Parts (P : UnifiedPath H) : Type _ :=
  {T : Finset V // T ∈ properNonemptySubsets (P.parts 0)}

/-- Proper nonempty subsets of the terminal part `Sₙ`. -/
abbrev pathEndNParts (P : UnifiedPath H) : Type _ :=
  {T : Finset V // T ∈ properNonemptySubsets (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩)}

/-- Proper nonempty subsets of an interior part `S_{i+1}` (`0 ≤ i < n - 1`). -/
abbrev pathP3Parts (P : UnifiedPath H) (i : Fin (P.n - 1)) : Type _ :=
  {T : Finset V // T ∈ properNonemptySubsets (P.parts ⟨i.val + 1, by omega⟩)}

/-- Combined index type for all $K_2$ components (interior mixed pairs and endpoint subsets). -/
abbrev PathK2Idx (P : UnifiedPath H) : Type _ :=
  ((Σ i : Fin P.n, pathK2Pairs P i) ⊕ pathEnd0Parts P) ⊕ pathEndNParts P

/-- Cardinality of `PathK2Idx P` equals `pathK2Count P`. -/
lemma card_pathK2Idx (P : UnifiedPath H) :
    Fintype.card (PathK2Idx P) = pathK2Count P := by
  classical
  simp [PathK2Idx, pathK2Pairs, pathEnd0Parts, pathEndNParts, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_coe, pathK2Count_def, pathInteriorK2Count_def,
    card_properNonemptySubsets (P.parts_nonempty 0),
    card_properNonemptySubsets (P.parts_nonempty ⟨P.n, Nat.lt_succ_self P.n⟩)]

/-- Cardinality of `Σ i : Fin (P.n - 1), pathP3Parts P i` equals `pathP3Count P`. -/
lemma card_pathP3Idx (P : UnifiedPath H) :
    Fintype.card (Σ i : Fin (P.n - 1), pathP3Parts P i) = pathP3Count P := by
  classical
  simp [pathP3Parts, Fintype.card_sigma, Fintype.card_coe, pathP3Count_def]

/-- Canonical choice `b ∈ Fin 2` from an unordered complementary mixed pair `Q` on edge `i`. -/
noncomputable def pathK2Rep (P : UnifiedPath H) (i : Fin P.n) (Q : pathK2Pairs P i)
    (b : Fin 2) : Finset V :=
  mixedComplRep (P.parts_nonempty i.castSucc) Q b

/-- Definitional expansion of `pathK2Rep`. -/
lemma pathK2Rep_def (P : UnifiedPath H) (i : Fin P.n) (Q : pathK2Pairs P i) (b : Fin 2) :
    pathK2Rep P i Q b = mixedComplRep (P.parts_nonempty i.castSucc) Q b := by rfl

/-- Complement relation `pathK2Rep P i Q 1 = H.inc (P.edges i) \ pathK2Rep P i Q 0`. -/
lemma pathK2Rep_one [DecidableEq V] (P : UnifiedPath H) (i : Fin P.n) (Q : pathK2Pairs P i) :
    pathK2Rep P i Q 1 = H.inc (P.edges i) \ pathK2Rep P i Q 0 := by
  rw [pathK2Rep_def, pathK2Rep_def, mixedComplRep_one, pathInc P i]

/-- Full structural properties of `(pathK2Rep P i Q 0, pathK2Rep P i Q 1)`. -/
lemma pathK2Rep_props [DecidableEq V] (P : UnifiedPath H) (i : Fin P.n)
    (Q : pathK2Pairs P i) :
    let X := pathK2Rep P i Q 0
    let Y := pathK2Rep P i Q 1
    X ∈ Q.1 ∧ Y ∈ Q.1 ∧ Disjoint X Y ∧ X ∪ Y = H.inc (P.edges i) ∧
      (X ∩ P.parts i.castSucc).Nonempty ∧ (X ∩ P.parts i.castSucc) ⊂ P.parts i.castSucc ∧
      (X ∩ P.parts i.succ).Nonempty ∧ (X ∩ P.parts i.succ) ⊂ P.parts i.succ ∧
      (Y ∩ P.parts i.castSucc).Nonempty ∧ (Y ∩ P.parts i.castSucc) ⊂ P.parts i.castSucc ∧
      (Y ∩ P.parts i.succ).Nonempty ∧ (Y ∩ P.parts i.succ) ⊂ P.parts i.succ ∧
      Classical.choose (P.parts_nonempty i.castSucc) ∈ X ∧
      Classical.choose (P.parts_nonempty i.castSucc) ∉ Y := by
  have hne : i.castSucc ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  simpa [pathK2Rep_def, pathInc P i] using
    mixedComplRep_props (P.parts_nonempty i.castSucc) (P.parts_pairwise_disjoint hne) Q

end PathEmbeddingDefs

/-! ### 2. Explicit Embedding `pathToSet` and Injectivity -/

section PathToSetInjective

variable {V E : Type*} {H : MultiHypergraph V E}

/-- Explicit embedding of `(Fin (P.n + 1) ⊕ PathK2Idx P × Fin 2) ⊕ (Σ i, pathP3Parts P i) × Fin 3`
into `unifiedIndex H`. -/
noncomputable def pathToSet (P : UnifiedPath H) :
    (Fin (P.n + 1) ⊕ PathK2Idx P × Fin 2) ⊕
        (Σ i : Fin (P.n - 1), pathP3Parts P i) × Fin 3 →
      unifiedIndex H
  | .inl (.inl j) => pathPartIdx P j
  | .inl (.inr (.inl (.inl ⟨i, Q⟩), b)) =>
      ⟨pathK2Rep P i Q b, by
        classical
        have hp := pathK2Rep_props P i Q
        have hsub : pathK2Rep P i Q b ⊂ H.inc (P.edges i) := by
          fin_cases b
          · refine Finset.ssubset_iff_subset_ne.mpr
              ⟨hp.2.2.2.1 ▸ Finset.subset_union_left, fun h ↦ ?_⟩
            obtain ⟨x, hx⟩ := hp.2.2.2.2.2.2.2.2.1
            exact Finset.disjoint_left.mp hp.2.2.1
              (h ▸ hp.2.2.2.1 ▸ Finset.subset_union_right (Finset.inter_subset_left hx))
              (Finset.inter_subset_left hx)
          · refine Finset.ssubset_iff_subset_ne.mpr
              ⟨hp.2.2.2.1 ▸ Finset.subset_union_right, fun h ↦ ?_⟩
            obtain ⟨x, hx⟩ := hp.2.2.2.2.1
            exact Finset.disjoint_left.mp hp.2.2.1 (Finset.inter_subset_left hx)
              (h ▸ hp.2.2.2.1 ▸ Finset.subset_union_left (Finset.inter_subset_left hx))
        have hne : (pathK2Rep P i Q b).Nonempty := by
          fin_cases b
          · exact hp.2.2.2.2.1.mono Finset.inter_subset_left
          · exact hp.2.2.2.2.2.2.2.2.1.mono Finset.inter_subset_left
        exact mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges i, P.edges_mem i, hne, hsub⟩)⟩
  | .inl (.inr (.inl (.inr T), b)) =>
      let _ := Classical.decEq V
      have hn := P.two_le_n
      let e₀ : Fin P.n := ⟨0, by omega⟩
      have hinc : H.inc (P.edges e₀) = P.parts 0 ∪ P.parts ⟨1, by omega⟩ := by
        rw [pathInc P e₀]; rfl
      have hT := mem_properNonemptySubsets_iff.mp T.2
      match b with
      | 0 => ⟨T.1, mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges e₀, P.edges_mem e₀, hT.1,
          Finset.ssubset_of_ssubset_of_subset hT.2 (hinc ▸ Finset.subset_union_left)⟩)⟩
      | 1 => ⟨(P.parts 0 \ T.1) ∪ P.parts ⟨1, by omega⟩, by
          have hne : ((P.parts 0 \ T.1) ∪ P.parts ⟨1, by omega⟩).Nonempty :=
            (P.parts_nonempty ⟨1, by omega⟩).mono Finset.subset_union_right
          have hd : (0 : Fin (P.n + 1)) ≠ ⟨1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          have hsub : (P.parts 0 \ T.1) ∪ P.parts ⟨1, by omega⟩ ⊂ H.inc (P.edges e₀) := by
            rw [hinc]; refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.union_subset_union_left Finset.sdiff_subset, fun heq ↦ ?_⟩
            obtain ⟨x, hx⟩ := hT.1
            rcases Finset.mem_union.mp (heq ▸ Finset.subset_union_left (hT.2.subset hx)) with
              hx1 | hx2
            · exact (Finset.mem_sdiff.mp hx1).2 hx
            · exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hd) (hT.2.subset hx) hx2
          exact mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges e₀, P.edges_mem e₀, hne, hsub⟩)⟩
  | .inl (.inr (.inr T, b)) =>
      let _ := Classical.decEq V
      have hn := P.two_le_n
      let en : Fin P.n := ⟨P.n - 1, by omega⟩
      have hcast : en.castSucc = ⟨P.n - 1, by omega⟩ := rfl
      have hsucc : en.succ = ⟨P.n, Nat.lt_succ_self P.n⟩ := Fin.ext (by simp [en]; omega)
      have hinc : H.inc (P.edges en) =
          P.parts ⟨P.n - 1, by omega⟩ ∪ P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ := by
        rw [pathInc P en, hcast, hsucc]
      have hT := mem_properNonemptySubsets_iff.mp T.2
      match b with
      | 0 => ⟨T.1, mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges en, P.edges_mem en, hT.1,
          Finset.ssubset_of_ssubset_of_subset hT.2 (hinc ▸ Finset.subset_union_right)⟩)⟩
      | 1 => ⟨P.parts ⟨P.n - 1, by omega⟩ ∪ (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ T.1), by
          have hne : (P.parts ⟨P.n - 1, by omega⟩ ∪
              (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ T.1)).Nonempty :=
            (P.parts_nonempty ⟨P.n - 1, by omega⟩).mono Finset.subset_union_left
          have hd : (⟨P.n - 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨P.n, Nat.lt_succ_self P.n⟩ :=
            fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          have hsub : P.parts ⟨P.n - 1, by omega⟩ ∪
              (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ T.1) ⊂ H.inc (P.edges en) := by
            rw [hinc]; refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.union_subset_union_right Finset.sdiff_subset, fun heq ↦ ?_⟩
            obtain ⟨x, hx⟩ := hT.1
            rcases Finset.mem_union.mp (heq ▸ Finset.subset_union_right (hT.2.subset hx)) with
              hx1 | hx2
            · exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hd) hx1 (hT.2.subset hx)
            · exact (Finset.mem_sdiff.mp hx2).2 hx
          exact mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges en, P.edges_mem en, hne, hsub⟩)⟩
  | .inr (⟨i, T⟩, b) =>
      let _ := Classical.decEq V
      have hn := P.two_le_n
      let ep : Fin P.n := ⟨i.val, by omega⟩
      let en : Fin P.n := ⟨i.val + 1, by omega⟩
      have hincp : H.inc (P.edges ep) =
          P.parts ⟨i.val, by omega⟩ ∪ P.parts ⟨i.val + 1, by omega⟩ := by
        rw [pathInc P ep]; rfl
      have hincn : H.inc (P.edges en) =
          P.parts ⟨i.val + 1, by omega⟩ ∪ P.parts ⟨i.val + 2, by omega⟩ := by
        rw [pathInc P en]; rfl
      have hT := mem_properNonemptySubsets_iff.mp T.2
      match b with
      | 0 => ⟨P.parts ⟨i.val, by omega⟩ ∪ (P.parts ⟨i.val + 1, by omega⟩ \ T.1), by
          have hne : (P.parts ⟨i.val, by omega⟩ ∪
              (P.parts ⟨i.val + 1, by omega⟩ \ T.1)).Nonempty :=
            (P.parts_nonempty _).mono Finset.subset_union_left
          have hd : (⟨i.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i.val + 1, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; simp at this
          have hsub : P.parts ⟨i.val, by omega⟩ ∪
              (P.parts ⟨i.val + 1, by omega⟩ \ T.1) ⊂ H.inc (P.edges ep) := by
            rw [hincp]; refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.union_subset_union_right Finset.sdiff_subset, fun heq ↦ ?_⟩
            obtain ⟨x, hx⟩ := hT.1
            rcases Finset.mem_union.mp (heq ▸ Finset.subset_union_right (hT.2.subset hx)) with
              hx1 | hx2
            · exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hd) hx1 (hT.2.subset hx)
            · exact (Finset.mem_sdiff.mp hx2).2 hx
          exact mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges ep, P.edges_mem ep, hne, hsub⟩)⟩
      | 1 => ⟨T.1, mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges ep, P.edges_mem ep, hT.1,
          Finset.ssubset_of_ssubset_of_subset hT.2 (hincp ▸ Finset.subset_union_right)⟩)⟩
      | 2 => ⟨(P.parts ⟨i.val + 1, by omega⟩ \ T.1) ∪ P.parts ⟨i.val + 2, by omega⟩, by
          have hne : ((P.parts ⟨i.val + 1, by omega⟩ \ T.1) ∪
              P.parts ⟨i.val + 2, by omega⟩).Nonempty :=
            (P.parts_nonempty _).mono Finset.subset_union_right
          have hd : (⟨i.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i.val + 2, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; simp at this
          have hsub : (P.parts ⟨i.val + 1, by omega⟩ \ T.1) ∪
              P.parts ⟨i.val + 2, by omega⟩ ⊂ H.inc (P.edges en) := by
            rw [hincn]; refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.union_subset_union_left Finset.sdiff_subset, fun heq ↦ ?_⟩
            obtain ⟨x, hx⟩ := hT.1
            rcases Finset.mem_union.mp (heq ▸ Finset.subset_union_left (hT.2.subset hx)) with
              hx1 | hx2
            · exact (Finset.mem_sdiff.mp hx1).2 hx
            · exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hd) (hT.2.subset hx) hx2
          exact mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges en, P.edges_mem en, hne, hsub⟩)⟩

/-- Value of `pathToSet` on a path vertex part `.inl (.inl j)`. -/
@[simp]
lemma pathToSet_part (P : UnifiedPath H) (j : Fin (P.n + 1)) :
    pathToSet P (.inl (.inl j)) = pathPartIdx P j := by rfl

/-- Underlying vertex set of `pathToSet` on an interior `K_2` pair vertex. -/
@[simp]
lemma pathToSet_k2_val (P : UnifiedPath H) (i : Fin P.n) (Q : pathK2Pairs P i) (b : Fin 2) :
    (pathToSet P (.inl (.inr (.inl (.inl ⟨i, Q⟩), b)))).1 = pathK2Rep P i Q b := by rfl

/-- Underlying vertex set of `pathToSet` on an initial-part `K_2` vertex (`b = 0`). -/
@[simp]
lemma pathToSet_end0_zero_val (P : UnifiedPath H) (T : pathEnd0Parts P) :
    (pathToSet P (.inl (.inr (.inl (.inr T), 0)))).1 = T.1 := by rfl

/-- Underlying vertex set of `pathToSet` on an initial-part `K_2` vertex (`b = 1`). -/
@[simp]
lemma pathToSet_end0_one_val [DecidableEq V] (P : UnifiedPath H) (T : pathEnd0Parts P) :
    (pathToSet P (.inl (.inr (.inl (.inr T), 1)))).1 =
      (P.parts 0 \ T.1) ∪ P.parts ⟨1, by have := P.two_le_n; omega⟩ := by
  dsimp [pathToSet]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]

/-- Underlying vertex set of `pathToSet` on a terminal-part `K_2` vertex (`b = 0`). -/
@[simp]
lemma pathToSet_endN_zero_val (P : UnifiedPath H) (T : pathEndNParts P) :
    (pathToSet P (.inl (.inr (.inr T, 0)))).1 = T.1 := by rfl

/-- Underlying vertex set of `pathToSet` on a terminal-part `K_2` vertex (`b = 1`). -/
@[simp]
lemma pathToSet_endN_one_val [DecidableEq V] (P : UnifiedPath H) (T : pathEndNParts P) :
    (pathToSet P (.inl (.inr (.inr T, 1)))).1 =
      P.parts ⟨P.n - 1, by have := P.two_le_n; omega⟩ ∪
        (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ T.1) := by
  dsimp [pathToSet]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]

/-- Underlying vertex set of `pathToSet` on an interior `P_3` vertex (`b = 0`). -/
@[simp]
lemma pathToSet_p3_zero_val [DecidableEq V] (P : UnifiedPath H) (i : Fin (P.n - 1))
    (T : pathP3Parts P i) :
    (pathToSet P (.inr (⟨i, T⟩, 0))).1 =
      P.parts ⟨i.val, by have := P.two_le_n; omega⟩ ∪
        (P.parts ⟨i.val + 1, by have := P.two_le_n; omega⟩ \ T.1) := by
  dsimp [pathToSet]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]

/-- Underlying vertex set of `pathToSet` on an interior `P_3` vertex (`b = 1`). -/
@[simp]
lemma pathToSet_p3_one_val (P : UnifiedPath H) (i : Fin (P.n - 1)) (T : pathP3Parts P i) :
    (pathToSet P (.inr (⟨i, T⟩, 1))).1 = T.1 := by rfl

/-- Underlying vertex set of `pathToSet` on an interior `P_3` vertex (`b = 2`). -/
@[simp]
lemma pathToSet_p3_two_val [DecidableEq V] (P : UnifiedPath H) (i : Fin (P.n - 1))
    (T : pathP3Parts P i) :
    (pathToSet P (.inr (⟨i, T⟩, 2))).1 =
      (P.parts ⟨i.val + 1, by have := P.two_le_n; omega⟩ \ T.1) ∪
        P.parts ⟨i.val + 2, by have := P.two_le_n; omega⟩ := by
  dsimp [pathToSet]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]

private noncomputable def pathHitParts (P : UnifiedPath H) [DecidableEq V] (X : Finset V) :
    Finset (Fin (P.n + 1)) :=
  let _ := Classical.decPred fun k : Fin (P.n + 1) ↦ (X ∩ P.parts k).Nonempty
  Finset.univ.filter fun k : Fin (P.n + 1) ↦ (X ∩ P.parts k).Nonempty

private lemma mem_pathHitParts (P : UnifiedPath H) [DecidableEq V] {X : Finset V}
    {k : Fin (P.n + 1)} : k ∈ pathHitParts P X ↔ (X ∩ P.parts k).Nonempty := by
  simp [pathHitParts]

private noncomputable def pathFullParts (P : UnifiedPath H) (X : Finset V) :
    Finset (Fin (P.n + 1)) :=
  let _ := Classical.decPred fun k : Fin (P.n + 1) ↦ P.parts k ⊆ X
  Finset.univ.filter fun k : Fin (P.n + 1) ↦ P.parts k ⊆ X

private lemma mem_pathFullParts (P : UnifiedPath H) {X : Finset V}
    {k : Fin (P.n + 1)} : k ∈ pathFullParts P X ↔ P.parts k ⊆ X := by
  simp [pathFullParts]

private lemma fin2_eq_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma fin3_eq_cases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp

private lemma pathHitFull_spec (P : UnifiedPath H) [DecidableEq V] (u) :
    pathHitParts P (pathToSet P u).1 = (match u with
      | .inl (.inl j) => {j}
      | .inl (.inr (.inl (.inl ⟨i, _⟩), _)) => {i.castSucc, i.succ}
      | .inl (.inr (.inl (.inr _), 0)) => {0}
      | .inl (.inr (.inl (.inr _), 1)) => {0, ⟨1, by have := P.two_le_n; omega⟩}
      | .inl (.inr (.inr _, 0)) => {⟨P.n, Nat.lt_succ_self P.n⟩}
      | .inl (.inr (.inr _, 1)) =>
          {⟨P.n - 1, by have := P.two_le_n; omega⟩, ⟨P.n, Nat.lt_succ_self P.n⟩}
      | .inr (⟨i, _⟩, 0) =>
          {⟨i.val, by have := P.two_le_n; omega⟩, ⟨i.val + 1, by have := P.two_le_n; omega⟩}
      | .inr (⟨i, _⟩, 1) => {⟨i.val + 1, by have := P.two_le_n; omega⟩}
      | .inr (⟨i, _⟩, 2) =>
          {⟨i.val + 1, by have := P.two_le_n; omega⟩,
            ⟨i.val + 2, by have := P.two_le_n; omega⟩}) ∧
    pathFullParts P (pathToSet P u).1 = (match u with
      | .inl (.inl j) => {j}
      | .inl (.inr (.inl (.inl _), _)) => ∅
      | .inl (.inr (.inl (.inr _), 0)) => ∅
      | .inl (.inr (.inl (.inr _), 1)) => {⟨1, by have := P.two_le_n; omega⟩}
      | .inl (.inr (.inr _, 0)) => ∅
      | .inl (.inr (.inr _, 1)) => {⟨P.n - 1, by have := P.two_le_n; omega⟩}
      | .inr (⟨i, _⟩, 0) => {⟨i.val, by have := P.two_le_n; omega⟩}
      | .inr (⟨_, _⟩, 1) => ∅
      | .inr (⟨i, _⟩, 2) => {⟨i.val + 2, by have := P.two_le_n; omega⟩}) := by
  have hn := P.two_le_n
  have hhit1 : ∀ {A : Finset V} {j : Fin (P.n + 1)}, A.Nonempty → A ⊆ P.parts j →
      pathHitParts P A = {j} := fun hAne hAj ↦ by
    ext k; rw [mem_pathHitParts, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ ↦ by_contra fun hne ↦ Finset.disjoint_left.mp
      (P.parts_pairwise_disjoint hne) (Finset.mem_inter.mp hx).2
      (hAj (Finset.mem_inter.mp hx).1), fun hk ↦ hk ▸ hAne.mono fun x hx ↦
        Finset.mem_inter.mpr ⟨hx, hAj hx⟩⟩
  have hhit2 : ∀ {A B : Finset V} {a b : Fin (P.n + 1)}, A.Nonempty → B.Nonempty →
      A ⊆ P.parts a → B ⊆ P.parts b → pathHitParts P (A ∪ B) = {a, b} :=
    fun hAne hBne hAa hBb ↦ by
      ext k; rw [mem_pathHitParts, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).1 with hxa | hxb
        · left; by_contra hne
          exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne)
            (Finset.mem_inter.mp hx).2 (hAa hxa)
        · right; by_contra hne
          exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne)
            (Finset.mem_inter.mp hx).2 (hBb hxb)
      · rintro (rfl | rfl)
        · obtain ⟨x, hx⟩ := hAne
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hAa hx⟩⟩
        · obtain ⟨x, hx⟩ := hBne
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, hBb hx⟩⟩
  have hfull_empty : ∀ {X : Finset V}, (∀ k : Fin (P.n + 1), ¬ P.parts k ⊆ X) →
      pathFullParts P X = ∅ := fun h ↦ by ext k; rw [mem_pathFullParts]; simpa using h k
  have hfull_part_sub : ∀ {A : Finset V} {j : Fin (P.n + 1)}, A ⊂ P.parts j →
      pathFullParts P A = ∅ := fun {A j} hsub ↦ hfull_empty fun k hk ↦ by
    obtain ⟨x, hx⟩ := P.parts_nonempty k
    have hkj : k = j := by_contra fun hne ↦
      Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne) hx (hsub.subset (hk hx))
    exact hsub.not_subset (hkj ▸ hk)
  have hfull_union : ∀ {a b : Fin (P.n + 1)} {B : Finset V}, a ≠ b → B ⊆ P.parts b →
      ¬ P.parts b ⊆ B → pathFullParts P (P.parts a ∪ B) = {a} := by
    intro a b B hab hBb hnot; ext k; rw [mem_pathFullParts, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ Finset.subset_union_left⟩
    rcases path_subset_parts_union_imp P (P.parts_nonempty k) le_rfl
        (hk.trans (Finset.union_subset_union_right hBb)) with rfl | rfl
    · rfl
    · exfalso; apply hnot; intro x hx
      rcases Finset.mem_union.mp (hk hx) with h1 | h2
      · exact (Finset.disjoint_left.mp (P.parts_pairwise_disjoint hab) h1 hx).elim
      · exact h2
  rcases u with (j | ⟨(⟨i, Q⟩ | T) | T, b⟩) | ⟨⟨i, T⟩, b⟩
  · simp only [pathToSet_part, pathPartIdx_coe]
    refine ⟨hhit1 (P.parts_nonempty j) le_rfl, ?_⟩
    ext k; rw [mem_pathFullParts, Finset.mem_singleton]
    exact ⟨fun hsub ↦ by_contra fun hne ↦ by
      obtain ⟨x, hx⟩ := P.parts_nonempty k
      exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne) hx (hsub hx),
      fun hk ↦ hk ▸ le_rfl⟩
  · have hp := pathK2Rep_props P i Q
    have hsub : pathK2Rep P i Q b ⊆ P.parts i.castSucc ∪ P.parts i.succ := by
      rw [← pathInc P i]; fin_cases b
      · exact hp.2.2.2.1 ▸ Finset.subset_union_left
      · exact hp.2.2.2.1 ▸ Finset.subset_union_right
    have hnot : ∀ k : Fin (P.n + 1), ¬ P.parts k ⊆ pathK2Rep P i Q b := by
      intro k hk
      rcases path_subset_parts_union_imp P (P.parts_nonempty k) le_rfl (hk.trans hsub) with
        rfl | rfl <;> have hinter := Finset.subset_inter hk le_rfl <;> fin_cases b
      · exact hp.2.2.2.2.2.1.not_subset hinter
      · exact hp.2.2.2.2.2.2.2.2.2.1.not_subset hinter
      · exact hp.2.2.2.2.2.2.2.1.not_subset hinter
      · exact hp.2.2.2.2.2.2.2.2.2.2.2.1.not_subset hinter
    simp only [pathToSet_k2_val]
    refine ⟨?_, hfull_empty hnot⟩
    ext k; rw [mem_pathHitParts, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨x, hx⟩; rw [Finset.mem_inter] at hx
      rcases Finset.mem_union.mp (hsub hx.1) with hx1 | hx2
      · left; by_contra hne; exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne) hx.2 hx1
      · right; by_contra hne; exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne) hx.2 hx2
    · rintro (rfl | rfl) <;> fin_cases b
      · exact hp.2.2.2.2.1
      · exact hp.2.2.2.2.2.2.2.2.1
      · exact hp.2.2.2.2.2.2.1
      · exact hp.2.2.2.2.2.2.2.2.2.2.1
  · have hT := mem_properNonemptySubsets_iff.mp T.2
    have hBne := Finset.sdiff_nonempty.mpr hT.2.not_subset
    have hnot_sdiff : ¬ P.parts 0 ⊆ P.parts 0 \ T.1 := fun h ↦ by
      obtain ⟨x, hx⟩ := hT.1; exact (Finset.mem_sdiff.mp (h (hT.2.subset hx))).2 hx
    have hne01 : (⟨1, by omega⟩ : Fin (P.n + 1)) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    rcases fin2_eq_cases b with rfl | rfl
    · rw [pathToSet_end0_zero_val]
      exact ⟨hhit1 hT.1 hT.2.subset, hfull_part_sub hT.2⟩
    · rw [pathToSet_end0_one_val]
      refine ⟨hhit2 hBne (P.parts_nonempty _) Finset.sdiff_subset le_rfl, ?_⟩
      rw [Finset.union_comm]
      exact hfull_union hne01 Finset.sdiff_subset hnot_sdiff
  · have hT := mem_properNonemptySubsets_iff.mp T.2
    have hBne := Finset.sdiff_nonempty.mpr hT.2.not_subset
    have hnot_sdiff : ¬ P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ ⊆
        P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ T.1 := fun h ↦ by
      obtain ⟨x, hx⟩ := hT.1; exact (Finset.mem_sdiff.mp (h (hT.2.subset hx))).2 hx
    have hnenn : (⟨P.n - 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨P.n, Nat.lt_succ_self P.n⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    rcases fin2_eq_cases b with rfl | rfl
    · rw [pathToSet_endN_zero_val]
      exact ⟨hhit1 hT.1 hT.2.subset, hfull_part_sub hT.2⟩
    · rw [pathToSet_endN_one_val]
      exact ⟨hhit2 (P.parts_nonempty _) hBne le_rfl Finset.sdiff_subset,
        hfull_union hnenn Finset.sdiff_subset hnot_sdiff⟩
  · have hT := mem_properNonemptySubsets_iff.mp T.2
    have hBne := Finset.sdiff_nonempty.mpr hT.2.not_subset
    have hnot_sdiff : ¬ P.parts ⟨i.val + 1, by omega⟩ ⊆
        P.parts ⟨i.val + 1, by omega⟩ \ T.1 := fun h ↦ by
      obtain ⟨x, hx⟩ := hT.1; exact (Finset.mem_sdiff.mp (h (hT.2.subset hx))).2 hx
    have hne1 : (⟨i.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i.val + 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    have hne2 : (⟨i.val + 2, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i.val + 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    rcases fin3_eq_cases b with rfl | rfl | rfl
    · rw [pathToSet_p3_zero_val]
      exact ⟨hhit2 (P.parts_nonempty _) hBne le_rfl Finset.sdiff_subset,
        hfull_union hne1 Finset.sdiff_subset hnot_sdiff⟩
    · rw [pathToSet_p3_one_val]
      exact ⟨hhit1 hT.1 hT.2.subset, hfull_part_sub hT.2⟩
    · rw [pathToSet_p3_two_val]
      refine ⟨hhit2 hBne (P.parts_nonempty _) Finset.sdiff_subset le_rfl, ?_⟩
      rw [Finset.union_comm]
      exact hfull_union hne2 Finset.sdiff_subset hnot_sdiff

/-- Injectivity of the embedding `pathToSet P`. -/
theorem pathToSet_injective (P : UnifiedPath H) : Function.Injective (pathToSet P) := by
  classical
  have hn := P.two_le_n
  intro u v huv
  have hval : (pathToSet P u).1 = (pathToSet P v).1 := congrArg Subtype.val huv
  have hhit := (pathHitFull_spec P u).1.symm.trans (congrArg (pathHitParts P) hval |>.trans
    (pathHitFull_spec P v).1)
  have hfull := (pathHitFull_spec P u).2.symm.trans (congrArg (pathFullParts P) hval |>.trans
    (pathHitFull_spec P v).2)
  have hdiff : pathHitParts P (pathToSet P u).1 \ pathFullParts P (pathToSet P u).1 =
      pathHitParts P (pathToSet P v).1 \ pathFullParts P (pathToSet P v).1 := by rw [hval]
  rw [(pathHitFull_spec P u).1, (pathHitFull_spec P u).2,
    (pathHitFull_spec P v).1, (pathHitFull_spec P v).2] at hdiff
  have hch := congrArg Finset.card hhit
  have hcf := congrArg Finset.card hfull
  have hne01 : (0 : Fin (P.n + 1)) ≠ ⟨1, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  have hnenn : (⟨P.n - 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨P.n, Nat.lt_succ_self P.n⟩ :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hk2_ne : ∀ i : Fin P.n, i.castSucc ≠ i.succ :=
    fun i h ↦ by have := congrArg Fin.val h; simp at this
  have hpair_diff_left : ∀ {a b : Fin (P.n + 1)}, a ≠ b →
      ({a, b} \ {a} : Finset (Fin (P.n + 1))) = {b} := fun hab ↦ by
    rw [Finset.insert_eq, Finset.union_sdiff_cancel_left (Finset.disjoint_singleton.mpr hab)]
  have hpair_diff_right : ∀ {a b : Fin (P.n + 1)}, a ≠ b →
      ({a, b} \ {b} : Finset (Fin (P.n + 1))) = {a} := fun hab ↦ by
    rw [Finset.pair_comm, Finset.insert_eq,
      Finset.union_sdiff_cancel_left (Finset.disjoint_singleton.mpr hab.symm)]
  rcases u with (j₁ | ⟨(⟨i₁, Q₁⟩ | T₁) | T₁, b₁⟩) | ⟨⟨i₁, T₁⟩, b₁⟩ <;>
      rcases v with (j₂ | ⟨(⟨i₂, Q₂⟩ | T₂) | T₂, b₂⟩) | ⟨⟨i₂, T₂⟩, b₂⟩
  · simp only [Finset.singleton_inj] at hhit; rw [hhit]
  · simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega
  · fin_cases b₂ <;> simp only [Finset.card_singleton, Finset.card_empty,
      Finset.card_pair hne01] at hch hcf <;> omega
  · fin_cases b₂ <;> simp only [Finset.card_singleton, Finset.card_empty,
      Finset.card_pair hnenn] at hch hcf <;> omega
  · fin_cases b₂ <;> simp only [Finset.card_singleton, Finset.card_empty, Finset.card_pair
      (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₂.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₂.val + 1, by omega⟩), Finset.card_pair
      (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₂.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₂.val + 2, by omega⟩)] at hch hcf <;> omega
  · simp only [Finset.card_empty, Finset.card_singleton] at hcf; omega
  · dsimp only at hhit
    have hi1 : i₁.castSucc = i₂.castSucc ∨ i₁.castSucc = i₂.succ := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using
        (Finset.ext_iff.mp hhit i₁.castSucc).mp (Finset.mem_insert_self _ _)
    have hi2 : i₁.succ = i₂.castSucc ∨ i₁.succ = i₂.succ := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using
        (Finset.ext_iff.mp hhit i₁.succ).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hi : i₁ = i₂ := path_pair_eq_imp hi1 hi2; subst hi
    have hdisj := P.parts_pairwise_disjoint (hk2_ne i₁)
    have hp₁ := pathK2Rep_props P i₁ Q₁
    have hp₂ := pathK2Rep_props P i₁ Q₂
    have hQ : Q₁ = Q₂ := Subtype.ext <| by
      have hm1 : (pathToSet P (.inl (.inr (.inl (.inl ⟨i₁, Q₁⟩), b₁)))).1 ∈ Q₁.1 := by
        fin_cases b₁ <;> [exact hp₁.1; exact hp₁.2.1]
      have hm2 : (pathToSet P (.inl (.inr (.inl (.inl ⟨i₁, Q₁⟩), b₁)))).1 ∈ Q₂.1 := by
        rw [hval]; fin_cases b₂ <;> [exact hp₂.1; exact hp₂.2.1]
      rw [mixedComplPairs_pair_eq hdisj Q₁.2 hm1, mixedComplPairs_pair_eq hdisj Q₂.2 hm2]
    subst hQ
    have hb : b₁ = b₂ := by
      have hm : Classical.choose (P.parts_nonempty i₁.castSucc) ∈
          (pathToSet P (.inl (.inr (.inl (.inl ⟨i₁, Q₁⟩), b₁)))).1 ↔
          Classical.choose (P.parts_nonempty i₁.castSucc) ∈
          (pathToSet P (.inl (.inr (.inl (.inl ⟨i₁, Q₁⟩), b₂)))).1 := by rw [hval]
      fin_cases b₁ <;> fin_cases b₂ <;> simp only [pathToSet_k2_val] at hm <;> first
        | rfl
        | exact absurd (hm.mp hp₁.2.2.2.2.2.2.2.2.2.2.2.2.1) hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2
        | exact absurd (hm.mpr hp₁.2.2.2.2.2.2.2.2.2.2.2.2.1) hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2
    subst hb; rfl
  · fin_cases b₂ <;> simp only [Finset.card_pair (hk2_ne i₁),
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₂ <;> simp only [Finset.card_pair (hk2_ne i₁),
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₂ <;> simp only [Finset.card_pair (hk2_ne i₁),
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₁ <;> simp only [Finset.card_pair hne01,
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₁ <;> simp only [Finset.card_pair hne01, Finset.card_pair (hk2_ne i₂),
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · have hT1 := mem_properNonemptySubsets_iff.mp T₁.2
    have hT2 := mem_properNonemptySubsets_iff.mp T₂.2
    rcases fin2_eq_cases b₁ with rfl | rfl <;> rcases fin2_eq_cases b₂ with rfl | rfl <;>
      dsimp only at hch hcf
    · have hT : T₁ = T₂ := Subtype.ext hval; subst hT; rfl
    · simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega
    · simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega
    · have hT : T₁ = T₂ := Subtype.ext <| by
        have hv := congrArg (fun S ↦ P.parts 0 \ S) hval
        rw [pathToSet_end0_one_val, pathToSet_end0_one_val] at hv
        rwa [sdiff_union_sdiff_left (P.parts_pairwise_disjoint hne01) hT1.2.subset,
          sdiff_union_sdiff_left (P.parts_pairwise_disjoint hne01) hT2.2.subset] at hv
      subst hT; rfl
  · fin_cases b₁ <;> fin_cases b₂ <;> dsimp only at hhit hdiff hch hcf
    · simp only [Finset.singleton_inj] at hhit
      have := congrArg Fin.val hhit; simp at this; omega
    · simp only [Finset.card_empty, Finset.card_singleton] at hcf; omega
    · simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega
    · rw [hpair_diff_right hne01, hpair_diff_left hnenn, Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this; omega
  · fin_cases b₁ <;> fin_cases b₂ <;> dsimp only at hhit hdiff hch hcf <;>
      try (simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega)
    · simp only [Finset.singleton_inj] at hhit
      have := congrArg Fin.val hhit; simp at this
    · rw [hpair_diff_right hne01, hpair_diff_left
        (fun h ↦ by have := congrArg Fin.val h; simp at this :
          (⟨i₂.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₂.val + 1, by omega⟩),
        Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this
    · rw [hpair_diff_right hne01, hpair_diff_right
        (fun h ↦ by have := congrArg Fin.val h; simp at this :
          (⟨i₂.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₂.val + 2, by omega⟩),
        Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this
  · fin_cases b₁ <;> simp only [Finset.card_pair hnenn,
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₁ <;> simp only [Finset.card_pair hnenn, Finset.card_pair (hk2_ne i₂),
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₁ <;> fin_cases b₂ <;> dsimp only at hhit hdiff hch hcf
    · simp only [Finset.singleton_inj] at hhit
      have := congrArg Fin.val hhit; simp at this; omega
    · simp only [Finset.card_empty, Finset.card_singleton] at hcf; omega
    · simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega
    · rw [hpair_diff_left hnenn, hpair_diff_right hne01, Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this; omega
  · have hT1 := mem_properNonemptySubsets_iff.mp T₁.2
    have hT2 := mem_properNonemptySubsets_iff.mp T₂.2
    rcases fin2_eq_cases b₁ with rfl | rfl <;> rcases fin2_eq_cases b₂ with rfl | rfl <;>
      dsimp only at hch hcf
    · have hT : T₁ = T₂ := Subtype.ext hval; subst hT; rfl
    · simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega
    · simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega
    · have hT : T₁ = T₂ := Subtype.ext <| by
        have hv := congrArg (fun S ↦ P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ S) hval
        rw [pathToSet_endN_one_val, pathToSet_endN_one_val] at hv
        rwa [sdiff_union_sdiff_right (P.parts_pairwise_disjoint hnenn) hT1.2.subset,
          sdiff_union_sdiff_right (P.parts_pairwise_disjoint hnenn) hT2.2.subset] at hv
      subst hT; rfl
  · fin_cases b₁ <;> fin_cases b₂ <;> dsimp only at hhit hdiff hch hcf <;>
      try (simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega)
    · simp only [Finset.singleton_inj] at hhit
      have := congrArg Fin.val hhit; simp at this; omega
    · rw [hpair_diff_left hnenn, hpair_diff_left
        (fun h ↦ by have := congrArg Fin.val h; simp at this :
          (⟨i₂.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₂.val + 1, by omega⟩),
        Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this; omega
    · rw [hpair_diff_left hnenn, hpair_diff_right
        (fun h ↦ by have := congrArg Fin.val h; simp at this :
          (⟨i₂.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₂.val + 2, by omega⟩),
        Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this; omega
  · fin_cases b₁ <;> simp only [Finset.card_pair
      (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₁.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 1, by omega⟩), Finset.card_pair
      (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₁.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 2, by omega⟩),
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₁ <;> simp only [Finset.card_pair (hk2_ne i₂), Finset.card_pair
      (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₁.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 1, by omega⟩), Finset.card_pair
      (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₁.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 2, by omega⟩),
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₁ <;> fin_cases b₂ <;> dsimp only at hhit hdiff hch hcf <;>
      try (simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega)
    · rw [hpair_diff_left (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₁.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 1, by omega⟩),
        hpair_diff_right hne01, Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this
    · simp only [Finset.singleton_inj] at hhit
      have := congrArg Fin.val hhit; simp at this
    · rw [hpair_diff_right (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₁.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 2, by omega⟩),
        hpair_diff_right hne01, Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this
  · fin_cases b₁ <;> fin_cases b₂ <;> dsimp only at hhit hdiff hch hcf <;>
      try (simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega)
    · rw [hpair_diff_left (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₁.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 1, by omega⟩),
        hpair_diff_left hnenn, Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this; omega
    · simp only [Finset.singleton_inj] at hhit
      have := congrArg Fin.val hhit; simp at this; omega
    · rw [hpair_diff_right (fun h ↦ by have := congrArg Fin.val h; simp at this :
        (⟨i₁.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 2, by omega⟩),
        hpair_diff_left hnenn, Finset.singleton_inj] at hdiff
      have := congrArg Fin.val hdiff; simp at this; omega
  · have hT1 := mem_properNonemptySubsets_iff.mp T₁.2
    have hT2 := mem_properNonemptySubsets_iff.mp T₂.2
    have hne1 : ∀ i : Fin (P.n - 1),
        (⟨i.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i.val + 1, by omega⟩ :=
      fun i h ↦ by have := congrArg Fin.val h; simp at this
    have hne2 : ∀ i : Fin (P.n - 1),
        (⟨i.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i.val + 2, by omega⟩ :=
      fun i h ↦ by have := congrArg Fin.val h; simp at this
    rcases fin3_eq_cases b₁ with rfl | rfl | rfl <;>
      rcases fin3_eq_cases b₂ with rfl | rfl | rfl <;>
      dsimp only at hhit hfull hch hcf hdiff <;>
      try (simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega)
    · simp only [Finset.singleton_inj] at hfull
      have hi : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hfull; dsimp only at this; omega)
      subst hi
      have hT : T₁ = T₂ := Subtype.ext <| by
        have hv := congrArg (fun S ↦ P.parts ⟨i₁.val + 1, by omega⟩ \ S) hval
        rw [pathToSet_p3_zero_val, pathToSet_p3_zero_val] at hv
        rwa [sdiff_union_sdiff_right (P.parts_pairwise_disjoint (hne1 i₁)) hT1.2.subset,
          sdiff_union_sdiff_right (P.parts_pairwise_disjoint (hne1 i₁)) hT2.2.subset] at hv
      subst hT; rfl
    · rw [hpair_diff_left (hne1 i₁), hpair_diff_right (hne2 i₂), Finset.singleton_inj] at hdiff
      have hi : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hdiff; dsimp only at this; omega)
      subst hi; simp only [Finset.singleton_inj] at hfull
      have := congrArg Fin.val hfull; dsimp only at this; omega
    · simp only [Finset.singleton_inj] at hhit
      have hi : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hhit; dsimp only at this; omega)
      subst hi; have hT : T₁ = T₂ := Subtype.ext hval; subst hT; rfl
    · rw [hpair_diff_right (hne2 i₁), hpair_diff_left (hne1 i₂), Finset.singleton_inj] at hdiff
      have hi : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hdiff; dsimp only at this; omega)
      subst hi; simp only [Finset.singleton_inj] at hfull
      have := congrArg Fin.val hfull; dsimp only at this; omega
    · simp only [Finset.singleton_inj] at hfull
      have hi : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hfull; dsimp only at this; omega)
      subst hi
      have hT : T₁ = T₂ := Subtype.ext <| by
        have hv := congrArg (fun S ↦ P.parts ⟨i₁.val + 1, by omega⟩ \ S) hval
        rw [pathToSet_p3_two_val, pathToSet_p3_two_val] at hv
        rwa [sdiff_union_sdiff_left (P.parts_pairwise_disjoint (hne2 i₁)) hT1.2.subset,
          sdiff_union_sdiff_left (P.parts_pairwise_disjoint (hne2 i₁)) hT2.2.subset] at hv
      subst hT; rfl

end PathToSetInjective

end Papers.arxiv_2411_07214
