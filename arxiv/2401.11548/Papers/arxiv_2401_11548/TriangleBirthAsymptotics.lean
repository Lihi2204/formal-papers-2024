module

/- Source paper attribution (adapted work):
   Adapted from: N. M. Markovich and M. Vaičiulis, "Investigation of triangle counts in graphs
   evolved by uniform clustering attachment", arXiv:2401.11548 (arXiv:2401.11548v1),
   https://arxiv.org/abs/2401.11548. Copyright (c) 2024 N. M. Markovich and M. Vaičiulis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   disclaimer of warranties). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2401_11548.UniformTriangleGrowth

/-!
# Almost-Sure Triangle Growth and Logarithmic Expectation Bounds

Complete formalization of the pure-birth cylinder law and main theorems/corollaries of Sections 2
and 4 of `arXiv:2401.11548v1`:
1. Finite-horizon Markov bridge `hasPureBirthCylinderLaw_caBirthEvent` proving that `caBirthEvent`
   under `caTrajMeasure G₁ uniformAttachmentFun 0 2` satisfies `HasPureBirthCylinderLaw`.
2. Exact trajectory indicator identities, Lemma 1
   (plus connected/disconnected counterexamples to `#(Ẽ₁ ∩ E₁) = #Ṽ₁ + 1`), Lemma 2
   (plus `K₃` equality witness at `n = 2`), Lemma 3, Lemma 4
   (plus `quadDiagGraph` counterexample to Eq. (21)), Theorem 1, Corollary
   1, Corollary 2 (with Eq. (26)),
   and concrete non-vacuity theorems on `triangleInitialGraph` and `quadDiagGraph`.

## Main declarations

- `Papers.arxiv_2401_11548.hasPureBirthCylinderLaw_caBirthEvent`,
  `Papers.arxiv_2401_11548.caTotalTrianglesAt_sub_init_ae`,
  `Papers.arxiv_2401_11548.caCardActiveVerticesAt_sub_init_ae`,
  `Papers.arxiv_2401_11548.caTotalTrianglesAt_eq_card_active_ae`
- `Papers.arxiv_2401_11548.ca_lem0_stepProb_pos`,
  `Papers.arxiv_2401_11548.ca_lem0_stepProb_strictAnti`,
  `Papers.arxiv_2401_11548.ca_lem0_active_handshaking_ae`,
  `Papers.arxiv_2401_11548.ca_lem2_cond_le_prob`,
  `Papers.arxiv_2401_11548.ca_lem2_cond_lt_prob`,
  `Papers.arxiv_2401_11548.ca_lem3_borel_cantelli`,
  `Papers.arxiv_2401_11548.ca_lem4_pairwise_neg_corr`
- `Papers.arxiv_2401_11548.ca_main_totalTriangles_tendsto_atTop_ae`,
  `Papers.arxiv_2401_11548.ca_cor0_card_activeVertices_tendsto_atTop_ae`,
  `Papers.arxiv_2401_11548.ca_cor_expectation_totalTriangles_gt_log`,
  `Papers.arxiv_2401_11548.nonvacuous_ca_main_triangleInitialGraph`,
  `Papers.arxiv_2401_11548.nonvacuous_ca_main_quadDiagGraph`

## Source correspondence (`CA-08.tex`, `arXiv:2401.11548v1`)

- Section 5.1 (Lemma 1, Lemma 2, Lemma 3, Lemma 4):
  `ca_lem0_stepProb_pos`, `ca_lem0_stepProb_strictAnti`,
  `ca_lem0_active_handshaking_ae`, `ca_lem2_cond_le_prob`, `ca_lem2_cond_lt_prob`,
  `ca_lem3_borel_cantelli`, `ca_lem4_pairwise_neg_corr`.
- Section 2 & Section 5.2 (Eq. (22), Theorem 1, Corollary 1, Corollary 2):
  `caTotalTrianglesAt_sub_init_ae`, `caCardActiveVerticesAt_sub_init_ae`,
  `caTotalTrianglesAt_eq_card_active_ae`, `ca_main_totalTriangles_tendsto_atTop_ae`,
  `ca_cor0_card_activeVertices_tendsto_atTop_ae`, `ca_cor_expectation_totalTriangles_gt_log`.

## Formalization Notes

- Lemma 1 (`CA-08.tex:527`): `ca_lem0_erratum_counterexamples` shows that both
  `twoTrianglesGraph` and `connectedTwoTrianglesGraph` satisfy `#Ṽ₁ = 6 > 3` with
  `#(Ẽ₁ ∩ E₁) = 6 ≠ 7 = #Ṽ₁ + 1`, whereas `#(Ẽ₁ ∩ E₁) > #Ṽ₁ - 1` holds.
- Lemma 2 (`CA-08.tex:551`): `ca_lem2_erratum_equality_at_two` shows equality
  `5 / 6 = 5 / 6` on `K₃` at `n = 2`.
- Lemma 4 (`CA-08.tex:615`): `ca_lem4_erratum_counterexample` shows on
  `quadDiagGraph` at `n = 1, k = 2` that the unnormalized RHS of Eq. (21) equals
  `113 / 180` whereas `P(B₃ | B₁) = 63 / 100`.
- Eq. (26) (`CA-08.tex:726`): `ca_c11a_erratum_equality_on_triangle` shows equality
  when `#Ṽ₁ = 3`, while strict inequality holds for all `n ≥ 3` when `#Ṽ₁ ≥ 4`.
-/

public section

namespace Papers.arxiv_2401_11548

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal ProbabilityTheory

private lemma two_mul_pred_div_two' (v : ℕ) : 2 * (v * (v - 1) / 2) = v * (v - 1) := by
  rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring, Nat.mul_div_right _ (by omega)]
  · rw [show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring, Nat.mul_div_right _ (by omega)]

section CylinderLawBridge
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

private lemma measure_inter_eq_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {C T : Set Ω} (hT : ∀ᵐ ω ∂μ, ω ∈ T) : μ (C ∩ T) = μ C := by
  have hnull : μ Tᶜ = 0 := ae_iff.mp hT
  have hunion : C = (C ∩ T) ∪ (C \ T) := (Set.inter_union_sdiff C T).symm
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  calc μ C = μ ((C ∩ T) ∪ (C \ T)) := by rw [← hunion]
    _ ≤ μ (C ∩ T) + μ (C \ T) := measure_union_le _ _
    _ ≤ μ (C ∩ T) + μ Tᶜ := add_le_add_right (measure_mono (Set.sdiff_subset_compl C T)) _
    _ = μ (C ∩ T) := by rw [hnull, add_zero]

private lemma caStepBirthRel_iff (n : ℕ) (g : CAGraphState V₀ (n - 1)) (g' : CAGraphState V₀ n) :
    caStepBirthRel n g g' ↔
      ∃ u v : V₀ ⊕ ℕ,
        u ∈ caVertexFinset V₀ n ∧ v ∈ caVertexFinset V₀ n ∧ g.1.Adj u v ∧
        (∀ inst : DecidableRel g.1.Adj,
          u ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun n g.1 inst ∧
          v ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun n g.1 inst) ∧
        g'.1 = caAppendStep n g.1 {u, v} := by
  classical
  constructor
  · rintro ⟨u, v, huv, heq⟩
    obtain ⟨hcomp, hsupp⟩ := Finset.mem_inter.mp huv
    obtain ⟨huA, hvA, _⟩ := mk_mem_completeEdgeFinset.mp hcomp
    obtain ⟨huV, hvV, hadj⟩ := mk_mem_supportedEdgeFinset.mp hsupp
    refine ⟨u, v, huV, hvV, hadj, fun inst ↦ ?_, heq⟩
    have hsub : Classical.decRel g.1.Adj = inst := Subsingleton.elim _ _
    exact ⟨hsub ▸ huA, hsub ▸ hvA⟩
  · rintro ⟨u, v, huV, hvV, hadj, hact, heq⟩
    obtain ⟨huA, hvA⟩ := hact (Classical.decRel g.1.Adj)
    refine ⟨u, v, Finset.mem_inter.mpr ⟨?_, ?_⟩, heq⟩
    · exact mk_mem_completeEdgeFinset.mpr ⟨huA, hvA, g.1.ne_of_adj hadj⟩
    · exact mk_mem_supportedEdgeFinset.mpr ⟨huV, hvV, hadj⟩

private def ValidCAPrefix (G₁ : SimpleGraph V₀) (n : ℕ)
    (hist : Π i : Finset.Iic n, CAGraphState V₀ i) : Prop :=
  (hist ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩).1 = liftInitialGraph G₁ ∧
  ∀ k : ℕ, (hk : k < n) → ∃ u v : V₀ ⊕ ℕ, u ≠ v ∧
    ∃ (inst : DecidableRel (hist ⟨k, Finset.mem_Iic.2 (by omega)⟩).1.Adj),
      u ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1)
        (hist ⟨k, Finset.mem_Iic.2 (by omega)⟩).1 inst ∧
      v ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1)
        (hist ⟨k, Finset.mem_Iic.2 (by omega)⟩).1 inst ∧
    (hist ⟨k + 1, Finset.mem_Iic.2 (by omega)⟩).1 =
      caAppendStep (k + 1) (hist ⟨k, Finset.mem_Iic.2 (by omega)⟩).1 {u, v}

private def birthCylPrefix (G₁ : SimpleGraph V₀) (n : ℕ) (b : Fin n → Bool) :
    Set (Π i : Finset.Iic n, CAGraphState V₀ i) :=
  {hist | ValidCAPrefix G₁ n hist ∧ ∀ j : Fin n,
    b j = true ↔ caStepBirthRel (j.1 + 1)
      (hist ⟨j.1, Finset.mem_Iic.2 (by omega)⟩)
      (hist ⟨j.1 + 1, Finset.mem_Iic.2 (by omega)⟩)}

private lemma birthCylPrefix_counts (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj] :
    ∀ (m : ℕ) (c : Fin m → Bool) (hist : Π i : Finset.Iic m, CAGraphState V₀ i),
      hist ∈ birthCylPrefix G₁ m c →
      (by classical exact (caActiveVertices V₀ uniformAttachmentFun (m + 1)
          (hist ⟨m, Finset.mem_Iic.2 le_rfl⟩).1).card) =
        (activeVertexFinset G₁ uniformAttachmentFun).card +
          #(Finset.univ.filter fun i : Fin m ↦ c i = true) ∧
      (by classical exact (caActiveCompleteEdges V₀ uniformAttachmentFun (m + 1)
          (hist ⟨m, Finset.mem_Iic.2 le_rfl⟩).1 ∩
          supportedEdgeFinset (caVertexFinset V₀ (m + 1))
            (hist ⟨m, Finset.mem_Iic.2 le_rfl⟩).1).card) =
        (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card +
          2 * #(Finset.univ.filter fun i : Fin m ↦ c i = true)
  | 0, c, hist, hhist => by
    simp only [zero_add, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
      mul_zero, add_zero]
    have h0 : (hist ⟨0, Finset.mem_Iic.2 le_rfl⟩).1 = liftInitialGraph G₁ := hhist.1.1
    have hcongrV : ∀ (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
        (iB : DecidableRel B.Adj),
        (@caActiveVertices V₀ _ _ uniformAttachmentFun 1 A iA).card =
        (@caActiveVertices V₀ _ _ uniformAttachmentFun 1 B iB).card := by
      intro A B h iA iB; subst h
      exact congrArg (fun d ↦ (@caActiveVertices V₀ _ _ uniformAttachmentFun 1 A d).card)
        (Subsingleton.elim iA iB)
    have hcongrE : ∀ (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
        (iB : DecidableRel B.Adj),
        (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun 1 A iA ∩
          @supportedEdgeFinset _ _ (caVertexFinset V₀ 1) A iA).card =
        (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun 1 B iB ∩
          @supportedEdgeFinset _ _ (caVertexFinset V₀ 1) B iB).card := by
      intro A B h iA iB; subst h
      exact congrArg (fun d ↦ (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun 1 A d ∩
        @supportedEdgeFinset _ _ (caVertexFinset V₀ 1) A d).card) (Subsingleton.elim iA iB)
    exact ⟨by rw [hcongrV _ _ h0 _ (instDecidableRelLiftInitialGraphAdj G₁),
        card_caActiveVertices_liftInitialGraph],
      by rw [hcongrE _ _ h0 _ (instDecidableRelLiftInitialGraphAdj G₁),
        card_inter_caActiveCompleteEdges_liftInitialGraph]⟩
  | m + 1, c, hist, hhist => by
    let hist' : Π i : Finset.Iic m, CAGraphState V₀ i :=
      fun i ↦ hist ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ m))⟩
    let c' : Fin m → Bool := Fin.init c
    have hhist' : hist' ∈ birthCylPrefix G₁ m c' := by
      refine ⟨⟨hhist.1.1, fun k hk ↦ hhist.1.2 k (hk.trans (Nat.lt_succ_self m))⟩, fun j ↦ ?_⟩
      simpa [hist', c', Fin.init] using hhist.2 j.castSucc
    obtain ⟨ihV, ihE⟩ := birthCylPrefix_counts G₁ m c' hist' hhist'
    have hf := isZeroAtZeroPosOnIoc_uniformAttachmentFun
    obtain ⟨u, v, huv, inst, hu, hv, heq⟩ := hhist.1.2 m (Nat.lt_succ_self m)
    have hnotMem : Sum.inr m ∉ @caActiveVertices V₀ _ _ uniformAttachmentFun (m + 1)
        (hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).1 inst := fun hm ↦
      inr_pred_notMem_caVertexFinset V₀ (m + 1)
        (caActiveVertices_subset_caVertexFinset V₀ _ (m + 1) _ hm)
    have hcard_c : #(Finset.univ.filter fun i : Fin (m + 1) ↦ c i = true) =
        #(Finset.univ.filter fun i : Fin m ↦ c' i = true) +
          if c (Fin.last m) = true then 1 else 0 := by
      simp only [c', Fin.init, Finset.card_filter, Fin.sum_univ_castSucc]
    have hlast := hhist.2 (Fin.last m)
    have hcongrV : ∀ (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
        (iB : DecidableRel B.Adj),
        (@caActiveVertices V₀ _ _ uniformAttachmentFun (m + 2) A iA).card =
        (@caActiveVertices V₀ _ _ uniformAttachmentFun (m + 2) B iB).card := by
      intro A B h iA iB; subst h
      exact congrArg (fun d ↦ (@caActiveVertices V₀ _ _ uniformAttachmentFun (m + 2) A d).card)
        (Subsingleton.elim iA iB)
    have hcongrE : ∀ (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
        (iB : DecidableRel B.Adj),
        (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun (m + 2) A iA ∩
          @supportedEdgeFinset _ _ (caVertexFinset V₀ (m + 2)) A iA).card =
        (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun (m + 2) B iB ∩
          @supportedEdgeFinset _ _ (caVertexFinset V₀ (m + 2)) B iB).card := by
      intro A B h iA iB; subst h
      exact congrArg (fun d ↦ (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun (m + 2) A d ∩
        @supportedEdgeFinset _ _ (caVertexFinset V₀ (m + 2)) A d).card) (Subsingleton.elim iA iB)
    have hcongrV1 : ∀ (A : SimpleGraph (V₀ ⊕ ℕ)) (iA iB : DecidableRel A.Adj),
        (@caActiveVertices V₀ _ _ uniformAttachmentFun (m + 1) A iA).card =
        (@caActiveVertices V₀ _ _ uniformAttachmentFun (m + 1) A iB).card := fun A iA iB ↦
      congrArg (fun d ↦ (@caActiveVertices V₀ _ _ uniformAttachmentFun (m + 1) A d).card)
        (Subsingleton.elim iA iB)
    have hcongrE1 : ∀ (A : SimpleGraph (V₀ ⊕ ℕ)) (iA iB : DecidableRel A.Adj),
        (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun (m + 1) A iA ∩
          @supportedEdgeFinset _ _ (caVertexFinset V₀ (m + 1)) A iA).card =
        (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun (m + 1) A iB ∩
          @supportedEdgeFinset _ _ (caVertexFinset V₀ (m + 1)) A iB).card := fun A iA iB ↦
      congrArg (fun d ↦ (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun (m + 1) A d ∩
        @supportedEdgeFinset _ _ (caVertexFinset V₀ (m + 1)) A d).card) (Subsingleton.elim iA iB)
    by_cases hadj : (hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).1.Adj u v
    · have hrel : caStepBirthRel (m + 1) (hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩)
          (hist ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩) := by
        rw [caStepBirthRel_iff]
        refine ⟨u, v, caActiveVertices_subset_caVertexFinset V₀ _ _ _ hu,
          caActiveVertices_subset_caVertexFinset V₀ _ _ _ hv, hadj, fun inst' ↦ ?_, heq⟩
        have hsub : inst = inst' := Subsingleton.elim _ _
        exact ⟨hsub ▸ hu, hsub ▸ hv⟩
      have hclast : c (Fin.last m) = true := hlast.mpr hrel
      rw [hcard_c, hclast]
      simp only [↓reduceIte]
      have hV := caActiveVertices_caAppendStep_pair_of_adj hf (Nat.succ_pos m)
        (hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).2 huv hu hv hadj
      have hE := card_inter_caActiveCompleteEdges_caAppendStep_pair_of_adj hf (Nat.succ_pos m)
        (hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).2 huv hu hv hadj
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hV hE
      refine ⟨?_, ?_⟩
      · rw [hcongrV _ _ heq _ _, hV, Finset.card_insert_of_notMem hnotMem,
          hcongrV1 _ inst _, ihV]; ring
      · rw [hcongrE _ _ heq _ _, hE, hcongrE1 _ inst _, ihE]; ring
    · have hnrel : ¬ caStepBirthRel (m + 1) (hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩)
          (hist ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩) := by
        rw [caStepBirthRel_iff]
        rintro ⟨a, b, haV, hbV, hadj_ab, _, habEq⟩
        have hw : Sum.inr m ∉ caVertexFinset V₀ (m + 1) := inr_pred_notMem_caVertexFinset V₀ (m + 1)
        have ha_adj := congrArg (fun G : SimpleGraph (V₀ ⊕ ℕ) ↦ G.Adj (Sum.inr m) a)
          (habEq.symm.trans heq)
        simp only [caAppendStep_adj, Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_singleton,
          true_and] at ha_adj
        have ha_in : a = u ∨ a = v := by
          have h1 := ha_adj.mp (Or.inr (Or.inl ⟨Or.inl trivial, fun h ↦ hw (h ▸ haV)⟩))
          rcases h1 with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd ((hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).2 h).1 hw
          · exact h
          · exact absurd h (fun h ↦ hw (h ▸ haV))
        have hb_adj := congrArg (fun G : SimpleGraph (V₀ ⊕ ℕ) ↦ G.Adj (Sum.inr m) b)
          (habEq.symm.trans heq)
        simp only [caAppendStep_adj, Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_singleton,
          true_and] at hb_adj
        have hb_in : b = u ∨ b = v := by
          have h1 := hb_adj.mp (Or.inr (Or.inl ⟨Or.inr trivial, fun h ↦ hw (h ▸ hbV)⟩))
          rcases h1 with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd ((hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).2 h).1 hw
          · exact h
          · exact absurd h (fun h ↦ hw (h ▸ hbV))
        rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
        · exact hadj_ab.ne rfl
        · exact hadj hadj_ab
        · exact hadj hadj_ab.symm
        · exact hadj_ab.ne rfl
      have hclast : ¬ c (Fin.last m) = true := fun h ↦ hnrel (hlast.mp h)
      rw [hcard_c, ite_eq_right_iff.mpr fun h ↦ absurd h hclast, add_zero]
      have hV := caActiveVertices_caAppendStep_pair_of_not_adj hf (Nat.succ_pos m)
        (hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).2 huv hu hv hadj
      have hE := inter_caActiveCompleteEdges_caAppendStep_pair_of_not_adj hf (Nat.succ_pos m)
        (hist ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).2 huv hu hv hadj
      simp only [Nat.succ_eq_add_one] at hV hE
      refine ⟨?_, ?_⟩
      · rw [hcongrV _ _ heq _ _, hV, hcongrV1 _ inst _, ihV]
      · rw [hcongrE _ _ heq _ _, congrArg Finset.card hE, hcongrE1 _ inst _, ihE]

private lemma prob_inter_birthEvent_of_compProd (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card)
    (μ : Measure (Π k : ℕ, CAGraphState V₀ k)) [IsProbabilityMeasure μ]
    (n : ℕ) (b' : Fin n → Bool)
    (h_ae_pref : ∀ᵐ ω ∂μ, ω ∈ ({ω | ValidCAPrefix G₁ n (Preorder.frestrictLe n ω)} :
      Set (Π k : ℕ, CAGraphState V₀ k)))
    (hcomp : (μ.map (Preorder.frestrictLe n)) ⊗ₘ caTransitionKernel V₀ uniformAttachmentFun 0 2 n =
      μ.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))) :
    let v₁ := (activeVertexFinset G₁ uniformAttachmentFun).card
    let e₁ := (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card
    let s := #(Finset.univ.filter fun i : Fin n ↦ b' i = true)
    let C : Set (Π k : ℕ, CAGraphState V₀ k) :=
      ⋂ j : Fin n, if b' j then caBirthEvent V₀ (j.1 + 1) else (caBirthEvent V₀ (j.1 + 1))ᶜ
    μ.real (C ∩ caBirthEvent V₀ (n + 1)) = μ.real C * caStepProb v₁ e₁ s := by
  dsimp only
  let κ := caTransitionKernel V₀ uniformAttachmentFun 0 2
  let v₁ := (activeVertexFinset G₁ uniformAttachmentFun).card
  let e₁ := (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card
  let s := #(Finset.univ.filter fun i : Fin n ↦ b' i = true)
  let C : Set (Π k : ℕ, CAGraphState V₀ k) :=
    ⋂ j : Fin n, if b' j then caBirthEvent V₀ (j.1 + 1) else (caBirthEvent V₀ (j.1 + 1))ᶜ
  let T : Set (Π k : ℕ, CAGraphState V₀ k) := {ω | ValidCAPrefix G₁ n (Preorder.frestrictLe n ω)}
  have hv1_ge3 : 3 ≤ v₁ := three_le_card_activeVertexFinset_of_two_le G₁
    isZeroAtZeroPosOnIoc_uniformAttachmentFun hactive
  have hve1 : v₁ ≤ e₁ := card_activeVertexFinset_le_card_inter_edgeFinset G₁
    isZeroAtZeroPosOnIoc_uniformAttachmentFun
  have hC_pref_set : Preorder.frestrictLe n ⁻¹' birthCylPrefix G₁ n b' = C ∩ T := by
    ext ω
    simp only [Set.mem_preimage, birthCylPrefix, Set.mem_ofPred_eq, Set.mem_inter_iff, C, T,
      Set.mem_iInter, Preorder.frestrictLe_apply]
    refine ⟨fun ⟨hv, hc⟩ ↦ ⟨fun j ↦ ?_, hv⟩, fun ⟨hc, hv⟩ ↦ ⟨hv, fun j ↦ ?_⟩⟩
    · specialize hc j
      cases hbj : b' j <;>
        simp only [hbj, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, mem_caBirthEvent_iff,
          false_iff, true_iff] at hc ⊢ <;> exact hc
    · specialize hc j
      cases hbj : b' j <;>
        simp only [hbj, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, mem_caBirthEvent_iff,
          false_iff, true_iff] at hc ⊢ <;> exact hc
  have hC_real : μ.real C = (μ.map (Preorder.frestrictLe n)).real (birthCylPrefix G₁ n b') := by
    have h1 : μ.real (C ∩ T) = μ.real C := by
      rw [measureReal_def, measureReal_def, measure_inter_eq_of_ae_mem μ h_ae_pref]
    rw [← h1, ← hC_pref_set, measureReal_def, measureReal_def,
      Measure.map_apply (Preorder.measurable_frestrictLe n)
        (birthCylPrefix G₁ n b').to_countable.measurableSet]
  let E_step : Set ((Π i : Finset.Iic n, CAGraphState V₀ i) × CAGraphState V₀ (n + 1)) :=
    {p | p.1 ∈ birthCylPrefix G₁ n b' ∧
      caStepBirthRel (n + 1) (p.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩) p.2}
  have hEm : MeasurableSet E_step := E_step.to_countable.measurableSet
  have hpre : (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) ⁻¹' E_step =
      (C ∩ caBirthEvent V₀ (n + 1)) ∩ T := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, E_step, Set.mem_ofPred_eq,
      mem_caBirthEvent_iff]
    rw [← Set.mem_preimage, hC_pref_set]
    simp only [Set.mem_inter_iff]
    tauto
  have hmeas_pair : Measurable (fun ω : Π k : ℕ, CAGraphState V₀ k ↦
      (Preorder.frestrictLe n ω, ω (n + 1))) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hmeas_E : μ (C ∩ caBirthEvent V₀ (n + 1)) =
      ((μ.map (Preorder.frestrictLe n)) ⊗ₘ κ n) E_step := by
    calc μ (C ∩ caBirthEvent V₀ (n + 1))
        = μ ((C ∩ caBirthEvent V₀ (n + 1)) ∩ T) :=
          (measure_inter_eq_of_ae_mem μ (C := C ∩ caBirthEvent V₀ (n + 1)) (T := T) h_ae_pref).symm
      _ = μ ((fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) ⁻¹' E_step) := by rw [hpre]
      _ = (μ.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))) E_step :=
          (Measure.map_apply hmeas_pair hEm).symm
      _ = ((μ.map (Preorder.frestrictLe n)) ⊗ₘ κ n) E_step :=
          congrArg (fun m ↦ m E_step) hcomp.symm
  rw [measureReal_def, hmeas_E, Measure.compProd_apply hEm]
  have hfiber : ∀ hist : Π i : Finset.Iic n, CAGraphState V₀ i,
      κ n hist (Prod.mk hist ⁻¹' E_step) =
        (birthCylPrefix G₁ n b').indicator
          (fun _ ↦ ENNReal.ofReal (caStepProb v₁ e₁ s)) hist := fun hist ↦ by
    by_cases hhist : hist ∈ birthCylPrefix G₁ n b'
    · rw [Set.indicator_of_mem hhist]
      obtain ⟨hv_cnt, he_cnt⟩ := birthCylPrefix_counts G₁ n b' hist hhist
      have hact_n : 2 ≤ (by classical exact (caActiveVertices V₀ uniformAttachmentFun (n + 1)
          (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩).1).card) := by omega
      have hset_eq : Prod.mk hist ⁻¹' E_step =
          {g' : CAGraphState V₀ (n + 1) |
            caStepBirthRel (n + 1) (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩) g'} := by
        ext g'; simp [E_step, hhist]
      rw [hset_eq, caTransitionKernel_apply]
      have hreal := caStepPMF_birthSet_real (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩) hact_n
      rw [measureReal_def] at hreal
      have hne_top : ((caStepPMF V₀ uniformAttachmentFun 0 2 n
          (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toMeasure)
          {g' | caStepBirthRel (n + 1) (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩) g'} ≠ ⊤ :=
        measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne_top, hreal]
      congr 1
      refine (congrArg₂ (fun x y ↦ caStepProb x y 0) hv_cnt he_cnt).trans ?_
      rw [caStepProb_def, caStepProb_def]
      have htri_vs : (((v₁ + s) * (v₁ + s - 1) / 2 : ℕ) : ℝ) =
          ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) + (s : ℝ) * (v₁ : ℝ) +
            (s : ℝ) * ((s : ℝ) - 1) / 2 := by
        have h1 := two_mul_pred_div_two' (v₁ + s)
        have h2 := two_mul_pred_div_two' v₁
        have h3 := two_mul_pred_div_two' s
        have hnat : (v₁ + s) * (v₁ + s - 1) / 2 =
            v₁ * (v₁ - 1) / 2 + s * v₁ + s * (s - 1) / 2 := by
          rcases v₁ with _ | v₁' <;> rcases s with _ | s' <;> simp_all; nlinarith
        have h3R : (2 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) = ((s * (s - 1) : ℕ) : ℝ) := by
          exact_mod_cast h3
        rcases s with _ | s'
        · simp
        · rw [hnat]; push_cast at h3R ⊢; linarith
      rw [htri_vs]; push_cast; ring
    · rw [Set.indicator_of_notMem hhist]
      have hempty : Prod.mk hist ⁻¹' E_step = ∅ := by ext g'; simp [E_step, hhist]
      simp [hempty]
  simp_rw [hfiber]
  rw [lintegral_indicator (birthCylPrefix G₁ n b').to_countable.measurableSet,
    lintegral_const, Measure.restrict_apply_univ, ENNReal.toReal_mul, ← measureReal_def,
    ← hC_real, ENNReal.toReal_ofReal (caStepProb_pos hv1_ge3 hve1).le, mul_comm]

/-- Main cylinder-law bridge: under `2 ≤ #(activeVertexFinset G₁ uniformAttachmentFun)`, the
triangle-birth events `caBirthEvent V₀` under `caTrajMeasure G₁ uniformAttachmentFun 0 2` obey
`HasPureBirthCylinderLaw`. -/
theorem hasPureBirthCylinderLaw_caBirthEvent (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    HasPureBirthCylinderLaw (caTrajMeasure G₁ uniformAttachmentFun 0 2)
      (activeVertexFinset G₁ uniformAttachmentFun).card
      (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card
      (caBirthEvent V₀) := by
  let μ := caTrajMeasure G₁ uniformAttachmentFun 0 2
  let κ := caTransitionKernel V₀ uniformAttachmentFun 0 2
  let v₁ := (activeVertexFinset G₁ uniformAttachmentFun).card
  let e₁ := (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card
  have hae_valid := ae_mem_validCATraj G₁ hactive
  refine ⟨fun n _ ↦ measurableSet_caBirthEvent V₀ n, fun n b ↦ ?_⟩
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let b' : Fin n → Bool := Fin.init b
    let a : Bool := b (Fin.last n)
    have hb_eq : b = Fin.snoc b' a := (Fin.snoc_init_self b).symm
    let C : Set (Π k : ℕ, CAGraphState V₀ k) :=
      ⋂ j : Fin n, if b' j then caBirthEvent V₀ (j.1 + 1) else (caBirthEvent V₀ (j.1 + 1))ᶜ
    let s : ℕ := #(Finset.univ.filter fun i : Fin n ↦ b' i = true)
    have h_ae_pref : ∀ᵐ ω ∂μ, ω ∈ ({ω | ValidCAPrefix G₁ n (Preorder.frestrictLe n ω)} :
        Set (Π k : ℕ, CAGraphState V₀ k)) := by
      filter_upwards [hae_valid] with ω hω
      exact ⟨hω.1, fun k _ ↦ hω.2 k⟩
    have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (μ₀ := Measure.dirac (caInitState G₁)) (κ := κ) (a := n)
    have h_inter_real := prob_inter_birthEvent_of_compProd G₁ hactive μ n b' h_ae_pref hcomp
    have hprod_snoc : (∏ j : Fin (n + 1),
        if b j then
          caStepProb v₁ e₁ (#(Finset.univ.filter fun i : Fin (n + 1) ↦ i < j ∧ b i = true))
        else 1 - caStepProb v₁ e₁
          (#(Finset.univ.filter fun i : Fin (n + 1) ↦ i < j ∧ b i = true))) =
        μ.real C * (if a then caStepProb v₁ e₁ s else 1 - caStepProb v₁ e₁ s) := by
      rw [hb_eq, Fin.prod_univ_castSucc, ih (Fin.init b)]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hcard_j : #(Finset.univ.filter fun i : Fin (n + 1) ↦
            i < j.castSucc ∧ (Fin.snoc b' a : Fin (n + 1) → Bool) i = true) =
            #(Finset.univ.filter fun i : Fin n ↦ i < j ∧ b' i = true) := by
          simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
            Fin.snoc_last, Fin.castSucc_lt_castSucc_iff, not_lt_of_ge (Fin.le_last _),
            false_and, ↓reduceIte, add_zero]
        simp only [Fin.snoc_castSucc, hcard_j]; rfl
      · have hcard_last : #(Finset.univ.filter fun i : Fin (n + 1) ↦
            i < Fin.last n ∧ (Fin.snoc b' a : Fin (n + 1) → Bool) i = true) = s := by
          simp only [s, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
            Fin.snoc_last, Fin.castSucc_lt_last, true_and, lt_self_iff_false, false_and,
            ↓reduceIte, add_zero]
        simp only [Fin.snoc_last, hcard_last]
    refine Eq.trans ?_ hprod_snoc.symm
    have hinter_all : (⋂ j : Fin (n + 1),
        if b j then caBirthEvent V₀ (j.1 + 1) else (caBirthEvent V₀ (j.1 + 1))ᶜ) =
        if a then C ∩ caBirthEvent V₀ (n + 1) else C \ caBirthEvent V₀ (n + 1) := by
      ext ω; simp only [hb_eq, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, C,
        Set.mem_iInter]
      by_cases ha : a = true <;> simp [ha]
    rw [hinter_all]
    by_cases ha : a = true
    · simp only [ha, ↓reduceIte]
      exact h_inter_real
    · have ha_false : a = false := Bool.eq_false_iff.mpr ha
      simp only [ha_false, Bool.false_eq_true, ↓reduceIte]
      have hdiff := measureReal_inter_add_sdiff (μ := μ) (s := C)
        (measurableSet_caBirthEvent V₀ (n + 1)) (measure_ne_top μ _)
      linarith [h_inter_real]

end CylinderLawBridge

section MainTheoremsAndCorollaries
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

private lemma initial_active_invariants (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    HasPureBirthCylinderLaw (caTrajMeasure G₁ uniformAttachmentFun 0 2)
      (activeVertexFinset G₁ uniformAttachmentFun).card
      (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card
      (caBirthEvent V₀) ∧
    3 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card ∧
    (activeVertexFinset G₁ uniformAttachmentFun).card ≤
      (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card ∧
    (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card ≤
      (activeVertexFinset G₁ uniformAttachmentFun).card *
        ((activeVertexFinset G₁ uniformAttachmentFun).card - 1) / 2 := by
  refine ⟨hasPureBirthCylinderLaw_caBirthEvent G₁ hactive,
    three_le_card_activeVertexFinset_of_two_le G₁
      isZeroAtZeroPosOnIoc_uniformAttachmentFun hactive,
    card_activeVertexFinset_le_card_inter_edgeFinset G₁
      isZeroAtZeroPosOnIoc_uniformAttachmentFun, ?_⟩
  rw [← card_completeEdgeFinset]; exact Finset.card_le_card Finset.inter_subset_left

/-- Eq.: almost surely along uniform CA trajectories,
`Δ_n - Δ_1 = ∑_{j=1}^{n-1} 1_{B_j}` for every `n ≥ 1`. -/
theorem caTotalTrianglesAt_sub_init_ae (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2), ∀ n : ℕ, 1 ≤ n →
      caTotalTrianglesAt V₀ n ω - (G₁.cliqueFinset 3).card =
        ∑ j ∈ Finset.Icc 1 (n - 1), (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω := by
  filter_upwards [ae_mem_validCATraj G₁ hactive] with ω hω n hn
  have h := (validCATraj_cumulative_counts hω (n - 1)).2.2
  rw [Nat.sub_add_cancel hn] at h; omega

/-- Eq.: almost surely along uniform CA trajectories,
`#Ṽ_n - #Ṽ_1 = ∑_{j=1}^{n-1} 1_{B_j}` for every `n ≥ 1`. -/
theorem caCardActiveVerticesAt_sub_init_ae (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2), ∀ n : ℕ, 1 ≤ n →
      (caActiveVerticesAt V₀ n ω).card - (activeVertexFinset G₁ uniformAttachmentFun).card =
        ∑ j ∈ Finset.Icc 1 (n - 1), (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω := by
  filter_upwards [ae_mem_validCATraj G₁ hactive] with ω hω n hn
  have h := (validCATraj_cumulative_counts hω (n - 1)).1
  rw [Nat.sub_add_cancel hn] at h; omega

/-- Eq.: almost surely along uniform CA trajectories,
`Δ_n = #Ṽ_n + (Δ_1 - #Ṽ_1)` for every `n ≥ 1`. -/
theorem caTotalTrianglesAt_eq_card_active_ae (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2), ∀ n : ℕ, 1 ≤ n →
      (caTotalTrianglesAt V₀ n ω : ℤ) =
        ((caActiveVerticesAt V₀ n ω).card : ℤ) +
          (((G₁.cliqueFinset 3).card : ℤ) -
            ((activeVertexFinset G₁ uniformAttachmentFun).card : ℤ)) := by
  filter_upwards [ae_mem_validCATraj G₁ hactive] with ω hω n hn
  have hc := validCATraj_cumulative_counts hω (n - 1)
  rw [Nat.sub_add_cancel hn] at hc
  have h1 : (caActiveVerticesAt V₀ n ω).card = (activeVertexFinset G₁ uniformAttachmentFun).card +
      ∑ j ∈ Finset.Icc 1 (n - 1), (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω := hc.1
  have h2 : caTotalTrianglesAt V₀ n ω = (G₁.cliqueFinset 3).card +
      ∑ j ∈ Finset.Icc 1 (n - 1), (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω := hc.2.2
  omega

/-- Lemma 1 (Eq. (14)): almost surely along CA trajectories,
`0 < p_n(G_k)` for all `1 ≤ k ≤ n`. -/
theorem ca_lem0_stepProb_pos (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2), ∀ k n : ℕ, 1 ≤ k → k ≤ n →
      0 < caStepProb (caActiveVerticesAt V₀ k ω).card (caActiveEdgesAt V₀ k ω).card
        (n - k) := by
  have hv1 := three_le_card_activeVertexFinset_of_two_le G₁
    isZeroAtZeroPosOnIoc_uniformAttachmentFun hactive
  have hve1 := card_activeVertexFinset_le_card_inter_edgeFinset G₁
    isZeroAtZeroPosOnIoc_uniformAttachmentFun
  filter_upwards [ae_mem_validCATraj G₁ hactive] with ω hω k n hk _
  have hc := validCATraj_cumulative_counts hω (k - 1)
  rw [Nat.sub_add_cancel hk] at hc
  exact caStepProb_pos (by omega) (by omega)

/-- Lemma 1 (Eq. (15)): almost surely along CA trajectories,
`p_{n+1}(G_k) < p_n(G_k)` for all `1 ≤ k ≤ n`. -/
theorem ca_lem0_stepProb_strictAnti (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2), ∀ k n : ℕ, 1 ≤ k → k ≤ n →
      caStepProb (caActiveVerticesAt V₀ k ω).card (caActiveEdgesAt V₀ k ω).card
          (n + 1 - k) <
        caStepProb (caActiveVerticesAt V₀ k ω).card (caActiveEdgesAt V₀ k ω).card
          (n - k) := by
  have hv1 := three_le_card_activeVertexFinset_of_two_le G₁
    isZeroAtZeroPosOnIoc_uniformAttachmentFun hactive
  have hve1 := card_activeVertexFinset_le_card_inter_edgeFinset G₁
    isZeroAtZeroPosOnIoc_uniformAttachmentFun
  filter_upwards [ae_mem_validCATraj G₁ hactive] with ω hω k n hk hkn
  have hc := validCATraj_cumulative_counts hω (k - 1)
  rw [Nat.sub_add_cancel hk] at hc
  rw [show n + 1 - k = (n - k) + 1 by omega]
  exact caStepProb_succ_lt (by omega) (by omega)

/-- Lemma 1 (Eq. (16)): almost surely at every step `k ≥ 1`,
`#Ṽ_k - 1 < #(Ẽ_k ∩ E_k)`. -/
theorem ca_lem0_active_handshaking_ae (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2), ∀ k : ℕ, 1 ≤ k →
      (caActiveVerticesAt V₀ k ω).card - 1 < (caActiveEdgesAt V₀ k ω).card := by
  have hv1 := three_le_card_activeVertexFinset_of_two_le G₁
    isZeroAtZeroPosOnIoc_uniformAttachmentFun hactive
  have hve1 := card_activeVertexFinset_le_card_inter_edgeFinset G₁
    isZeroAtZeroPosOnIoc_uniformAttachmentFun
  filter_upwards [ae_mem_validCATraj G₁ hactive] with ω hω k hk
  have hc := validCATraj_cumulative_counts hω (k - 1)
  rw [Nat.sub_add_cancel hk] at hc
  omega

/-- Erratum witness for Lemma 1 (`CA-08.tex:527`): both `twoTrianglesGraph`
(disconnected, `Fin 6`) and `connectedTwoTrianglesGraph` (connected, `Fin 7`) satisfy `#Ṽ₁ = 6 > 3`
and `#(Ẽ₁ ∩ E₁) = 6 ≠ 7 = #Ṽ₁ + 1`, while still satisfying `#(Ẽ₁ ∩ E₁) > #Ṽ₁ - 1`. -/
theorem ca_lem0_erratum_counterexamples :
    ((activeVertexFinset twoTrianglesGraph uniformAttachmentFun).card = 6 ∧
      (completeEdgeFinset (activeVertexFinset twoTrianglesGraph uniformAttachmentFun) ∩
        twoTrianglesGraph.edgeFinset).card = 6 ∧
      (completeEdgeFinset (activeVertexFinset twoTrianglesGraph uniformAttachmentFun) ∩
        twoTrianglesGraph.edgeFinset).card ≠
        (activeVertexFinset twoTrianglesGraph uniformAttachmentFun).card + 1) ∧
    (connectedTwoTrianglesGraph.Connected ∧
      (activeVertexFinset connectedTwoTrianglesGraph uniformAttachmentFun).card = 6 ∧
      (completeEdgeFinset (activeVertexFinset connectedTwoTrianglesGraph uniformAttachmentFun) ∩
        connectedTwoTrianglesGraph.edgeFinset).card = 6 ∧
      (completeEdgeFinset (activeVertexFinset connectedTwoTrianglesGraph uniformAttachmentFun) ∩
        connectedTwoTrianglesGraph.edgeFinset).card ≠
        (activeVertexFinset connectedTwoTrianglesGraph uniformAttachmentFun).card + 1) := by
  refine ⟨⟨card_activeVertexFinset_twoTrianglesGraph, card_active_edges_twoTrianglesGraph, ?_⟩,
    ⟨connected_connectedTwoTrianglesGraph, card_activeVertexFinset_connectedTwoTrianglesGraph,
      card_active_edges_connectedTwoTrianglesGraph, ?_⟩⟩
  · rw [card_activeVertexFinset_twoTrianglesGraph, card_active_edges_twoTrianglesGraph]; decide
  · rw [card_activeVertexFinset_connectedTwoTrianglesGraph,
      card_active_edges_connectedTwoTrianglesGraph]; decide

/-- Lemma 2 (Eq. (17)): non-strict inequality
`P(B_n | B_1 ∩ ... ∩ B_{n-1}) ≤ P(B_n)` for all `n ≥ 2`. -/
theorem ca_lem2_cond_le_prob (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) {n : ℕ} (hn : 2 ≤ n) :
    (ProbabilityTheory.cond (caTrajMeasure G₁ uniformAttachmentFun 0 2)
        (⋂ j : Fin (n - 1), caBirthEvent V₀ (j.1 + 1))).real (caBirthEvent V₀ n) ≤
      (caTrajMeasure G₁ uniformAttachmentFun 0 2).real (caBirthEvent V₀ n) := by
  obtain ⟨hB, hv, hve, he⟩ := initial_active_invariants G₁ hactive
  exact (hB.cond_eq_caStepProb hv hve (by omega)).trans_le
    (hB.caStepProb_le_measureReal hv hve he hn)

/-- Lemma 2 (Eq. (17)): strict inequality
`P(B_n | B_1 ∩ ... ∩ B_{n-1}) < P(B_n)` for `n ≥ 2` whenever `n ≥ 3` or `G₁[Ṽ₁]` is incomplete. -/
theorem ca_lem2_cond_lt_prob (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) {n : ℕ} (hn : 2 ≤ n)
    (hstrict : 3 ≤ n ∨
      (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card <
        (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun)).card) :
    (ProbabilityTheory.cond (caTrajMeasure G₁ uniformAttachmentFun 0 2)
        (⋂ j : Fin (n - 1), caBirthEvent V₀ (j.1 + 1))).real (caBirthEvent V₀ n) <
      (caTrajMeasure G₁ uniformAttachmentFun 0 2).real (caBirthEvent V₀ n) := by
  obtain ⟨hB, hv, hve, he⟩ := initial_active_invariants G₁ hactive
  rw [card_completeEdgeFinset] at hstrict
  exact hB.cond_lt_measureReal hv hve he hn hstrict

/-- Erratum witness for Lemma 2 (`CA-08.tex:551`): on `G₁ = triangleInitialGraph`
(`K₃`) at `n = 2`, both `P(B₂ | B₁)` and `P(B₂)` equal `5 / 6`. -/
theorem ca_lem2_erratum_equality_at_two :
    (ProbabilityTheory.cond (caTrajMeasure triangleInitialGraph uniformAttachmentFun 0 2)
      (⋂ j : Fin 1, caBirthEvent (Fin 3) (j.1 + 1))).real (caBirthEvent (Fin 3) 2) = 5 / 6 ∧
    (caTrajMeasure triangleInitialGraph uniformAttachmentFun 0 2).real
      (caBirthEvent (Fin 3) 2) = 5 / 6 := by
  have hact : 2 ≤ (activeVertexFinset triangleInitialGraph uniformAttachmentFun).card := by
    rw [card_activeVertexFinset_triangleInitialGraph]; decide
  have hB := hasPureBirthCylinderLaw_caBirthEvent triangleInitialGraph hact
  have hv := three_le_card_activeVertexFinset_of_two_le triangleInitialGraph
    isZeroAtZeroPosOnIoc_uniformAttachmentFun hact
  have hve := card_activeVertexFinset_le_card_inter_edgeFinset triangleInitialGraph
    isZeroAtZeroPosOnIoc_uniformAttachmentFun
  refine ⟨?_, ?_⟩
  · rw [hB.cond_eq_caStepProb (n := 2) hv hve (by decide),
      card_activeVertexFinset_triangleInitialGraph,
      card_active_edges_triangleInitialGraph, caStepProb_def]; norm_num
  · rw [hB.measureReal_eq_caIterProb (by decide), card_activeVertexFinset_triangleInitialGraph,
      card_active_edges_triangleInitialGraph]
    simp [caIterProb_succ, caStepProb_def]; norm_num

/-- Lemma 3 (Fristedt–Gray p. 79): pairwise negatively correlated second
Borel–Cantelli lemma for `1`-indexed event sequences. -/
theorem ca_lem3_borel_cantelli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : ℕ → Set Ω} (hC : ∀ n, 1 ≤ n → MeasurableSet (C n))
    (hneg : ∀ ⦃u v : ℕ⦄, 1 ≤ u → 1 ≤ v → u ≠ v → P.real (C u ∩ C v) ≤ P.real (C u) * P.real (C v))
    (hdiv : ¬ Summable (fun n : ℕ ↦ P.real (C (n + 1)))) :
    P.real (Filter.limsup C Filter.atTop) = 1 :=
  measureReal_limsup_eq_one_of_pairwise_neg_corr_one_based hC hneg hdiv

/-- Lemma 4 (Eq. (18)): pairwise negative correlation
`P(B_u ∩ B_v) ≤ P(B_u) P(B_v)` for all `1 ≤ u, v` with `u ≠ v`. -/
theorem ca_lem4_pairwise_neg_corr (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) {u v : ℕ} (hu : 1 ≤ u)
    (hv1 : 1 ≤ v) (huv : u ≠ v) :
    (caTrajMeasure G₁ uniformAttachmentFun 0 2).real (caBirthEvent V₀ u ∩ caBirthEvent V₀ v) ≤
      (caTrajMeasure G₁ uniformAttachmentFun 0 2).real (caBirthEvent V₀ u) *
        (caTrajMeasure G₁ uniformAttachmentFun 0 2).real (caBirthEvent V₀ v) := by
  obtain ⟨hB, hv, hve, he⟩ := initial_active_invariants G₁ hactive
  exact hB.pairwise_neg_corr hv hve he hu hv1 huv

/-- Erratum witness for Lemma 4 (Eq. (21), `CA-08.tex:615`): on `G₁ = quadDiagGraph`
(`v₁ = 4, e₁ = 5`) at `n = 1, k = 2`, the unnormalized RHS of Eq. (21) equals
`113 / 180` whereas the true conditional probability `P(B₃ | B₁)` equals `63 / 100`. -/
theorem ca_lem4_erratum_counterexample :
    let p₀ := caStepProb 4 5 0
    let p₁ := caStepProb 4 5 1
    let p₂ := caStepProb 4 5 2
    let jTerm := p₂ * (p₀ * p₁) + p₁ * (p₀ * (1 - p₁))
    let rhsUnnorm := jTerm + p₂ * ((1 - p₀) * p₀) + p₁ * ((1 - p₀) * (1 - p₀))
    let condTrue := p₂ * p₁ + p₁ * (1 - p₁)
    rhsUnnorm = 113 / 180 ∧ condTrue = 63 / 100 ∧
      (ProbabilityTheory.cond (caTrajMeasure quadDiagGraph uniformAttachmentFun 0 2)
        (caBirthEvent (Fin 4) 1)).real (caBirthEvent (Fin 4) 3) = condTrue ∧
      rhsUnnorm ≠ condTrue := by
  have h6 : (4 * (4 - 1) / 2 : ℕ) = 6 := by decide
  have hact : 2 ≤ (activeVertexFinset quadDiagGraph uniformAttachmentFun).card := by
    rw [card_activeVertexFinset_quadDiagGraph]; decide
  have hB := hasPureBirthCylinderLaw_caBirthEvent quadDiagGraph hact
  rw [card_activeVertexFinset_quadDiagGraph, card_active_edges_quadDiagGraph] at hB
  let μ := caTrajMeasure quadDiagGraph uniformAttachmentFun 0 2
  let B := caBirthEvent (Fin 4)
  have hB1_eq : B 1 = ⋂ j : Fin 1, if (![true] : Fin 1 → Bool) j then B (j.1 + 1)
      else (B (j.1 + 1))ᶜ := by
    ext ω; simp [B]
  have hB1_prob : μ.real (B 1) = caStepProb 4 5 0 := by
    rw [hB1_eq, hB.2 1 ![true]]; simp
  have hB13_eq : B 1 ∩ B 3 =
      (⋂ j : Fin 3, if (![true, true, true] : Fin 3 → Bool) j then B (j.1 + 1)
        else (B (j.1 + 1))ᶜ) ∪
      (⋂ j : Fin 3, if (![true, false, true] : Fin 3 → Bool) j then B (j.1 + 1)
        else (B (j.1 + 1))ᶜ) := by
    ext ω; simp [Fin.forall_fin_succ, B]; tauto
  have hdisj : Disjoint
      (⋂ j : Fin 3, if (![true, true, true] : Fin 3 → Bool) j then B (j.1 + 1)
        else (B (j.1 + 1))ᶜ)
      (⋂ j : Fin 3, if (![true, false, true] : Fin 3 → Bool) j then B (j.1 + 1)
        else (B (j.1 + 1))ᶜ) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have h1' := Set.mem_iInter.mp h1 1
    have h2' := Set.mem_iInter.mp h2 1
    change ω ∈ B 2 at h1'
    change ω ∈ (B 2)ᶜ at h2'
    exact h2' h1'
  have hm2 : MeasurableSet (⋂ j : Fin 3, if (![true, false, true] : Fin 3 → Bool) j then
      B (j.1 + 1) else (B (j.1 + 1))ᶜ) :=
    MeasurableSet.iInter fun j ↦ by
      fin_cases j
      · exact measurableSet_caBirthEvent _ _
      · exact (measurableSet_caBirthEvent _ _).compl
      · exact measurableSet_caBirthEvent _ _
  have hB13_prob : μ.real (B 1 ∩ B 3) =
      caStepProb 4 5 0 * (caStepProb 4 5 2 * caStepProb 4 5 1 +
        caStepProb 4 5 1 * (1 - caStepProb 4 5 1)) := by
    rw [hB13_eq, measureReal_union (μ := μ) hdisj hm2, hB.2 3 ![true, true, true],
      hB.2 3 ![true, false, true]]
    have h1 : (∏ j : Fin 3, if (![true, true, true] : Fin 3 → Bool) j then
        caStepProb 4 5 #(Finset.univ.filter fun i : Fin 3 ↦
          i < j ∧ ![true, true, true] i = true)
        else 1 - caStepProb 4 5 #(Finset.univ.filter fun i : Fin 3 ↦
          i < j ∧ ![true, true, true] i = true)) =
        caStepProb 4 5 0 * caStepProb 4 5 1 * caStepProb 4 5 2 := by
      simp only [Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ↓reduceIte]
      rw [show #(Finset.univ.filter fun i : Fin 3 ↦
            i < 0 ∧ ![true, true, true] i = true) = 0 by decide,
        show #(Finset.univ.filter fun i : Fin 3 ↦
            i < 1 ∧ ![true, true, true] i = true) = 1 by decide,
        show #(Finset.univ.filter fun i : Fin 3 ↦
            i < 2 ∧ ![true, true, true] i = true) = 2 by decide]
    have h2 : (∏ j : Fin 3, if (![true, false, true] : Fin 3 → Bool) j then
        caStepProb 4 5 #(Finset.univ.filter fun i : Fin 3 ↦
          i < j ∧ ![true, false, true] i = true)
        else 1 - caStepProb 4 5 #(Finset.univ.filter fun i : Fin 3 ↦
          i < j ∧ ![true, false, true] i = true)) =
        caStepProb 4 5 0 * (1 - caStepProb 4 5 1) * caStepProb 4 5 1 := by
      simp only [Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ↓reduceIte, Bool.false_eq_true]
      rw [show #(Finset.univ.filter fun i : Fin 3 ↦
            i < 0 ∧ ![true, false, true] i = true) = 0 by decide,
        show #(Finset.univ.filter fun i : Fin 3 ↦
            i < 1 ∧ ![true, false, true] i = true) = 1 by decide,
        show #(Finset.univ.filter fun i : Fin 3 ↦
            i < 2 ∧ ![true, false, true] i = true) = 1 by decide]
    rw [h1, h2]; ring
  have hcond : (ProbabilityTheory.cond μ (B 1)).real (B 3) =
      caStepProb 4 5 2 * caStepProb 4 5 1 + caStepProb 4 5 1 * (1 - caStepProb 4 5 1) := by
    rw [measureReal_def, cond_apply (measurableSet_caBirthEvent _ 1) μ (B 3),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      hB13_prob, hB1_prob]
    have hp0 : caStepProb 4 5 0 ≠ 0 := by simp [caStepProb_def, h6]
    field_simp [hp0]
  dsimp only
  refine ⟨?_, ?_, hcond, ?_⟩ <;> · simp only [caStepProb_def]; rw [h6]; norm_num

/-- Theorem 1 (Eq. (7)): for every finite initial graph `G₁` with
`2 ≤ #(activeVertexFinset G₁ uniformAttachmentFun)` (`#Ṽ₁ ≥ 2`), the total triangle count
`Δ_n` diverges to `+∞` almost surely as `n → ∞`. -/
theorem ca_main_totalTriangles_tendsto_atTop_ae (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2),
      Filter.Tendsto (fun n ↦ caTotalTrianglesAt V₀ n ω) Filter.atTop Filter.atTop := by
  obtain ⟨hB, hv, hve, he⟩ := initial_active_invariants G₁ hactive
  filter_upwards [hB.ae_frequently_mem hv hve he, caTotalTrianglesAt_sub_init_ae G₁ hactive] with
    ω hfreq hsub
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hreach : ∀ k : ℕ, ∃ N : ℕ,
      k ≤ ∑ j ∈ Finset.Icc 1 N, (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω := by
    intro k; induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨m, hm1, hmB⟩ := Filter.frequently_atTop.mp hfreq (max N 1 + 1)
      refine ⟨m, ?_⟩
      have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      have hsubIcc : Finset.Icc 1 N ⊆ Finset.Icc 1 (m - 1) := fun x hx ↦ by
        simp only [Finset.mem_Icc] at hx ⊢; omega
      rw [hIcc, Finset.sum_insert hnotMem, Set.indicator_of_mem hmB]
      have hmono := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j ↦ (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω)
        hsubIcc fun _ _ _ ↦ Nat.zero_le _
      omega
  obtain ⟨N, hN⟩ := hreach M
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hsubIcc : Finset.Icc 1 N ⊆ Finset.Icc 1 (n - 1) := fun x hx ↦ by
    simp only [Finset.mem_Icc] at hx ⊢; omega
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun j ↦ (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω)
    hsubIcc fun _ _ _ ↦ Nat.zero_le _
  have hdiff := hsub n (by omega)
  omega

/-- Corollary 1: under the hypotheses of Theorem 1, the active
vertex count `#Ṽ_n` diverges to `+∞` almost surely as `n → ∞`. -/
theorem ca_cor0_card_activeVertices_tendsto_atTop_ae (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2),
      Filter.Tendsto (fun n ↦ (caActiveVerticesAt V₀ n ω).card) Filter.atTop Filter.atTop := by
  filter_upwards [ca_main_totalTriangles_tendsto_atTop_ae G₁ hactive,
    caTotalTrianglesAt_eq_card_active_ae G₁ hactive] with ω hT heq
  rw [Filter.tendsto_atTop_atTop] at hT ⊢
  intro M
  obtain ⟨N, hN⟩ := hT (M + (G₁.cliqueFinset 3).card)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have h1 := hN n (le_trans (le_max_left N 1) hn)
  have h2 := heq n (le_trans (le_max_right N 1) hn)
  omega

/-- Corollary 2 (Eq. (8)): for every `n ≥ 2`,
`E[Δ_n] - Δ_1 > (#(Ẽ_1 ∩ E_1) / (3 #Ẽ_1)) * ln(n - 1)`. -/
theorem ca_cor_expectation_totalTriangles_gt_log (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) {n : ℕ} (hn : 2 ≤ n) :
    (((completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card : ℝ) /
        (3 * ((completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun)).card : ℝ))) *
      Real.log ((n : ℝ) - 1) <
      (∫ ω, (caTotalTrianglesAt V₀ n ω : ℝ) ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2)) -
        ((G₁.cliqueFinset 3).card : ℝ) := by
  let μ := caTrajMeasure G₁ uniformAttachmentFun 0 2
  obtain ⟨hB, hv, hve, he⟩ := initial_active_invariants G₁ hactive
  have hae_eq : ∀ᵐ ω ∂μ, (caTotalTrianglesAt V₀ n ω : ℝ) - ((G₁.cliqueFinset 3).card : ℝ) =
      ∑ j ∈ Finset.Icc 1 (n - 1), (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [ae_mem_validCATraj G₁ hactive] with ω hω
    have hc := (validCATraj_cumulative_counts hω (n - 1)).2.2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hc
    have hcast : (caTotalTrianglesAt V₀ n ω : ℝ) = ((G₁.cliqueFinset 3).card : ℝ) +
        ((∑ j ∈ Finset.Icc 1 (n - 1),
          (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hind_cast : ∀ j : ℕ,
        (((caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) =
          (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℝ)) ω := fun j ↦ by
      by_cases hj : ω ∈ caBirthEvent V₀ j <;> simp [hj]
    rw [hcast, Nat.cast_sum]
    simp_rw [hind_cast]
    ring
  have hint_const : (∫ _, ((G₁.cliqueFinset 3).card : ℝ) ∂μ) = ((G₁.cliqueFinset 3).card : ℝ) := by
    simp only [integral_const, probReal_univ, one_smul]
  have hint_ind : ∀ j : ℕ, Integrable ((caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℝ))) μ :=
    fun j ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_caBirthEvent V₀ j)
  have hsum_int : ∀ S : Finset ℕ,
      Integrable (fun ω ↦ ∑ j ∈ S, (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℝ)) ω) μ ∧
      (∫ ω, ∑ j ∈ S, (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
        ∑ j ∈ S, μ.real (caBirthEvent V₀ j) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      simp
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ⟨(hint_ind a).add ih.1, ?_⟩
      rw [integral_add (hint_ind a) ih.1, ih.2,
        integral_indicator_const (1 : ℝ) (measurableSet_caBirthEvent V₀ a), smul_eq_mul, mul_one]
  have hint_eq : (∫ ω, (caTotalTrianglesAt V₀ n ω : ℝ) ∂μ) - ((G₁.cliqueFinset 3).card : ℝ) =
      ∑ j ∈ Finset.Icc 1 (n - 1), μ.real (caBirthEvent V₀ j) := by
    rw [← hint_const, ← integral_sub
      ((Integrable.congr ((hsum_int (Finset.Icc 1 (n - 1))).1.add (integrable_const _))
        (hae_eq.mono fun ω hω ↦ by dsimp; linarith)))
      (integrable_const _), integral_congr_ae hae_eq, (hsum_int (Finset.Icc 1 (n - 1))).2]
  rw [hint_eq, card_completeEdgeFinset]
  exact hB.sum_measureReal_gt_log hv hve he hn

/-- Eq. (26) (`CA-08.tex:726`) non-strict bound: for all `n ≥ 3`,
`(#(Ẽ₁ ∩ E₁) + 2(n - 1)) / (n #Ẽ₁ + (n - 1)(n - 2) / 2) ≤ p_n(G₁)`. -/
theorem ca_c11a_le {v₁ e₁ n : ℕ} (hv : 3 ≤ v₁) (hn : 3 ≤ n) :
    ((e₁ : ℝ) + 2 * ((n : ℝ) - 1)) /
        ((n : ℝ) * ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) ≤
      caStepProb v₁ e₁ (n - 1) := by
  rw [caStepProb_def]; set E₀ : ℕ := v₁ * (v₁ - 1) / 2
  have hE0_ge_v1 : v₁ ≤ E₀ := by
    have h2 := two_mul_pred_div_two' v₁
    have hmul : v₁ * 2 ≤ v₁ * (v₁ - 1) := Nat.mul_le_mul_left v₁ (by omega : 2 ≤ v₁ - 1)
    dsimp only [E₀] at h2 ⊢; omega
  have : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast (by omega : 0 < E₀)
  have : (0 : ℝ) ≤ (e₁ : ℝ) := Nat.cast_nonneg e₁
  have : (0 : ℝ) < (v₁ : ℝ) := by exact_mod_cast (by omega : 0 < v₁)
  have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have : (v₁ : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast hE0_ge_v1
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hden_pos : 0 < (E₀ : ℝ) + ((n - 1 : ℕ) : ℝ) * (v₁ : ℝ) +
      ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) / 2 := by rw [hn1]; nlinarith
  have hnum_nonneg : 0 ≤ (e₁ : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) := by positivity
  rw [← hn1]; refine div_le_div_of_nonneg_left hnum_nonneg hden_pos ?_; rw [hn1]; nlinarith

/-- Eq. (26) (`CA-08.tex:726`) strict bound whenever `#Ṽ₁ ≥ 4` and `n ≥ 3`. -/
theorem ca_c11a_strict_of_four_le {v₁ e₁ n : ℕ} (hv : 4 ≤ v₁) (hn : 3 ≤ n) :
    ((e₁ : ℝ) + 2 * ((n : ℝ) - 1)) /
        ((n : ℝ) * ((v₁ * (v₁ - 1) / 2 : ℕ) : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) <
      caStepProb v₁ e₁ (n - 1) := by
  rw [caStepProb_def]; set E₀ : ℕ := v₁ * (v₁ - 1) / 2
  have hE0_gt_v1 : v₁ < E₀ := by
    have h2 := two_mul_pred_div_two' v₁
    have hmul : v₁ * 3 ≤ v₁ * (v₁ - 1) := Nat.mul_le_mul_left v₁ (by omega : 3 ≤ v₁ - 1)
    dsimp only [E₀] at h2 ⊢; omega
  have : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast (by omega : 0 < E₀)
  have : (0 : ℝ) ≤ (e₁ : ℝ) := Nat.cast_nonneg e₁
  have : (0 : ℝ) < (v₁ : ℝ) := by exact_mod_cast (by omega : 0 < v₁)
  have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have : (v₁ : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE0_gt_v1
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hden_pos : 0 < (E₀ : ℝ) + ((n - 1 : ℕ) : ℝ) * (v₁ : ℝ) +
      ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) / 2 := by rw [hn1]; nlinarith
  have hnum_pos : 0 < (e₁ : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) := by rw [hn1]; linarith
  rw [← hn1]
  refine div_lt_div_of_pos_left hnum_pos hden_pos ?_; rw [hn1]; nlinarith

/-- Erratum witness for Eq. (26) (`CA-08.tex:726`): when `#Ṽ₁ = 3` (`#Ẽ₁ = 3`), both
sides of Eq. (26) are equal for every `n ≥ 1`. -/
theorem ca_c11a_erratum_equality_on_triangle {e₁ n : ℕ} (hn : 1 ≤ n) :
    ((e₁ : ℝ) + 2 * ((n : ℝ) - 1)) /
        ((n : ℝ) * ((3 * (3 - 1) / 2 : ℕ) : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) =
      caStepProb 3 e₁ (n - 1) := by
  rw [caStepProb_def]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn1]; congr 1; norm_num; ring

end MainTheoremsAndCorollaries

section NonVacuity

/-- Non-vacuity instantiation of Theorem 1 on
`G₁ = triangleInitialGraph` (`K₃`). -/
theorem nonvacuous_ca_main_triangleInitialGraph :
    ∀ᵐ ω ∂(caTrajMeasure triangleInitialGraph uniformAttachmentFun 0 2),
      Filter.Tendsto (fun n ↦ caTotalTrianglesAt (Fin 3) n ω) Filter.atTop Filter.atTop :=
  ca_main_totalTriangles_tendsto_atTop_ae triangleInitialGraph
    (by rw [card_activeVertexFinset_triangleInitialGraph]; decide)

/-- Non-vacuity instantiation of Theorem 1 on `G₁ = quadDiagGraph` (Example 1). -/
theorem nonvacuous_ca_main_quadDiagGraph :
    ∀ᵐ ω ∂(caTrajMeasure quadDiagGraph uniformAttachmentFun 0 2),
      Filter.Tendsto (fun n ↦ caTotalTrianglesAt (Fin 4) n ω) Filter.atTop Filter.atTop :=
  ca_main_totalTriangles_tendsto_atTop_ae quadDiagGraph
    (by rw [card_activeVertexFinset_quadDiagGraph]; decide)

end NonVacuity

end Papers.arxiv_2401_11548
