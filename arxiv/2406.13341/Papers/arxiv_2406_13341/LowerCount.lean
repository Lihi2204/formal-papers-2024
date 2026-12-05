module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13341.ProcessAndProb

/-!
# Candidate Quadruple Counting, Ratios, and Sum Domination

Formalizes Sections 3 and 5 of Kang, Missethan, and Schmid
(*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`):

1. **Symmetry of `phiProb`**:
   `prob_internallySpannedEvent_projSubcube` equates the internal-spanning probability of any
   projection `H` of dimension `m` with `phiProb k p m`.
2. **Candidate quadruple count and Case-1 counterexample**:
   `lem_U_count` computes `U_count n k H t l i j d` explicitly on `admissibleIndices`, and
   `lem_U_count_literal_false` exhibits the `Q_2` counterexample to the literal `i + d < ℓ`
   admissibility condition.
3. **Ratio estimates**:
   `cSeq_pos`, `cSeq_mono_of_one_le`, `cSeq_div_le`, `Phi_pos`, `lem_ratio_Phi_estimate`, and
   `Phi_succ_div_le_mul_k_minus_one`.
-/

public section

open Finset Filter Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Topology

namespace Papers.arxiv_2406_13341

section SymmetryOfPhi

private noncomputable def projSubcubeEquiv {n k : ℕ} (free : Finset (Fin n))
    (base : Fin n → Fin k) :
    ↥(projSubcube free base : Set (Fin n → Fin k)) ≃ (Fin free.card → Fin k) :=
  let eFree : ↥free ≃ Fin free.card := free.equivFin
  { toFun := fun x r ↦ x.1 (eFree.symm r).1
    invFun := fun y ↦
      ⟨fun i ↦ if hi : i ∈ free then y (eFree ⟨i, hi⟩) else base i, by
        rw [Finset.mem_coe, mem_projSubcube]
        intro i hi
        simp [hi]⟩
    left_inv := fun ⟨x, hx⟩ ↦ by
      ext i
      rw [Finset.mem_coe, mem_projSubcube] at hx
      by_cases hi : i ∈ free
      · have hsymm : eFree.symm (eFree ⟨i, hi⟩) = ⟨i, hi⟩ := eFree.symm_apply_apply ⟨i, hi⟩
        simp [hi, hsymm]
      · simp [hi, hx i hi]
    right_inv := fun y ↦ by
      ext r
      have hr : (eFree.symm r).1 ∈ free := (eFree.symm r).2
      have happly : eFree ⟨(eFree.symm r).1, hr⟩ = r := eFree.apply_symm_apply r
      simp [hr, happly] }

private noncomputable def projSubcubeIso {n k : ℕ} (free : Finset (Fin n))
    (base : Fin n → Fin k) :
    ((uniformHammingGraph n k).induce (projSubcube free base : Set (Fin n → Fin k))) ≃g
      uniformHammingGraph free.card k :=
  let eFree : ↥free ≃ Fin free.card := free.equivFin
  let eqv := projSubcubeEquiv free base
  { toEquiv := eqv
    map_rel_iff' := by
      intro ⟨x, hx⟩ ⟨y, hy⟩
      rw [Finset.mem_coe, mem_projSubcube] at hx hy
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, uniformHammingGraph_adj]
      have heqv : ∀ (z : ↥(projSubcube free base : Set (Fin n → Fin k))) (r : Fin free.card),
          eqv z r = z.1 (eFree.symm r).1 := fun _ _ ↦ rfl
      constructor
      · rintro ⟨r, hne, hrest⟩
        refine ⟨(eFree.symm r).1, hne, fun j hj ↦ ?_⟩
        by_cases hjf : j ∈ free
        · have hrj : eFree ⟨j, hjf⟩ ≠ r := fun h ↦ hj
            (congrArg (fun z : ↥free ↦ z.1) (eFree.symm_apply_eq.mpr h.symm)).symm
          have h1 := hrest (eFree ⟨j, hjf⟩) hrj
          rw [heqv, heqv, eFree.symm_apply_apply] at h1
          exact h1
        · exact (hx j hjf).trans (hy j hjf).symm
      · rintro ⟨i, hne, hrest⟩
        have hif : i ∈ free := by
          by_contra hni
          exact hne ((hx i hni).trans (hy i hni).symm)
        refine ⟨eFree ⟨i, hif⟩, ?_, fun s hs ↦ ?_⟩
        · rw [heqv, heqv, eFree.symm_apply_apply]
          exact hne
        · rw [heqv, heqv]
          refine hrest (eFree.symm s).1 fun hEq ↦ hs ?_
          have hsub : (⟨i, hif⟩ : ↥free) = eFree.symm s := Subtype.ext hEq.symm
          exact (eFree.eq_symm_apply.mp hsub).symm }

private lemma neighborBootstrapStep_induce_projSubcube {n k : ℕ} (free : Finset (Fin n))
    (base : Fin n → Fin k) (B : Finset ↥(projSubcube free base : Set (Fin n → Fin k))) :
    let H := projSubcube free base
    let G := uniformHammingGraph n k
    ((G.induce (H : Set (Fin n → Fin k))).neighborBootstrapStep 2 B).map
        (Function.Embedding.subtype _) =
      G.neighborBootstrapStep 2 (B.map (Function.Embedding.subtype _)) := by
  classical
  intro H G
  let ι : ↥(H : Set (Fin n → Fin k)) ↪ (Fin n → Fin k) := Function.Embedding.subtype _
  ext v
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_coe,
    mem_neighborBootstrapStep]
  by_cases hv : v ∈ H
  · constructor
    · rintro ⟨u, huH, huStep, rfl⟩
      rcases huStep with huB | hdeg
      · exact Or.inl ⟨u, huH, huB, rfl⟩
      · refine Or.inr (hdeg.trans (Finset.card_le_card_of_injOn (fun w ↦ w.1) ?_ ?_))
        · intro w hw
          rw [Finset.mem_coe, Finset.mem_filter] at hw ⊢
          refine ⟨Finset.mem_map.mpr ⟨w, hw.1, rfl⟩, hw.2⟩
        · intro w₁ _ w₂ _ h
          exact Subtype.ext h
    · intro hvStep
      refine ⟨v, hv, ?_, rfl⟩
      rcases hvStep with ⟨u, _, huB, rfl⟩ | hdeg
      · exact Or.inl huB
      · refine Or.inr (hdeg.trans (Finset.card_le_card_of_injOn
          (fun w ↦ if hw : w ∈ H then ⟨w, hw⟩ else ⟨v, hv⟩) ?_ ?_))
        · intro w hw
          rw [Finset.mem_coe, Finset.mem_filter] at hw ⊢
          obtain ⟨w', hw'B, rfl⟩ := Finset.mem_map.mp hw.1
          dsimp only [Function.Embedding.coe_subtype] at hw ⊢
          rw [dite_eq_left (Finset.mem_coe.mp w'.2)]
          exact ⟨hw'B, hw.2⟩
        · intro w₁ hw₁ w₂ hw₂ hEq
          rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
          obtain ⟨w₁', _, rfl⟩ := Finset.mem_map.mp hw₁.1
          obtain ⟨w₂', _, rfl⟩ := Finset.mem_map.mp hw₂.1
          dsimp only [Function.Embedding.coe_subtype] at hEq ⊢
          rw [dite_eq_left (Finset.mem_coe.mp w₁'.2),
            dite_eq_left (Finset.mem_coe.mp w₂'.2)] at hEq
          exact congrArg Subtype.val hEq
  · constructor
    · rintro ⟨u, huH, _, rfl⟩
      exact (hv huH).elim
    · rintro (⟨u, huH, _, rfl⟩ | hdeg)
      · exact (hv huH).elim
      · exfalso
        have hsub : {w ∈ B.map ι | G.Adj v w} ⊆ {w ∈ H | G.Adj v w} := by
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          obtain ⟨w', _, rfl⟩ := Finset.mem_map.mp hw.1
          exact ⟨Finset.mem_coe.mp w'.2, hw.2⟩
        have hlt : #{w ∈ H | G.Adj v w} < 2 :=
          (isBpClosed_iff_forall_lt.mp (lem_projclosed (isProjection_projSubcube free base))) v hv
        have hle : #{w ∈ B.map ι | G.Adj v w} ≤ #{w ∈ H | G.Adj v w} := Finset.card_le_card hsub
        change 2 ≤ #{w ∈ B.map ι | G.Adj v w} at hdeg
        omega

private lemma neighborBootstrapSet_induce_projSubcube {n k : ℕ} (free : Finset (Fin n))
    (base : Fin n → Fin k) (B : Finset ↥(projSubcube free base : Set (Fin n → Fin k))) (t : ℕ) :
    let H := projSubcube free base
    let G := uniformHammingGraph n k
    ((G.induce (H : Set (Fin n → Fin k))).neighborBootstrapSet 2 B t).map
        (Function.Embedding.subtype _) =
      G.neighborBootstrapSet 2 (B.map (Function.Embedding.subtype _)) t := by
  intro H G
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [neighborBootstrapSet_succ, neighborBootstrapSet_succ,
      neighborBootstrapStep_induce_projSubcube, ih]

/-- **Symmetry of `phiProb`**: for `2 ≤ k` and any projection
`H` of `uniformHammingGraph n k`, the probability that `H` is internally spanned equals
`phiProb k p (projDim H)`. -/
theorem prob_internallySpannedEvent_projSubcube {n k : ℕ} (hk : 2 ≤ k) (p : unitInterval)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) :
    (bernoulliHomMeasure (Fin n → Fin k) p).real
      (internallySpannedEvent (uniformHammingGraph n k) 2 H) = phiProb k p (projDim H) := by
  classical
  rw [isProjection_iff] at hH
  obtain ⟨free, base, rfl⟩ := hH
  rw [projDim_projSubcube hk free base, phiProb_def, percolatesProb_def]
  let V := Fin n → Fin k
  let Hset : Set V := (projSubcube free base : Set V)
  let G := uniformHammingGraph n k
  let φ := projSubcubeIso free base
  let f : (V → Bool) → ((Fin free.card → Fin k) → Bool) :=
    fun ω ↦ MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) φ.toEquiv (Hset.domRestrict ω)
  have hmp_split : MeasurePreserving (splitSetMeasurableEquiv Hset) (bernoulliHomMeasure V p)
      ((bernoulliHomMeasure Hset p).prod (bernoulliHomMeasure (Hsetᶜ : Set V) p)) := by
    simpa [bernoulliHomMeasure_def] using
      measurePreserving_splitSetMeasurableEquiv (fun _ : V ↦ p) Hset
  have hmp_fst : MeasurePreserving Prod.fst
      ((bernoulliHomMeasure Hset p).prod (bernoulliHomMeasure (Hsetᶜ : Set V) p))
      (bernoulliHomMeasure Hset p) := measurePreserving_fst
  have hmp_congr : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) φ.toEquiv)
      (bernoulliHomMeasure Hset p) (bernoulliHomMeasure (Fin free.card → Fin k) p) := by
    refine ⟨(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) φ.toEquiv).measurable, ?_⟩
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ : Fin free.card → Fin k ↦ p) φ.toEquiv
  have hmp_f : MeasurePreserving f (bernoulliHomMeasure V p)
      (bernoulliHomMeasure (Fin free.card → Fin k) p) :=
    hmp_congr.comp (hmp_fst.comp hmp_split)
  have hevent : internallySpannedEvent G 2 (projSubcube free base) =
      f ⁻¹' percolatesEvent (uniformHammingGraph free.card k) 2 := by
    ext ω
    rw [mem_internallySpannedEvent, Set.mem_preimage, mem_percolatesEvent, isInternallySpanned_iff]
    let ωH : ↥Hset → Bool := Hset.domRestrict ω
    let ι : ↥Hset ↪ V := Function.Embedding.subtype _
    have hinf_map : (infectedSet ωH).map ι = infectedSet ω ∩ projSubcube free base := by
      ext v
      simp only [Finset.mem_map, Subtype.exists, Finset.mem_coe, mem_infectedSet, Finset.mem_inter,
        ωH, Hset, Set.domRestrict_apply, ι, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨u, huH, huω, huv⟩ ↦ ⟨huv ▸ huω, huv ▸ huH⟩,
        fun ⟨hvω, hvH⟩ ↦ ⟨v, hvH, hvω, rfl⟩⟩
    have hinf_congr : infectedSet (f ω) = (infectedSet ωH).map φ.toEquiv.toEmbedding := by
      ext y
      obtain ⟨x, rfl⟩ := φ.toEquiv.surjective y
      have hfx : f ω (φ.toEquiv x) = ωH x := by
        dsimp only [f]
        rw [MeasurableEquiv.coe_piCongrLeft]
        exact Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) φ.toEquiv ωH x
      simp only [mem_infectedSet, Finset.mem_map, Equiv.toEmbedding_apply, hfx,
        EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    have hcard_le : Fintype.card ↥Hset ≤ Fintype.card V :=
      Fintype.card_le_of_injective Subtype.val Subtype.coe_injective
    have hbp_map : (bpClosure (G.induce Hset) 2 (infectedSet ωH)).map ι =
        bpClosure G 2 (infectedSet ω ∩ projSubcube free base) := by
      rw [← neighborBootstrapSet_eq_bpClosure_of_le (G.induce Hset) 2 (infectedSet ωH) hcard_le,
        bpClosure_def G, neighborBootstrapSet_induce_projSubcube, hinf_map]
    have huniv_map : (Finset.univ : Finset ↥Hset).map ι = projSubcube free base := by
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Subtype.exists, ι,
        Function.Embedding.coe_subtype, Hset, Finset.mem_coe]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
    have hEq_iff : projSubcube free base = bpClosure G 2 (infectedSet ω ∩ projSubcube free base) ↔
        bpClosure (G.induce Hset) 2 (infectedSet ωH) = Finset.univ := by
      nth_rw 1 [← huniv_map]
      rw [← hbp_map, eq_comm]
      exact (Finset.map_injective ι).eq_iff
    rw [hEq_iff, ← isNeighborPercolating_iff_bpClosure_eq_univ,
      ← φ.isNeighborPercolating_iff, ← hinf_congr]
  have hmeas : NullMeasurableSet (percolatesEvent (uniformHammingGraph free.card k) 2)
      (bernoulliHomMeasure (Fin free.card → Fin k) p) :=
    (Set.Countable.measurableSet (Set.to_countable _)).nullMeasurableSet
  rw [hevent]
  exact hmp_f.measureReal_preimage hmeas

end SymmetryOfPhi

section CandidateQuadCount

private lemma mem_candQuads_pair_dims {n k t l i j d : ℕ} {H : Finset (Fin n → Fin k)}
    {q : Finset (Fin n → Fin k) × Finset (Finset (Fin n → Fin k)) × ℕ}
    (hq : q ∈ candQuads n k H t) (hl : projDim q.1 = l) (hji : j ≤ i)
    (hp : ∃ Hi Hj, q.2.1 = {Hi, Hj} ∧ projDim Hi = i ∧ projDim Hj = j) (hd : q.2.2 = d) :
    ∃ Hi Hj : Finset (Fin n → Fin k),
      IsProjection n k Hi ∧ Hi ⊆ H ∧ IsProjection n k Hj ∧ Hj ⊆ H ∧
      q.2.1 = {Hi, Hj} ∧ Hi ≠ Hj ∧ t ≤ projDim q.1 ∧ projDim Hj ≤ projDim Hi ∧
      projDim Hi < t ∧ vertexSetDist (uniformHammingGraph n k) Hi Hj = d ∧
      bpClosure (uniformHammingGraph n k) 2 (Hi ∪ Hj) = q.1 ∧
      projDim Hi = i ∧ projDim Hj = j := by
  rcases q with ⟨Hl, pair, d'⟩
  dsimp only at hl hp hd
  subst hd
  obtain ⟨_, _, ⟨A, B, hA, hAsub, hB, hBsub, hpair, hAB_ne, ht_l, hBA_dim, hAt, hdist, hcl⟩, _⟩ :=
    mem_candQuads.mp hq
  obtain ⟨Hi, Hj, hpair', hHi_dim, hHj_dim⟩ := hp
  have hAB_eq : ({A, B} : Finset (Finset (Fin n → Fin k))) = {Hi, Hj} := hpair.symm.trans hpair'
  have hA_mem : A = Hi ∨ A = Hj := by
    have hm : A ∈ ({Hi, Hj} : Finset (Finset (Fin n → Fin k))) :=
      hAB_eq ▸ Finset.mem_insert_self A {B}
    simpa using hm
  have hB_mem : B = Hi ∨ B = Hj := by
    have hm : B ∈ ({Hi, Hj} : Finset (Finset (Fin n → Fin k))) :=
      hAB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
    simpa using hm
  have hAdim : projDim A = i := by
    rcases hA_mem with rfl | rfl
    · exact hHi_dim
    · rcases hB_mem with rfl | rfl
      · omega
      · exact absurd rfl hAB_ne
  have hBdim : projDim B = j := by
    rcases hB_mem with rfl | rfl
    · rcases hA_mem with rfl | rfl
      · exact absurd rfl hAB_ne
      · omega
    · exact hHj_dim
  exact ⟨A, B, hA, hAsub, hB, hBsub, hpair, hAB_ne, ht_l, hBA_dim, hAt, hdist, hcl, hAdim, hBdim⟩

private lemma admissibleIndices_of_mem_candQuads {n k m t l i j d : ℕ} (hk : 2 ≤ k)
    {H : Finset (Fin n → Fin k)} (hdim : projDim H = m)
    {q : Finset (Fin n → Fin k) × Finset (Finset (Fin n → Fin k)) × ℕ}
    (hq : q ∈ candQuads n k H t) (hl : projDim q.1 = l) (hji : j ≤ i)
    (hp : ∃ Hi Hj, q.2.1 = {Hi, Hj} ∧ projDim Hi = i ∧ projDim Hj = j) (hd : q.2.2 = d) :
    admissibleIndices m t l i j d := by
  obtain ⟨Hi, Hj, hHi, _, hHj, _, _, _, ht_l, _, hAt, hdist, hcl, hHi_dim, hHj_dim⟩ :=
    mem_candQuads_pair_dims hq hl hji hp hd
  have hq_sub : q.1 ⊆ H := (mem_candQuads.mp hq).2.1
  have hq_d : d ∈ ({0, 1, 2} : Finset ℕ) := by
    have hmem := (mem_candQuads.mp hq).2.2.2
    rwa [hd] at hmem
  have hd2 : d ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_d
    omega
  have hlm : l ≤ m := hl ▸ hdim ▸ projDim_mono hq_sub
  have hl_span : l ≤ i + j + d := by
    obtain ⟨M, _, hMdim, hMcl⟩ := lem_projections_span_projection hk hHi hHj (by omega)
    have hqM : q.1 = M := hcl.symm.trans hMcl
    rw [← hl, hqM, ← hHi_dim, ← hHj_dim, ← hdist]
    exact hMdim
  have hid_le : i + d ≤ l := by
    rw [isProjection_iff] at hHi hHj
    obtain ⟨FA, bA, rfl⟩ := hHi
    obtain ⟨FB, bB, rfl⟩ := hHj
    have hFA : FA.card = i := by rwa [projDim_projSubcube hk] at hHi_dim
    have hcl_eq := bpClosure_projSubcube_union_eq hk FA FB bA bB (by omega)
    have hdist_eq := vertexSetDist_projSubcube_projSubcube FA FB bA bB
    let diff := Finset.univ.filter fun r ↦ r ∉ FA ∧ r ∉ FB ∧ bA r ≠ bB r
    have hdiff_card : diff.card = d := hdist_eq ▸ hdist
    have hq_eq : q.1 = projSubcube (FA ∪ FB ∪ diff) bA := hcl.symm.trans hcl_eq
    have hql : (FA ∪ FB ∪ diff).card = l := by
      have h0 := congrArg projDim hq_eq
      rw [hl, projDim_projSubcube hk] at h0
      exact h0.symm
    have hdisj : Disjoint FA diff := Finset.disjoint_left.mpr fun r hr hrd ↦ by
      simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and] at hrd
      exact hrd.1 hr
    have hsub : FA ∪ diff ⊆ FA ∪ FB ∪ diff := Finset.union_subset
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
    calc
      i + d = FA.card + diff.card := by rw [hFA, hdiff_card]
      _ = (FA ∪ diff).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (FA ∪ FB ∪ diff).card := Finset.card_le_card hsub
      _ = l := hql
  rw [admissibleIndices_iff]
  rw [hl] at ht_l
  rw [hHi_dim] at hAt
  exact ⟨ht_l, le_min hl_span hlm, hji, hAt, hid_le, hq_d⟩

private structure QuadChoices (n k l i j d : ℕ) (freeH : Finset (Fin n)) where
  Fl : {s : Finset (Fin n) // s ∈ freeH.powersetCard l}
  gl : ↥(freeH \ Fl.1) → Fin k
  Fi : {s : Finset (Fin n) // s ∈ Fl.1.powersetCard i}
  gi : ↥(Fl.1 \ Fi.1) → Fin k
  diff : {s : Finset (Fin n) // s ∈ (Fl.1 \ Fi.1).powersetCard d}
  cd : ∀ r : ↥diff.1, {c : Fin k // c ≠ gi ⟨r.1, (Finset.mem_powersetCard.mp diff.2).1 r.2⟩}
  S : {s : Finset (Fin n) // s ∈ Fi.1.powersetCard (i + j + d - l)}
  gj : ↥(Fi.1 \ S.1) → Fin k

private abbrev QuadChoicesSigma (n k l i j d : ℕ) (freeH : Finset (Fin n)) : Type :=
  Σ (Fl : {s : Finset (Fin n) // s ∈ freeH.powersetCard l}),
    (↥(freeH \ Fl.1) → Fin k) ×
    Σ (Fi : {s : Finset (Fin n) // s ∈ Fl.1.powersetCard i}),
      Σ (gi : ↥(Fl.1 \ Fi.1) → Fin k),
        Σ (diff : {s : Finset (Fin n) // s ∈ (Fl.1 \ Fi.1).powersetCard d}),
          (∀ r : ↥diff.1,
            {c : Fin k // c ≠ gi ⟨r.1, (Finset.mem_powersetCard.mp diff.2).1 r.2⟩}) ×
          Σ (S : {s : Finset (Fin n) // s ∈ Fi.1.powersetCard (i + j + d - l)}),
            (↥(Fi.1 \ S.1) → Fin k)

private def quadChoicesEquiv {n k l i j d : ℕ} {freeH : Finset (Fin n)} :
    QuadChoices n k l i j d freeH ≃ QuadChoicesSigma n k l i j d freeH where
  toFun c := ⟨c.Fl, c.gl, c.Fi, c.gi, c.diff, c.cd, c.S, c.gj⟩
  invFun s := ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv s := by
    rcases s with ⟨Fl, gl, Fi, gi, diff, cd, S, gj⟩
    rfl

private noncomputable instance instFintypeQuadChoices {n k l i j d : ℕ}
    {freeH : Finset (Fin n)} : Fintype (QuadChoices n k l i j d freeH) := by
  classical
  exact Fintype.ofEquiv _ quadChoicesEquiv.symm

private lemma quadChoices_ext {n k l i j d : ℕ} {freeH : Finset (Fin n)}
    {c₁ c₂ : QuadChoices n k l i j d freeH}
    (hFl : c₁.Fl.1 = c₂.Fl.1) (hFi : c₁.Fi.1 = c₂.Fi.1)
    (hdiff : c₁.diff.1 = c₂.diff.1) (hS : c₁.S.1 = c₂.S.1)
    (hgl : ∀ r h₁ h₂, c₁.gl ⟨r, h₁⟩ = c₂.gl ⟨r, h₂⟩)
    (hgi : ∀ r h₁ h₂, c₁.gi ⟨r, h₁⟩ = c₂.gi ⟨r, h₂⟩)
    (hcd : ∀ r h₁ h₂, (c₁.cd ⟨r, h₁⟩).1 = (c₂.cd ⟨r, h₂⟩).1)
    (hgj : ∀ r h₁ h₂, c₁.gj ⟨r, h₁⟩ = c₂.gj ⟨r, h₂⟩) :
    c₁ = c₂ := by
  rcases c₁ with ⟨Fl₁, gl₁, Fi₁, gi₁, diff₁, cd₁, S₁, gj₁⟩
  rcases c₂ with ⟨Fl₂, gl₂, Fi₂, gi₂, diff₂, cd₂, S₂, gj₂⟩
  dsimp only at hFl hFi hdiff hS hgl hgi hcd hgj
  obtain rfl : Fl₁ = Fl₂ := Subtype.ext hFl
  obtain rfl : Fi₁ = Fi₂ := Subtype.ext hFi
  obtain rfl : diff₁ = diff₂ := Subtype.ext hdiff
  obtain rfl : S₁ = S₂ := Subtype.ext hS
  obtain rfl : gl₁ = gl₂ := funext fun ⟨r, hr⟩ ↦ hgl r hr hr
  obtain rfl : gi₁ = gi₂ := funext fun ⟨r, hr⟩ ↦ hgi r hr hr
  obtain rfl : cd₁ = cd₂ := funext fun ⟨r, hr⟩ ↦ Subtype.ext (hcd r hr hr)
  obtain rfl : gj₁ = gj₂ := funext fun ⟨r, hr⟩ ↦ hgj r hr hr
  rfl

private lemma card_quadChoices {n k m l i j d : ℕ} {freeH : Finset (Fin n)}
    (hm : freeH.card = m) (hlm : l ≤ m) (hil : i ≤ l) (hji : j ≤ i) (hid : i + d ≤ l)
    (hl_span : l ≤ i + j + d) :
    Fintype.card (QuadChoices n k l i j d freeH) =
      Nat.choose m l * Nat.choose l i * Nat.choose (l - i) d *
        Nat.choose i (i + j + d - l) * k ^ (m + l - i - j - d) * (k - 1) ^ d := by
  classical
  rw [Fintype.card_congr quadChoicesEquiv]
  have hc_ne : ∀ a : Fin k, Fintype.card {c : Fin k // c ≠ a} = k - 1 := fun a ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_fin, Fintype.card_coe, hc_ne, Finset.prod_const, Finset.card_univ]
  have hFl_step : ∀ Fl : {s : Finset (Fin n) // s ∈ freeH.powersetCard l},
      (k ^ (freeH \ Fl.1).card * ∑ Fi : {s : Finset (Fin n) // s ∈ Fl.1.powersetCard i},
        ∑ gi : ↥(Fl.1 \ Fi.1) → Fin k,
          ∑ diff : {s : Finset (Fin n) // s ∈ (Fl.1 \ Fi.1).powersetCard d},
            (k - 1) ^ diff.1.card *
              ∑ S : {s : Finset (Fin n) // s ∈ Fi.1.powersetCard (i + j + d - l)},
                k ^ (Fi.1 \ S.1).card) =
      k ^ (m - l) * (l.choose i * (k ^ (l - i) * ((l - i).choose d *
        ((k - 1) ^ d * (i.choose (i + j + d - l) * k ^ (l - j - d)))))) := fun Fl ↦ by
    have hFl := Finset.mem_powersetCard.mp Fl.2
    rw [Finset.card_sdiff_of_subset hFl.1, hm, hFl.2]
    congr 1
    have hFi_step : ∀ Fi : {s : Finset (Fin n) // s ∈ Fl.1.powersetCard i},
        (∑ gi : ↥(Fl.1 \ Fi.1) → Fin k,
          ∑ diff : {s : Finset (Fin n) // s ∈ (Fl.1 \ Fi.1).powersetCard d},
            (k - 1) ^ diff.1.card *
              ∑ S : {s : Finset (Fin n) // s ∈ Fi.1.powersetCard (i + j + d - l)},
                k ^ (Fi.1 \ S.1).card) =
        k ^ (l - i) * ((l - i).choose d * ((k - 1) ^ d *
          (i.choose (i + j + d - l) * k ^ (l - j - d)))) := fun Fi ↦ by
      have hFi := Finset.mem_powersetCard.mp Fi.2
      have hli : (Fl.1 \ Fi.1).card = l - i := by
        rw [Finset.card_sdiff_of_subset hFi.1, hFl.2, hFi.2]
      have hS_sum : (∑ S : {s : Finset (Fin n) // s ∈ Fi.1.powersetCard (i + j + d - l)},
          k ^ (Fi.1 \ S.1).card) = i.choose (i + j + d - l) * k ^ (l - j - d) := by
        have hterm : ∀ S : {s : Finset (Fin n) // s ∈ Fi.1.powersetCard (i + j + d - l)},
            (Fi.1 \ S.1).card = l - j - d := fun S ↦ by
          have hS := Finset.mem_powersetCard.mp S.2
          rw [Finset.card_sdiff_of_subset hS.1, hFi.2, hS.2]; omega
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          Finset.card_powersetCard, hFi.2, smul_eq_mul]
      have hdiff_sum :
          (∑ diff : {s : Finset (Fin n) // s ∈ (Fl.1 \ Fi.1).powersetCard d},
            (k - 1) ^ diff.1.card * (i.choose (i + j + d - l) * k ^ (l - j - d))) =
          (l - i).choose d * ((k - 1) ^ d * (i.choose (i + j + d - l) * k ^ (l - j - d))) := by
        have hdt : ∀ diff : {s : Finset (Fin n) // s ∈ (Fl.1 \ Fi.1).powersetCard d},
            diff.1.card = d := fun diff ↦ (Finset.mem_powersetCard.mp diff.2).2
        simp_rw [hdt, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          Finset.card_powersetCard, hli, smul_eq_mul]
      simp_rw [hS_sum, hdiff_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, hli, smul_eq_mul]
    simp_rw [hFi_step, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, hFl.2, smul_eq_mul]
  simp_rw [hFl_step, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    hm, smul_eq_mul]
  have hpow : k ^ (m - l) * k ^ (l - i) * k ^ (l - j - d) = k ^ (m + l - i - j - d) := by
    rw [← pow_add, ← pow_add, show (m - l) + (l - i) + (l - j - d) = m + l - i - j - d by omega]
  calc
    m.choose l * (k ^ (m - l) * (l.choose i * (k ^ (l - i) * ((l - i).choose d * ((k - 1) ^ d *
        (i.choose (i + j + d - l) * k ^ (l - j - d)))))))
        = m.choose l * l.choose i * (l - i).choose d * i.choose (i + j + d - l) *
          (k ^ (m - l) * k ^ (l - i) * k ^ (l - j - d)) * (k - 1) ^ d := by ring
    _ = _ := by rw [hpow]

private noncomputable def quadBl {n k l i j d : ℕ} {freeH : Finset (Fin n)}
    (baseH : Fin n → Fin k) (c : QuadChoices n k l i j d freeH) (r : Fin n) : Fin k :=
  if hr : r ∈ freeH \ c.Fl.1 then c.gl ⟨r, hr⟩ else baseH r

private lemma quadBl_of_mem {n k l i j d : ℕ} {freeH : Finset (Fin n)} (baseH : Fin n → Fin k)
    (c : QuadChoices n k l i j d freeH) {r : Fin n} (hr : r ∈ freeH \ c.Fl.1) :
    quadBl baseH c r = c.gl ⟨r, hr⟩ := dite_eq_left hr

private lemma quadBl_of_notMem {n k l i j d : ℕ} {freeH : Finset (Fin n)} (baseH : Fin n → Fin k)
    (c : QuadChoices n k l i j d freeH) {r : Fin n} (hr : r ∉ freeH \ c.Fl.1) :
    quadBl baseH c r = baseH r := dite_eq_right hr

private noncomputable def quadBi {n k l i j d : ℕ} {freeH : Finset (Fin n)}
    (baseH : Fin n → Fin k) (c : QuadChoices n k l i j d freeH) (r : Fin n) : Fin k :=
  if hr : r ∈ c.Fl.1 \ c.Fi.1 then c.gi ⟨r, hr⟩ else quadBl baseH c r

private lemma quadBi_of_mem {n k l i j d : ℕ} {freeH : Finset (Fin n)} (baseH : Fin n → Fin k)
    (c : QuadChoices n k l i j d freeH) {r : Fin n} (hr : r ∈ c.Fl.1 \ c.Fi.1) :
    quadBi baseH c r = c.gi ⟨r, hr⟩ := dite_eq_left hr

private lemma quadBi_of_notMem {n k l i j d : ℕ} {freeH : Finset (Fin n)} (baseH : Fin n → Fin k)
    (c : QuadChoices n k l i j d freeH) {r : Fin n} (hr : r ∉ c.Fl.1 \ c.Fi.1) :
    quadBi baseH c r = quadBl baseH c r := dite_eq_right hr

private def quadFj {n k l i j d : ℕ} {freeH : Finset (Fin n)}
    (c : QuadChoices n k l i j d freeH) : Finset (Fin n) :=
  (c.Fl.1 \ (c.Fi.1 ∪ c.diff.1)) ∪ c.S.1

private noncomputable def quadBj {n k l i j d : ℕ} {freeH : Finset (Fin n)}
    (baseH : Fin n → Fin k) (c : QuadChoices n k l i j d freeH) (r : Fin n) : Fin k :=
  if hr : r ∈ c.diff.1 then (c.cd ⟨r, hr⟩).1
  else if hr' : r ∈ c.Fi.1 \ c.S.1 then c.gj ⟨r, hr'⟩
  else quadBi baseH c r

private lemma quadBj_of_mem_diff {n k l i j d : ℕ} {freeH : Finset (Fin n)}
    (baseH : Fin n → Fin k) (c : QuadChoices n k l i j d freeH) {r : Fin n}
    (hr : r ∈ c.diff.1) : quadBj baseH c r = (c.cd ⟨r, hr⟩).1 := dite_eq_left hr

private lemma quadBj_of_mem_FiS {n k l i j d : ℕ} {freeH : Finset (Fin n)} (baseH : Fin n → Fin k)
    (c : QuadChoices n k l i j d freeH) {r : Fin n} (hr₁ : r ∉ c.diff.1)
    (hr₂ : r ∈ c.Fi.1 \ c.S.1) : quadBj baseH c r = c.gj ⟨r, hr₂⟩ :=
  (dite_eq_right hr₁).trans (dite_eq_left hr₂)

private lemma quadBj_of_notMem {n k l i j d : ℕ} {freeH : Finset (Fin n)} (baseH : Fin n → Fin k)
    (c : QuadChoices n k l i j d freeH) {r : Fin n} (hr₁ : r ∉ c.diff.1)
    (hr₂ : r ∉ c.Fi.1 \ c.S.1) : quadBj baseH c r = quadBi baseH c r :=
  (dite_eq_right hr₁).trans (dite_eq_right hr₂)

private noncomputable def quadOrdered {n k l i j d : ℕ} {freeH : Finset (Fin n)}
    (baseH : Fin n → Fin k) (c : QuadChoices n k l i j d freeH) :
    Finset (Fin n → Fin k) × Finset (Fin n → Fin k) × Finset (Fin n → Fin k) :=
  (projSubcube c.Fl.1 (quadBl baseH c), projSubcube c.Fi.1 (quadBi baseH c),
    projSubcube (quadFj c) (quadBj baseH c))

private lemma projSubcube_eq_of_eq_outside {n k : ℕ} (F : Finset (Fin n)) (b₁ b₂ : Fin n → Fin k)
    (hb : ∀ r ∉ F, b₁ r = b₂ r) : projSubcube F b₁ = projSubcube F b₂ := by
  ext x
  simp only [mem_projSubcube]
  exact ⟨fun hx r hr ↦ (hx r hr).trans (hb r hr),
    fun hx r hr ↦ (hx r hr).trans (hb r hr).symm⟩

private lemma quadOrdered_props {n k m t l i j d : ℕ} (hk : 2 ≤ k)
    {freeH : Finset (Fin n)} (baseH : Fin n → Fin k)
    (hadm : admissibleIndices m t l i j d) (c : QuadChoices n k l i j d freeH) :
    let (Hl, Hi, Hj) := quadOrdered baseH c
    IsProjection n k Hl ∧ Hl ⊆ projSubcube freeH baseH ∧
      IsProjection n k Hi ∧ Hi ⊆ projSubcube freeH baseH ∧
      IsProjection n k Hj ∧ Hj ⊆ projSubcube freeH baseH ∧
      Hi ≠ Hj ∧ t ≤ projDim Hl ∧ projDim Hj ≤ projDim Hi ∧ projDim Hi < t ∧
      vertexSetDist (uniformHammingGraph n k) Hi Hj = d ∧
      bpClosure (uniformHammingGraph n k) 2 (Hi ∪ Hj) = Hl ∧
      projDim Hl = l ∧ projDim Hi = i ∧ projDim Hj = j := by
  classical
  rw [admissibleIndices_iff] at hadm
  rcases hadm with ⟨ht_l, hl_min, hji, hit, hid_le, hd_mem⟩
  have hl_span : l ≤ i + j + d := hl_min.trans (min_le_left _ _)
  have hd2 : d ≤ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
  have hFl_sub : c.Fl.1 ⊆ freeH := (Finset.mem_powersetCard.mp c.Fl.2).1
  have hFl_card : c.Fl.1.card = l := (Finset.mem_powersetCard.mp c.Fl.2).2
  have hFi_sub : c.Fi.1 ⊆ c.Fl.1 := (Finset.mem_powersetCard.mp c.Fi.2).1
  have hFi_card : c.Fi.1.card = i := (Finset.mem_powersetCard.mp c.Fi.2).2
  have hdiff_sub : c.diff.1 ⊆ c.Fl.1 \ c.Fi.1 := (Finset.mem_powersetCard.mp c.diff.2).1
  have hdiff_card : c.diff.1.card = d := (Finset.mem_powersetCard.mp c.diff.2).2
  have hS_sub : c.S.1 ⊆ c.Fi.1 := (Finset.mem_powersetCard.mp c.S.2).1
  have hS_card : c.S.1.card = i + j + d - l := (Finset.mem_powersetCard.mp c.S.2).2
  have hFj_sub : quadFj c ⊆ c.Fl.1 := fun r hr ↦
    (Finset.mem_union.mp hr).elim (fun h ↦ (Finset.mem_sdiff.mp h).1) (fun h ↦ hFi_sub (hS_sub h))
  have hFj_card : (quadFj c).card = j := by
    have hdisj_S : Disjoint (c.Fl.1 \ (c.Fi.1 ∪ c.diff.1)) c.S.1 :=
      Finset.disjoint_left.mpr fun r hr1 hr2 ↦
        (Finset.mem_sdiff.mp hr1).2 (Finset.mem_union_left c.diff.1 (hS_sub hr2))
    have hdisj_Fid : Disjoint c.Fi.1 c.diff.1 := Finset.disjoint_left.mpr fun r hr1 hr2 ↦
      (Finset.mem_sdiff.mp (hdiff_sub hr2)).2 hr1
    have hFid_sub : c.Fi.1 ∪ c.diff.1 ⊆ c.Fl.1 := Finset.union_subset hFi_sub
      (hdiff_sub.trans Finset.sdiff_subset)
    rw [quadFj, Finset.card_union_of_disjoint hdisj_S, Finset.card_sdiff_of_subset hFid_sub,
      Finset.card_union_of_disjoint hdisj_Fid, hFl_card, hFi_card, hdiff_card, hS_card]
    omega
  have hHl_sub : projSubcube c.Fl.1 (quadBl baseH c) ⊆ projSubcube freeH baseH := fun x hx ↦
    mem_projSubcube.mpr fun r hr ↦ by
      have h1 := mem_projSubcube.mp hx r (fun h ↦ hr (hFl_sub h))
      rwa [quadBl_of_notMem baseH c fun h ↦ hr (Finset.mem_sdiff.mp h).1] at h1
  have hHi_sub_Hl :
      projSubcube c.Fi.1 (quadBi baseH c) ⊆ projSubcube c.Fl.1 (quadBl baseH c) := fun x hx ↦
    mem_projSubcube.mpr fun r hr ↦ by
      have h1 := mem_projSubcube.mp hx r (fun h ↦ hr (hFi_sub h))
      rwa [quadBi_of_notMem baseH c fun h ↦ hr (Finset.mem_sdiff.mp h).1] at h1
  have hHj_sub_Hl :
      projSubcube (quadFj c) (quadBj baseH c) ⊆ projSubcube c.Fl.1 (quadBl baseH c) := fun x hx ↦
    mem_projSubcube.mpr fun r hr ↦ by
      have h1 := mem_projSubcube.mp hx r (fun h ↦ hr (hFj_sub h))
      rwa [quadBj_of_notMem baseH c (fun h ↦ hr ((hdiff_sub.trans Finset.sdiff_subset) h))
        (fun h ↦ hr (hFi_sub (Finset.mem_sdiff.mp h).1)),
        quadBi_of_notMem baseH c fun h ↦ hr (Finset.mem_sdiff.mp h).1] at h1
  have hdiff_eq : (Finset.univ.filter fun r ↦
      r ∉ c.Fi.1 ∧ r ∉ quadFj c ∧ quadBi baseH c r ≠ quadBj baseH c r) = c.diff.1 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hrFi, _, hne⟩
      by_contra hrdiff
      exact hne (quadBj_of_notMem baseH c hrdiff fun h ↦ hrFi (Finset.mem_sdiff.mp h).1).symm
    · intro hrdiff
      have hrs := hdiff_sub hrdiff
      have hrFi : r ∉ c.Fi.1 := (Finset.mem_sdiff.mp hrs).2
      have hrFj : r ∉ quadFj c := fun hmem ↦ (Finset.mem_union.mp hmem).elim
        (fun h1 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right c.Fi.1 hrdiff))
        (fun h2 ↦ hrFi (hS_sub h2))
      refine ⟨hrFi, hrFj, ?_⟩
      rw [quadBi_of_mem baseH c hrs, quadBj_of_mem_diff baseH c hrdiff]
      exact (c.cd ⟨r, hrdiff⟩).2.symm
  have hdist_eq : vertexSetDist (uniformHammingGraph n k)
      (projSubcube c.Fi.1 (quadBi baseH c)) (projSubcube (quadFj c) (quadBj baseH c)) = d := by
    rw [vertexSetDist_projSubcube_projSubcube, hdiff_eq, hdiff_card]
  have hunion_eq : c.Fi.1 ∪ quadFj c ∪ c.diff.1 = c.Fl.1 := by
    ext r
    simp only [Finset.mem_union, quadFj, Finset.mem_sdiff]
    constructor
    · rintro ((hrFi | ((⟨hrFl, _⟩) | hrS)) | hrdiff)
      · exact hFi_sub hrFi
      · exact hrFl
      · exact hFi_sub (hS_sub hrS)
      · exact (Finset.mem_sdiff.mp (hdiff_sub hrdiff)).1
    · intro hrFl
      by_cases hrFi : r ∈ c.Fi.1
      · exact Or.inl (Or.inl hrFi)
      · by_cases hrdiff : r ∈ c.diff.1
        · exact Or.inr hrdiff
        · exact Or.inl (Or.inr (Or.inl ⟨hrFl, fun h ↦ h.elim hrFi hrdiff⟩))
  have hcl_eq : bpClosure (uniformHammingGraph n k) 2
      (projSubcube c.Fi.1 (quadBi baseH c) ∪ projSubcube (quadFj c) (quadBj baseH c)) =
      projSubcube c.Fl.1 (quadBl baseH c) := by
    rw [bpClosure_projSubcube_union_eq hk c.Fi.1 (quadFj c) (quadBi baseH c) (quadBj baseH c)
      (by omega), hdiff_eq, hunion_eq]
    exact projSubcube_eq_of_eq_outside c.Fl.1 (quadBi baseH c) (quadBl baseH c) fun r hrFl ↦
      quadBi_of_notMem baseH c fun h ↦ hrFl (Finset.mem_sdiff.mp h).1
  have hdim_l : projDim (projSubcube c.Fl.1 (quadBl baseH c)) = l := by
    rw [projDim_projSubcube hk, hFl_card]
  have hdim_i : projDim (projSubcube c.Fi.1 (quadBi baseH c)) = i := by
    rw [projDim_projSubcube hk, hFi_card]
  have hdim_j : projDim (projSubcube (quadFj c) (quadBj baseH c)) = j := by
    rw [projDim_projSubcube hk, hFj_card]
  have hne : projSubcube c.Fi.1 (quadBi baseH c) ≠ projSubcube (quadFj c) (quadBj baseH c) := by
    intro hEq
    have hcl_self := hcl_eq
    rw [hEq, Finset.union_self,
      isBpClosed_iff.mp (lem_projclosed (isProjection_projSubcube (quadFj c) (quadBj baseH c)))]
      at hcl_self
    have hdim_eq := congrArg projDim hcl_self
    rw [hdim_j, hdim_l] at hdim_eq
    omega
  exact ⟨isProjection_projSubcube c.Fl.1 (quadBl baseH c), hHl_sub,
    isProjection_projSubcube c.Fi.1 (quadBi baseH c), hHi_sub_Hl.trans hHl_sub,
    isProjection_projSubcube (quadFj c) (quadBj baseH c), hHj_sub_Hl.trans hHl_sub,
    hne, by omega, by omega, by omega, hdist_eq, hcl_eq, hdim_l, hdim_i, hdim_j⟩

private lemma quadOrdered_inj {n k l i j d : ℕ} (hk : 2 ≤ k)
    {freeH : Finset (Fin n)} (baseH : Fin n → Fin k) :
    Function.Injective (quadOrdered (n := n) (k := k) (l := l) (i := i) (j := j) (d := d)
      (freeH := freeH) baseH) := by
  intro c₁ c₂ hEq
  have hHl := congrArg Prod.fst hEq
  have hHi := congrArg (fun p ↦ p.2.1) hEq
  have hHj := congrArg (fun p ↦ p.2.2) hEq
  dsimp only [quadOrdered] at hHl hHi hHj
  have hFl_eq : c₁.Fl.1 = c₂.Fl.1 := by
    have h0 := congrArg projFreeCoords hHl
    rwa [projFreeCoords_projSubcube hk, projFreeCoords_projSubcube hk] at h0
  have hFi_eq : c₁.Fi.1 = c₂.Fi.1 := by
    have h0 := congrArg projFreeCoords hHi
    rwa [projFreeCoords_projSubcube hk, projFreeCoords_projSubcube hk] at h0
  have hFj_eq : quadFj c₁ = quadFj c₂ := by
    have h0 := congrArg projFreeCoords hHj
    rwa [projFreeCoords_projSubcube hk, projFreeCoords_projSubcube hk] at h0
  have hbl : ∀ r ∉ c₁.Fl.1, quadBl baseH c₁ r = quadBl baseH c₂ r := fun r hr ↦
    mem_projSubcube.mp (hHl ▸ base_mem_projSubcube _ _) r (hFl_eq ▸ hr)
  have hbi : ∀ r ∉ c₁.Fi.1, quadBi baseH c₁ r = quadBi baseH c₂ r := fun r hr ↦
    mem_projSubcube.mp (hHi ▸ base_mem_projSubcube _ _) r (hFi_eq ▸ hr)
  have hbj : ∀ r ∉ quadFj c₁, quadBj baseH c₁ r = quadBj baseH c₂ r := fun r hr ↦
    mem_projSubcube.mp (hHj ▸ base_mem_projSubcube _ _) r (hFj_eq ▸ hr)
  have hgl : ∀ r h₁ h₂, c₁.gl ⟨r, h₁⟩ = c₂.gl ⟨r, h₂⟩ := fun r h₁ h₂ ↦ by
    have hr := hbl r (Finset.mem_sdiff.mp h₁).2
    rwa [quadBl_of_mem baseH c₁ h₁, quadBl_of_mem baseH c₂ h₂] at hr
  have hgi : ∀ r h₁ h₂, c₁.gi ⟨r, h₁⟩ = c₂.gi ⟨r, h₂⟩ := fun r h₁ h₂ ↦ by
    have hr := hbi r (Finset.mem_sdiff.mp h₁).2
    rwa [quadBi_of_mem baseH c₁ h₁, quadBi_of_mem baseH c₂ h₂] at hr
  have notMem_quadFj_of_diff : ∀ (c : QuadChoices n k l i j d freeH) {r : Fin n},
      r ∈ c.diff.1 → r ∉ quadFj c := fun c {r} hr hmem ↦ by
    have hrFi : r ∉ c.Fi.1 := (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp c.diff.2).1 hr)).2
    exact (Finset.mem_union.mp hmem).elim
      (fun h1 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right c.Fi.1 hr))
      (fun h2 ↦ hrFi ((Finset.mem_powersetCard.mp c.S.2).1 h2))
  have hdiff_sub : ∀ (a b : QuadChoices n k l i j d freeH),
      a.Fi.1 = b.Fi.1 → quadFj a = quadFj b →
      (∀ r ∉ a.Fi.1, quadBi baseH a r = quadBi baseH b r) →
      (∀ r ∉ quadFj a, quadBj baseH a r = quadBj baseH b r) →
      a.diff.1 ⊆ b.diff.1 := by
    intro a b habFi habFj habi habj r hr
    have hrs := (Finset.mem_powersetCard.mp a.diff.2).1 hr
    have hrFi_a : r ∉ a.Fi.1 := (Finset.mem_sdiff.mp hrs).2
    have hbr := habj r (notMem_quadFj_of_diff a hr)
    have hbi_r := habi r hrFi_a
    rw [quadBj_of_mem_diff baseH a hr] at hbr
    rw [quadBi_of_mem baseH a hrs] at hbi_r
    by_contra hr_b
    rw [quadBj_of_notMem baseH b hr_b fun h ↦ (habFi ▸ hrFi_a) (Finset.mem_sdiff.mp h).1] at hbr
    exact (a.cd ⟨r, hr⟩).2 (hbr.trans hbi_r.symm)
  have hdiff_eq : c₁.diff.1 = c₂.diff.1 := Finset.Subset.antisymm
    (hdiff_sub c₁ c₂ hFi_eq hFj_eq hbi hbj)
    (hdiff_sub c₂ c₁ hFi_eq.symm hFj_eq.symm
      (fun r hr ↦ (hbi r (hFi_eq ▸ hr)).symm) (fun r hr ↦ (hbj r (hFj_eq ▸ hr)).symm))
  have S_eq_inter : ∀ c : QuadChoices n k l i j d freeH, c.S.1 = quadFj c ∩ c.Fi.1 := fun c ↦ by
    ext r
    simp only [Finset.mem_inter, quadFj, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hr ↦ ⟨Or.inr hr, (Finset.mem_powersetCard.mp c.S.2).1 hr⟩,
      fun ⟨h, hrFi⟩ ↦ h.resolve_left fun h1 ↦ h1.2 (Or.inl hrFi)⟩
  have hS_eq : c₁.S.1 = c₂.S.1 := by rw [S_eq_inter c₁, S_eq_inter c₂, hFj_eq, hFi_eq]
  have hcd : ∀ r h₁ h₂, (c₁.cd ⟨r, h₁⟩).1 = (c₂.cd ⟨r, h₂⟩).1 := fun r h₁ h₂ ↦ by
    have hbr := hbj r (notMem_quadFj_of_diff c₁ h₁)
    rwa [quadBj_of_mem_diff baseH c₁ h₁, quadBj_of_mem_diff baseH c₂ h₂] at hbr
  have hgj : ∀ r h₁ h₂, c₁.gj ⟨r, h₁⟩ = c₂.gj ⟨r, h₂⟩ := fun r h₁ h₂ ↦ by
    have hrs₁ := Finset.mem_sdiff.mp h₁
    have hrd₁ : r ∉ c₁.diff.1 := fun h ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp c₁.diff.2).1 h)).2 hrs₁.1
    have hrFj : r ∉ quadFj c₁ := fun h ↦ (Finset.mem_union.mp h).elim
      (fun hA ↦ (Finset.mem_sdiff.mp hA).2 (Finset.mem_union_left c₁.diff.1 hrs₁.1))
      (fun hB ↦ hrs₁.2 hB)
    have hbr := hbj r hrFj
    rwa [quadBj_of_mem_FiS baseH c₁ hrd₁ h₁, quadBj_of_mem_FiS baseH c₂ (hdiff_eq ▸ hrd₁) h₂] at hbr
  exact quadChoices_ext hFl_eq hFi_eq hdiff_eq hS_eq hgl hgi hcd hgj

private lemma quadOrdered_surj {n k l i j d : ℕ} (hk : 2 ≤ k) (hd2 : d ≤ 2)
    {freeH : Finset (Fin n)} (baseH : Fin n → Fin k)
    {Hl Hi Hj : Finset (Fin n → Fin k)}
    (hHl : IsProjection n k Hl) (hHl_sub : Hl ⊆ projSubcube freeH baseH) (hHl_dim : projDim Hl = l)
    (hHi : IsProjection n k Hi) (hHi_dim : projDim Hi = i)
    (hHj : IsProjection n k Hj) (hHj_dim : projDim Hj = j)
    (hdist : vertexSetDist (uniformHammingGraph n k) Hi Hj = d)
    (hcl : bpClosure (uniformHammingGraph n k) 2 (Hi ∪ Hj) = Hl) :
    ∃ c : QuadChoices n k l i j d freeH, quadOrdered baseH c = (Hl, Hi, Hj) := by
  classical
  have hHi_sub_Hl : Hi ⊆ Hl := hcl ▸ Finset.subset_union_left.trans (subset_bpClosure _ 2 _)
  have hHj_sub_Hl : Hj ⊆ Hl := hcl ▸ Finset.subset_union_right.trans (subset_bpClosure _ 2 _)
  obtain ⟨vl, hvl⟩ := hHl.nonempty
  obtain ⟨vi, hvi⟩ := hHi.nonempty
  obtain ⟨vj, hvj⟩ := hHj.nonempty
  let Fl := projFreeCoords Hl
  let Fi := projFreeCoords Hi
  let Fj := projFreeCoords Hj
  have hFl_sub : Fl ⊆ freeH := by
    have h := projFreeCoords_mono hHl_sub
    rwa [projFreeCoords_projSubcube hk] at h
  have hFl_card : Fl.card = l := by rwa [projDim_def] at hHl_dim
  have hFi_card : Fi.card = i := by rwa [projDim_def] at hHi_dim
  have hFj_card : Fj.card = j := by rwa [projDim_def] at hHj_dim
  have hHl_eq : Hl = projSubcube Fl vl := eq_projSubcube_of_mem hk hHl hvl
  have hHi_eq : Hi = projSubcube Fi vi := eq_projSubcube_of_mem hk hHi hvi
  have hHj_eq : Hj = projSubcube Fj vj := eq_projSubcube_of_mem hk hHj hvj
  let Fl' : {s : Finset (Fin n) // s ∈ freeH.powersetCard l} :=
    ⟨Fl, Finset.mem_powersetCard.mpr ⟨hFl_sub, hFl_card⟩⟩
  let gl : ↥(freeH \ Fl'.1) → Fin k := fun r ↦ vl r.1
  let Fi' : {s : Finset (Fin n) // s ∈ Fl'.1.powersetCard i} :=
    ⟨Fi, Finset.mem_powersetCard.mpr ⟨projFreeCoords_mono hHi_sub_Hl, hFi_card⟩⟩
  let gi : ↥(Fl'.1 \ Fi'.1) → Fin k := fun r ↦ vi r.1
  let bl : Fin n → Fin k := fun r ↦ if hr : r ∈ freeH \ Fl'.1 then gl ⟨r, hr⟩ else baseH r
  let bi : Fin n → Fin k := fun r ↦ if hr : r ∈ Fl'.1 \ Fi'.1 then gi ⟨r, hr⟩ else bl r
  have hbl_eq : ∀ r ∉ Fl, bl r = vl r := fun r hr ↦ by
    by_cases hrH : r ∈ freeH
    · exact dite_eq_left (Finset.mem_sdiff.mpr ⟨hrH, hr⟩)
    · exact (dite_eq_right fun h ↦ hrH (Finset.mem_sdiff.mp h).1).trans
        (mem_projSubcube.mp (hHl_sub hvl) r hrH).symm
  have hbi_eq : ∀ r ∉ Fi, bi r = vi r := fun r hr ↦ by
    by_cases hrFl : r ∈ Fl
    · exact dite_eq_left (Finset.mem_sdiff.mpr ⟨hrFl, hr⟩)
    · have hvi_Fl : vl r = vi r :=
        (mem_projSubcube.mp (hHl_eq ▸ hHi_sub_Hl hvi) r hrFl).symm
      exact (dite_eq_right fun h ↦ hrFl (Finset.mem_sdiff.mp h).1).trans
        ((hbl_eq r hrFl).trans hvi_Fl)
  have hHi_bi : Hi = projSubcube Fi bi :=
    hHi_eq.trans (projSubcube_eq_of_eq_outside Fi vi bi fun r hr ↦ (hbi_eq r hr).symm)
  let diff := Finset.univ.filter fun r ↦ r ∉ Fi ∧ r ∉ Fj ∧ bi r ≠ vj r
  have hdist_diff : diff.card = d := by
    have h0 := vertexSetDist_projSubcube_projSubcube Fi Fj bi vj
    rw [← hHi_bi, ← hHj_eq, hdist] at h0
    exact h0.symm
  have hcl_Fl : Fl = Fi ∪ Fj ∪ diff := by
    have hcl_u := bpClosure_projSubcube_union_eq hk Fi Fj bi vj (by
      rw [← hHi_bi, ← hHj_eq, hdist]; exact hd2)
    rw [← hHi_bi, ← hHj_eq, hcl] at hcl_u
    have h0 := congrArg projFreeCoords hcl_u
    rwa [projFreeCoords_projSubcube hk] at h0
  have hdiff_sub : diff ⊆ Fl'.1 \ Fi'.1 := fun r hr ↦ by
    have hr' := (Finset.mem_filter.mp hr).2
    refine Finset.mem_sdiff.mpr ⟨?_, hr'.1⟩
    change r ∈ Fl
    rw [hcl_Fl]
    exact Finset.mem_union_right _ hr
  let diff' : {s : Finset (Fin n) // s ∈ (Fl'.1 \ Fi'.1).powersetCard d} :=
    ⟨diff, Finset.mem_powersetCard.mpr ⟨hdiff_sub, hdist_diff⟩⟩
  let cd : ∀ r : ↥diff'.1,
      {c : Fin k // c ≠ gi ⟨r.1, (Finset.mem_powersetCard.mp diff'.2).1 r.2⟩} := fun r ↦ by
    have hr := (Finset.mem_filter.mp r.2).2
    have hbi_r : bi r.1 = gi ⟨r.1, (Finset.mem_powersetCard.mp diff'.2).1 r.2⟩ :=
      dite_eq_left ((Finset.mem_powersetCard.mp diff'.2).1 r.2)
    exact ⟨vj r.1, fun h ↦ hr.2.2 (hbi_r.trans h.symm)⟩
  have hS_card : (Fi ∩ Fj).card = i + j + d - l := by
    have hdisj : Disjoint (Fi ∪ Fj) diff := Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      have hr' := (Finset.mem_filter.mp hr2).2
      exact (Finset.mem_union.mp hr1).elim hr'.1 hr'.2.1
    have hu : (Fi ∪ Fj).card + d = l := by
      rw [← hdist_diff, ← Finset.card_union_of_disjoint hdisj, ← hcl_Fl, hFl_card]
    have hincl := Finset.card_union_add_card_inter Fi Fj
    rw [hFi_card, hFj_card] at hincl
    omega
  let c : QuadChoices n k l i j d freeH := ⟨Fl', gl, Fi', gi, diff', cd,
    ⟨Fi ∩ Fj, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hS_card⟩⟩, fun r ↦ vj r.1⟩
  refine ⟨c, ?_⟩
  have hFj_eq : quadFj c = Fj := by
    ext r
    simp only [quadFj, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, c, Fl', Fi', diff']
    constructor
    · rintro (⟨hrFl, hrnot⟩ | ⟨_, hrFj⟩)
      · rw [hcl_Fl, Finset.mem_union, Finset.mem_union] at hrFl
        rcases hrFl with (hrFi | hrFj) | hrdiff
        · exact absurd (Or.inl hrFi) hrnot
        · exact hrFj
        · exact absurd (Or.inr hrdiff) hrnot
      · exact hrFj
    · intro hrFj
      by_cases hrFi : r ∈ Fi
      · exact Or.inr ⟨hrFi, hrFj⟩
      · refine Or.inl ⟨hcl_Fl.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hrFj), ?_⟩
        rintro (h1 | h2)
        · exact hrFi h1
        · exact (Finset.mem_filter.mp h2).2.2.1 hrFj
  have hbj_eq : ∀ r ∉ Fj, quadBj baseH c r = vj r := fun r hrFj ↦ by
    by_cases hrd : r ∈ c.diff.1
    · exact quadBj_of_mem_diff baseH c hrd
    · by_cases hrFiS : r ∈ c.Fi.1 \ c.S.1
      · exact quadBj_of_mem_FiS baseH c hrd hrFiS
      · have hrFi : r ∉ Fi := fun h ↦ hrFiS (Finset.mem_sdiff.mpr ⟨h, fun hS ↦
          hrFj (Finset.mem_inter.mp hS).2⟩)
        have hbi_eq_vj : bi r = vj r := by
          by_contra hne
          exact hrd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrFi, hrFj, hne⟩)
        exact (quadBj_of_notMem baseH c hrd hrFiS).trans hbi_eq_vj
  dsimp only [quadOrdered]
  exact Prod.ext
    ((projSubcube_eq_of_eq_outside Fl (quadBl baseH c) vl hbl_eq).trans hHl_eq.symm)
    (Prod.ext hHi_bi.symm (by
      rw [hFj_eq]
      exact (projSubcube_eq_of_eq_outside Fj (quadBj baseH c) vj hbj_eq).trans hHj_eq.symm))

private lemma quadOrdered_pair_cases {α : Type*} [DecidableEq α] {a b c d : α} (hne : a ≠ b)
    (h : ({a, b} : Finset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

/-- Constructive decidability instance for `admissibleIndices`. -/
instance instDecidableAdmissibleIndices (m t l i j d : ℕ) :
    Decidable (admissibleIndices m t l i j d) :=
  decidable_of_iff _ admissibleIndices_iff.symm

/-- **Candidate quadruple counting formula (`\label{lem:U()computation}`, `eq:U(l,i,j,d)count`)**:
using the repaired admissibility condition `admissibleIndices` (`i + d ≤ ℓ`). -/
theorem lem_U_count {n k m t l i j d : ℕ} (hk : 2 ≤ k)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = m) :
    (U_count n k H t l i j d : ℝ) =
      (Nat.choose m l : ℝ) * (Nat.choose l i : ℝ) * (Nat.choose (l - i) d : ℝ) *
        (Nat.choose i (i + j + d - l) : ℝ) * (k : ℝ) ^ (m + l - i - j - d) *
        ((k : ℝ) - 1) ^ d * (if i = j then (1 / 2 : ℝ) else 1) *
        (if admissibleIndices m t l i j d then 1 else 0) := by
  classical
  let S_filt := (candQuads n k H t).filter fun q ↦
    projDim q.1 = l ∧ j ≤ i ∧
    (∃ Hi Hj, q.2.1 = {Hi, Hj} ∧ projDim Hi = i ∧ projDim Hj = j) ∧
    q.2.2 = d
  rw [U_count_def n k H t l i j d]
  change (S_filt.card : ℝ) = _
  by_cases hadm : admissibleIndices m t l i j d
  · have hadm' := hadm
    rw [admissibleIndices_iff] at hadm'
    rcases hadm' with ⟨_, hl_min, hji, _, hid_le, hd_mem⟩
    have hlm : l ≤ m := hl_min.trans (min_le_right _ _)
    have hl_span : l ≤ i + j + d := hl_min.trans (min_le_left _ _)
    have hd2 : d ≤ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
    rw [isProjection_iff] at hH
    obtain ⟨freeH, baseH, rfl⟩ := hH
    have hfree_card : freeH.card = m := by rwa [projDim_projSubcube hk] at hdim
    let φ : QuadChoices n k l i j d freeH →
        Finset (Fin n → Fin k) × Finset (Finset (Fin n → Fin k)) × ℕ :=
      fun c ↦ let (Hl, Hi, Hj) := quadOrdered baseH c; (Hl, {Hi, Hj}, d)
    have hφ_mem : ∀ c : QuadChoices n k l i j d freeH, φ c ∈ S_filt := fun c ↦ by
      obtain ⟨hHl, hHl_sub, hHi, hHi_sub, hHj, hHj_sub, hne, htl, hji_dim, hit_dim, hdist, hcl,
        hdl, hdi, hdj⟩ := quadOrdered_props hk baseH hadm c
      dsimp only [φ]
      rw [Finset.mem_filter]
      refine ⟨mem_candQuads.mpr ⟨hHl, hHl_sub, ⟨_, _, hHi, hHi_sub, hHj, hHj_sub, rfl, hne, htl,
        hji_dim, hit_dim, hdist, hcl⟩, hd_mem⟩, hdl, hji, ⟨_, _, rfl, hdi, hdj⟩, rfl⟩
    have hcard_eq : (Fintype.card (QuadChoices n k l i j d freeH) : ℝ) =
        (Nat.choose m l : ℝ) * (Nat.choose l i : ℝ) * (Nat.choose (l - i) d : ℝ) *
          (Nat.choose i (i + j + d - l) : ℝ) * (k : ℝ) ^ (m + l - i - j - d) *
          ((k : ℝ) - 1) ^ d := by
      rw [card_quadChoices hfree_card hlm (by omega) hji hid_le hl_span]
      push_cast [show 1 ≤ k by omega]
      ring
    rw [ite_eq_left_iff.mpr fun h ↦ (h hadm).elim, mul_one, ← hcard_eq]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      have hfib : ∀ q ∈ S_filt,
          ((Finset.univ : Finset (QuadChoices n k l i i d freeH)).filter fun c ↦ φ c = q).card =
            2 := fun q hq ↦ by
        rw [Finset.mem_filter] at hq
        obtain ⟨A, B, hA, _, hB, _, hpair, hAB_ne, _, _, _, hdist, hcl, hAdim, hBdim⟩ :=
          mem_candQuads_pair_dims hq.1 hq.2.1 le_rfl hq.2.2.2.1 hq.2.2.2.2
        have hq_sub : q.1 ⊆ projSubcube freeH baseH := (mem_candQuads.mp hq.1).2.1
        have hq_proj : IsProjection n k q.1 := (mem_candQuads.mp hq.1).1
        obtain ⟨c₁, hc₁⟩ := quadOrdered_surj hk hd2 baseH hq_proj hq_sub hq.2.1
          hA hAdim hB hBdim hdist hcl
        obtain ⟨c₂, hc₂⟩ := quadOrdered_surj hk hd2 baseH hq_proj hq_sub hq.2.1
          hB hBdim hA hAdim ((vertexSetDist_comm _ B A).trans hdist)
          (Finset.union_comm B A ▸ hcl)
        have hc_ne : c₁ ≠ c₂ := fun hEq ↦ hAB_ne
          (congrArg (fun x ↦ x.2.1) (hc₁.symm.trans ((congrArg (quadOrdered baseH) hEq).trans hc₂)))
        have hfilt_eq : (Finset.univ.filter fun c : QuadChoices n k l i i d freeH ↦ φ c = q) =
            {c₁, c₂} := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hφ
            have hne_c : (quadOrdered baseH c).2.1 ≠ (quadOrdered baseH c).2.2 :=
              (quadOrdered_props hk baseH hadm c).2.2.2.2.2.2.1
            have hHl_c : (quadOrdered baseH c).1 = q.1 := congrArg Prod.fst hφ
            rcases quadOrdered_pair_cases hne_c ((congrArg (fun x ↦ x.2.1) hφ).trans hpair) with
              ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl
                (quadOrdered_inj hk baseH ((Prod.ext hHl_c (Prod.ext h1 h2)).trans hc₁.symm))
            · exact Or.inr
                (quadOrdered_inj hk baseH ((Prod.ext hHl_c (Prod.ext h1 h2)).trans hc₂.symm))
          · rintro (rfl | rfl)
            · dsimp only [φ]; rw [hc₁, ← hpair, ← hq.2.2.2.2]
            · dsimp only [φ]; rw [hc₂, Finset.pair_comm, ← hpair, ← hq.2.2.2.2]
        rw [hfilt_eq, Finset.card_pair hc_ne]
      have htot := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S_filt) (f := φ)
        (fun c _ ↦ hφ_mem c)
      rw [Finset.card_univ, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at htot
      have htotR : (Fintype.card (QuadChoices n k l i i d freeH) : ℝ) = (S_filt.card : ℝ) * 2 := by
        exact_mod_cast htot
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, mul_one]
      have hcard_bij : Fintype.card (QuadChoices n k l i j d freeH) = S_filt.card := by
        rw [← Fintype.card_coe S_filt]
        refine Fintype.card_of_bijective (f := fun c ↦ ⟨φ c, hφ_mem c⟩) ⟨?_, ?_⟩
        · intro c₁ c₂ hEq
          have h0 : φ c₁ = φ c₂ := congrArg Subtype.val hEq
          dsimp only [φ] at h0
          have hp₁ := quadOrdered_props hk baseH hadm c₁
          have hp₂ := quadOrdered_props hk baseH hadm c₂
          rcases quadOrdered_pair_cases hp₁.2.2.2.2.2.2.1 (congrArg (fun x ↦ x.2.1) h0) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact quadOrdered_inj hk baseH (Prod.ext (congrArg (fun x ↦ x.1) h0) (Prod.ext h1 h2))
          · exfalso; apply hij
            dsimp only [quadOrdered] at h1
            have ha := hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hb := hp₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [h1] at ha; exact ha.symm.trans hb
        · rintro ⟨q, hq⟩
          rw [Finset.mem_filter] at hq
          obtain ⟨Hi, Hj, hHi, _, hHj, _, hpair, _, _, _, _, hdist, hcl, hHi_dim, hHj_dim⟩ :=
            mem_candQuads_pair_dims hq.1 hq.2.1 hji hq.2.2.2.1 hq.2.2.2.2
          obtain ⟨c, hc⟩ := quadOrdered_surj hk hd2 baseH (mem_candQuads.mp hq.1).1
            (mem_candQuads.mp hq.1).2.1 hq.2.1 hHi hHi_dim hHj hHj_dim hdist hcl
          refine ⟨c, Subtype.ext ?_⟩
          dsimp only [φ]; rw [hc, ← hpair, ← hq.2.2.2.2]
      exact_mod_cast hcard_bij.symm
  · have hemp : S_filt = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      exact hadm (admissibleIndices_of_mem_candQuads hk hdim hq.1 hq.2.1 hq.2.2.1
        hq.2.2.2.1 hq.2.2.2.2)
    rw [hemp, Finset.card_empty, ite_eq_right_iff.mpr fun h ↦ (hadm h).elim,
      Nat.cast_zero, mul_zero]

/-- **Case-1 Counterexample to literal `lem:U()computation`**: on `Q_2` (`n = 2, k = 2`),
`H = univ`, `t = 2`, `(l, i, j, d) = (2, 0, 0, 2)` yields `U_count = 2`, whereas
`¬ admissibleIndicesLiteral 2 2 2 0 0 2` makes the literal formula evaluate to `0`. -/
theorem lem_U_count_literal_false :
    U_count 2 2 Finset.univ 2 2 0 0 2 = 2 ∧
      ¬ admissibleIndicesLiteral 2 2 2 0 0 2 := by
  refine ⟨?_, ?_⟩
  · have hdim : projDim (Finset.univ : Finset (Fin 2 → Fin 2)) = 2 := by
      have hcard := (isProjection_univ 2 (k := 2) (by omega)).card_eq (by omega)
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at hcard
      have hle : projDim (Finset.univ : Finset (Fin 2 → Fin 2)) ≤ 2 := by
        rw [projDim_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
      interval_cases h : projDim (Finset.univ : Finset (Fin 2 → Fin 2)) <;>
        [norm_num at hcard; norm_num at hcard; rfl]
    have hU := lem_U_count (n := 2) (k := 2) (m := 2) (t := 2) (l := 2) (i := 0) (j := 0) (d := 2)
      (by omega) (isProjection_univ 2 (by omega)) hdim
    have hadm : admissibleIndices 2 2 2 0 0 2 := by rw [admissibleIndices_iff]; simp
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hadm).elim] at hU
    norm_num at hU
    exact_mod_cast hU
  · rw [admissibleIndicesLiteral_iff]
    omega

end CandidateQuadCount

section PhiAndCSeqRatios

/-- Positivity of the auxiliary constant sequence `cSeq`. -/
theorem cSeq_pos {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (m : ℕ) : 0 < cSeq n k m := by
  induction m with
  | zero => rw [cSeq_zero]; norm_num
  | succ m ih =>
    by_cases hm : m + 1 ≤ 14
    · rw [cSeq_le_fourteen n k (by omega) hm]
      positivity
    · rw [cSeq_ge_fifteen n k (by omega), Nat.add_sub_cancel]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      positivity

/-- Monotonicity of `cSeq` for indices `1 ≤ m₁ ≤ m₂` (note `cSeq 1 < cSeq 0 = 1`). -/
theorem cSeq_mono_of_one_le {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) {m₁ m₂ : ℕ}
    (hm1 : 1 ≤ m₁) (hm : m₁ ≤ m₂) : cSeq n k m₁ ≤ cSeq n k m₂ := by
  induction hm with
  | refl => exact le_rfl
  | @step m hm_le ih =>
    have hm1' : 1 ≤ m := hm1.trans hm_le
    refine ih.trans ?_
    by_cases hm14 : m + 1 ≤ 14
    · rw [cSeq_le_fourteen n k hm1' (by omega), cSeq_le_fourteen n k (by omega) hm14,
        pow_succ]
      have hratio : (1 : ℝ) ≤ 9 * Real.sqrt 2 / 10 := by
        have hsq : (10 : ℝ) ≤ 9 * Real.sqrt 2 := by
          have : (10 / 9 : ℝ) ^ 2 ≤ 2 := by norm_num
          linarith [Real.le_sqrt_of_sq_le this]
        linarith
      have hnn : (0 : ℝ) ≤ 1 / 2 * (9 * Real.sqrt 2 / 10) ^ m := by positivity
      calc
        1 / 2 * (9 * Real.sqrt 2 / 10) ^ m = 1 / 2 * (9 * Real.sqrt 2 / 10) ^ m * 1 := by ring
        _ ≤ 1 / 2 * (9 * Real.sqrt 2 / 10) ^ m * (9 * Real.sqrt 2 / 10) :=
          mul_le_mul_of_nonneg_left hratio hnn
        _ = 1 / 2 * ((9 * Real.sqrt 2 / 10) ^ m * (9 * Real.sqrt 2 / 10)) := by ring
    · have hm15 : 15 ≤ m + 1 := by omega
      rw [Nat.succ_eq_add_one, cSeq_ge_fifteen n k hm15, Nat.add_sub_cancel]
      have hc := (cSeq_pos hn hk m).le
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have h1 : (1 : ℝ) ≤ 1 + (k : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) - 11) / 2) := by
        linarith [Real.rpow_pos_of_pos hk0 (-(((m + 1 : ℕ) : ℝ) - 11) / 2)]
      have h2 : (1 : ℝ) ≤ 1 + 4 / (n : ℝ) := by
        have : (0 : ℝ) ≤ 4 / (n : ℝ) := by positivity
        linarith
      calc
        cSeq n k m = cSeq n k m * 1 * 1 := by ring
        _ ≤ cSeq n k m * (1 + (k : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) - 11) / 2)) *
            (1 + 4 / (n : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 zero_le_one
            (mul_nonneg hc (by linarith))

/-- Consecutive ratio bound `cSeq n k (m + 1) / cSeq n k m ≤ 9 * √2 / 10` (`225 ≤ n`, `2 ≤ k`). -/
theorem cSeq_div_le {n k : ℕ} (hn : 225 ≤ n) (hk : 2 ≤ k) (m : ℕ) :
    cSeq n k (m + 1) / cSeq n k m ≤ 9 * Real.sqrt 2 / 10 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [cSeq_zero, cSeq_le_fourteen n k (by omega) (by omega), pow_one, div_one]
    have hnn : 0 ≤ 9 * Real.sqrt 2 / 10 := by positivity
    linarith
  · by_cases hm14 : m + 1 ≤ 14
    · rw [cSeq_le_fourteen n k (by omega) hm14, cSeq_le_fourteen n k hm_pos (by omega), pow_succ]
      have hne : (1 / 2 : ℝ) * (9 * Real.sqrt 2 / 10) ^ m ≠ 0 := by positivity
      calc
        1 / 2 * ((9 * Real.sqrt 2 / 10) ^ m * (9 * Real.sqrt 2 / 10)) /
            (1 / 2 * (9 * Real.sqrt 2 / 10) ^ m)
            = 9 * Real.sqrt 2 / 10 := by field_simp
        _ ≤ 9 * Real.sqrt 2 / 10 := le_rfl
    · rw [cSeq_ge_fifteen n k (by omega), Nat.add_sub_cancel, mul_assoc,
        mul_div_cancel_left₀ _ (cSeq_pos (by omega) hk m).ne']
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hn225 : (225 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp : -(((m + 1 : ℕ) : ℝ) - 11) / 2 ≤ (-2 : ℝ) := by
        have hm15 : (15 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 15 ≤ m + 1)
        linarith
      have hkr : (k : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) - 11) / 2) ≤ 1 / 4 := by
        calc
          (k : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) - 11) / 2) ≤ (k : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
          _ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hk2 (by norm_num)
          _ = 1 / 4 := by norm_num
      have hnr : 1 + 4 / (n : ℝ) ≤ 229 / 225 := by
        have hdiv : 4 / (n : ℝ) ≤ 4 / 225 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn225
        linarith
      have hprod : (1 + (k : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ)) ≤
          229 / 180 := by
        calc
          _ ≤ (1 + 1 / 4 : ℝ) * (229 / 225) :=
            mul_le_mul (by linarith) hnr (by positivity) (by norm_num)
          _ = 229 / 180 := by norm_num
      have hsqrt : (229 / 180 : ℝ) ≤ 9 * Real.sqrt 2 / 10 := by
        have hsq : (229 / 162 : ℝ) ^ 2 ≤ 2 := by norm_num
        linarith [Real.le_sqrt_of_sq_le hsq]
      exact hprod.trans hsqrt

/-- Positivity of `Phi n k p m` for `0 < n`, `2 ≤ k`, `0 < p`. -/
theorem Phi_pos {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) {p : ℝ} (hp : 0 < p) (m : ℕ) :
    0 < Phi n k p m := by
  rw [Phi_def]
  have hc := cSeq_pos hn hk m
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  positivity

/-- Exact consecutive ratio identity for `Phi` (`eq:ratio:P(j):equality`). -/
theorem Phi_succ_div_eq {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) {p : ℝ} (hp : 0 < p) (j : ℕ) :
    Phi n k p (j + 1) / Phi n k p j =
      (cSeq n k (j + 1) / cSeq n k j) * Real.sqrt p * (j + 1 : ℝ) *
        (k : ℝ) ^ ((2 * (j : ℝ) + 3) / 4) * ((k : ℝ) - 1) / Real.sqrt 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hc0 : cSeq n k j ≠ 0 := (cSeq_pos hn hk j).ne'
  have hp_pow : p ^ (((j + 1 : ℕ) : ℝ) / 2 + 1) = p ^ ((j : ℝ) / 2 + 1) * Real.sqrt p := by
    rw [show (((j + 1 : ℕ) : ℝ) / 2 + 1) = ((j : ℝ) / 2 + 1) + (1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_add hp, Real.sqrt_eq_rpow]
  have htwo_pow : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ (-(j : ℝ) / 2) / Real.sqrt 2 := by
    rw [show -((j + 1 : ℕ) : ℝ) / 2 = -(j : ℝ) / 2 + (-(1 / 2 : ℝ)) by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv]
  have hk_pow : (k : ℝ) ^ ((((j + 1 : ℕ) : ℝ) ^ 2 + 2 * ((j + 1 : ℕ) : ℝ)) / 4) =
      (k : ℝ) ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4) * (k : ℝ) ^ ((2 * (j : ℝ) + 3) / 4) := by
    rw [show (((j + 1 : ℕ) : ℝ) ^ 2 + 2 * ((j + 1 : ℕ) : ℝ)) / 4 =
        ((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4 + (2 * (j : ℝ) + 3) / 4 by push_cast; ring,
      Real.rpow_add hk0]
  have hfac : (Nat.factorial (j + 1) : ℝ) = (j + 1 : ℝ) * (Nat.factorial j : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [Phi_def, Phi_def, hp_pow, htwo_pow, hk_pow, hfac, pow_succ]
  have hpos : (Nat.factorial j : ℝ) ≠ 0 ∧ p ^ ((j : ℝ) / 2 + 1) ≠ 0 ∧
      (2 : ℝ) ^ (-(j : ℝ) / 2) ≠ 0 ∧ ((k : ℝ) - 1) ^ j ≠ 0 ∧
      (k : ℝ) ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4) ≠ 0 :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  field_simp [hc0, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2]

private lemma sqrt_pLower_eq {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    Real.sqrt (pLower n k) = (1 / (n : ℝ)) * (k : ℝ) ^ (-Real.sqrt n + 1 / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [pLower_def, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hn0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hk0.le,
    show (-2 : ℝ) * (1 / 2) = -1 by norm_num,
    show (-2 * Real.sqrt n + 1) * (1 / 2) = -Real.sqrt n + 1 / 2 by ring,
    Real.rpow_neg_one, ← one_div]

private lemma Phi_succ_div_le_aux {n k : ℕ} (hn : 225 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) (j : ℕ) :
    Phi n k p (j + 1) / Phi n k p j ≤
      (((k : ℝ) - 1) * (j + 1 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkm1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hc_div : cSeq n k (j + 1) / cSeq n k j / Real.sqrt 2 ≤ 1 := by
    have h1 := div_le_div_of_nonneg_right (cSeq_div_le hn hk j) (Real.sqrt_nonneg 2)
    have h2 : 9 * Real.sqrt 2 / 10 / Real.sqrt 2 = 9 / 10 := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    linarith
  have hsqrt_p : Real.sqrt p ≤ (1 / (n : ℝ)) * (k : ℝ) ^ (-Real.sqrt n + 1 / 2) :=
    (Real.sqrt_le_sqrt hp).trans_eq (sqrt_pLower_eq (by omega) hk)
  rw [Phi_succ_div_eq (by omega) hk hp0 j]
  have hrhs_eq : (cSeq n k (j + 1) / cSeq n k j) * Real.sqrt p * (j + 1 : ℝ) *
      (k : ℝ) ^ ((2 * (j : ℝ) + 3) / 4) * ((k : ℝ) - 1) / Real.sqrt 2 =
      (cSeq n k (j + 1) / cSeq n k j / Real.sqrt 2) * (Real.sqrt p *
        ((j + 1 : ℝ) * (k : ℝ) ^ ((2 * (j : ℝ) + 3) / 4) * ((k : ℝ) - 1))) := by ring
  rw [hrhs_eq]
  calc
    _ ≤ 1 * (((1 / (n : ℝ)) * (k : ℝ) ^ (-Real.sqrt n + 1 / 2)) *
        ((j + 1 : ℝ) * (k : ℝ) ^ ((2 * (j : ℝ) + 3) / 4) * ((k : ℝ) - 1))) := by
      refine mul_le_mul hc_div (mul_le_mul_of_nonneg_right hsqrt_p (by positivity))
        (by positivity) zero_le_one
    _ = (((k : ℝ) - 1) * (j + 1 : ℝ) / (n : ℝ)) *
        ((k : ℝ) ^ (-Real.sqrt n + 1 / 2) * (k : ℝ) ^ ((2 * (j : ℝ) + 3) / 4)) := by ring
    _ = (((k : ℝ) - 1) * (j + 1 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ (((j : ℝ) + 5 / 2 - 2 * Real.sqrt n) / 2) := by
      rw [← Real.rpow_add hk0, show (-Real.sqrt n + 1 / 2) + (2 * (j : ℝ) + 3) / 4 =
        ((j : ℝ) + 5 / 2 - 2 * Real.sqrt n) / 2 by ring]
    _ ≤ (((k : ℝ) - 1) * (j + 1 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith))
        (by positivity)

/-- Sharper consecutive `Phi` ratio retaining `(k - 1)`, used in `\label{lem:sumdom:d}` (b). -/
theorem Phi_succ_div_le_mul_k_minus_one {n k : ℕ} (hn : 225 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) {m : ℕ} (hm : 2 ≤ m) :
    Phi n k p (m - 1) / Phi n k p (m - 2) ≤
      (((k : ℝ) - 1) * ((m : ℝ) - 1) / (n : ℝ)) *
        (k : ℝ) ^ (((m : ℝ) + 2 - 2 * Real.sqrt n) / 2) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have h1 : Phi n k p (m - 1) / Phi n k p (m - 2) ≤
      (((k : ℝ) - 1) * (((m - 2 : ℕ) : ℝ) + 1) / (n : ℝ)) *
        (k : ℝ) ^ ((((m - 2 : ℕ) : ℝ) + 3 - 2 * Real.sqrt n) / 2) := by
    have hm1 : (m - 2) + 1 = m - 1 := by omega
    rw [← hm1]
    exact Phi_succ_div_le_aux hn hk hp0 hp (m - 2)
  have hm_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub hm]; norm_num
  rw [hm_cast] at h1
  have h2 : (((k : ℝ) - 1) * ((m : ℝ) - 2 + 1) / (n : ℝ)) *
      (k : ℝ) ^ (((m : ℝ) - 2 + 3 - 2 * Real.sqrt n) / 2) ≤
      (((k : ℝ) - 1) * ((m : ℝ) - 1) / (n : ℝ)) *
        (k : ℝ) ^ (((m : ℝ) + 2 - 2 * Real.sqrt n) / 2) := by
    rw [show (m : ℝ) - 2 + 1 = (m : ℝ) - 1 by ring]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnn : 0 ≤ ((k : ℝ) - 1) * ((m : ℝ) - 1) / (n : ℝ) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) hnn
  exact h1.trans h2

/-- **Consecutive `Phi` ratio bound**:
for `225 ≤ n`, `2 ≤ k`, and `0 < p ≤ pLower n k`. -/
theorem lem_ratio_Phi_estimate {n k : ℕ} (hn : 225 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) (j : ℕ) :
    Phi n k p (j + 1) / Phi n k p j ≤
      ((j + 1 : ℝ) / (n : ℝ)) * (k : ℝ) ^ (((j : ℝ) + 5 - 2 * Real.sqrt n) / 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have haux := Phi_succ_div_le_aux hn hk hp0 hp j
  have hkm1 : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
  have hle : (((k : ℝ) - 1) * (j + 1 : ℝ) / (n : ℝ)) *
      (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) ≤
      ((j + 1 : ℝ) / (n : ℝ)) * (k : ℝ) * (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) := by
    have hrw : (((k : ℝ) - 1) * (j + 1 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) =
        ((j + 1 : ℝ) / (n : ℝ)) * ((k : ℝ) - 1) *
          (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkm1 (by positivity)) (by positivity)
  have hmerge : (k : ℝ) * (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) =
      (k : ℝ) ^ (((j : ℝ) + 5 - 2 * Real.sqrt n) / 2) := by
    nth_rw 1 [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_add hk0, show 1 + ((j : ℝ) + 3 - 2 * Real.sqrt n) / 2 =
      ((j : ℝ) + 5 - 2 * Real.sqrt n) / 2 by ring]
  exact haux.trans (hle.trans_eq (by rw [mul_assoc, hmerge]))

end PhiAndCSeqRatios

end Papers.arxiv_2406_13341


