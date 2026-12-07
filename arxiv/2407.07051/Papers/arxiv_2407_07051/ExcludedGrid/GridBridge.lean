module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridAbsorb

/-!
# Excluded Grid Theorem Helper: `GridBridge`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section GridBridge

variable {V ι : Type*}

/-- Effective weight from `x` to super-cluster `D i`, respecting frozen domain `A₀` if set. -/
@[expose] def wtEff [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (frozen : Finset V → Option (Finset (Finset V))) (D : ι → Finset (Finset V))
    (x : Finset V) (i : ι) : ℕ :=
  match frozen x with
  | some A₀ => wtBetween H {x} (D i ∩ A₀)
  | none => wtBetween H {x} (D i)

@[simp]
theorem wtEff_none [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {frozen : Finset V → Option (Finset (Finset V))} {D : ι → Finset (Finset V)}
    {x : Finset V} (hx : frozen x = none) (i : ι) :
    wtEff H frozen D x i = wtBetween H {x} (D i) := by
  simp [wtEff, hx]

@[simp]
theorem wtEff_some [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {frozen : Finset V → Option (Finset (Finset V))} {D : ι → Finset (Finset V)}
    {x : Finset V} {A₀ : Finset (Finset V)} (hx : frozen x = some A₀) (i : ι) :
    wtEff H frozen D x i = wtBetween H {x} (D i ∩ A₀) := by
  simp [wtEff, hx]

/-- **Stage 2 Merge-Bridge Theorem**: given `≥ 2` pairwise-disjoint `3/4`-absorbed super-clusters
whose connected components each have boundary `≥ w / 2`, either there is a Case 1 direct-edge
pair `(i₁, i₂)` with `w ≤ 16 * d * wtBetween H (D i₁) (D i₂)`, or a Case 2 bridge pair
`(i₁, i₂)` with a bridge subset `X ⊆ S_clean` of low-degree clusters carrying flow
`≥ w / (220 * d)`. -/
theorem exists_merge_bridge [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {π : Finset (Finset V)} {t w : ℕ}
    (ht : 1 ≤ t) (hw : 4 ≤ w) (hpart : IsClusterPartition π)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) H)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    (hsmall_sparse : ∀ U ⊆ π.filter fun C ↦ degM H C < w,
      100 * #(internalCutEdges H U) ≤ cutM H U)
    {I : Finset ι} {D : ι → Finset (Finset V)}
    (hI2 : 2 ≤ #I)
    (hD_sub : ∀ i ∈ I, D i ⊆ π)
    (hD_disj : (I : Set ι).PairwiseDisjoint D)
    (hD_ne : ∀ i ∈ I, (D i).Nonempty)
    (hS_small : π \ I.biUnion D ⊆ π.filter fun C ↦ degM H C < w)
    (hcomp_bd : ∀ i ∈ I, ∀ K ∈ clusterComps H (D i), w / 2 ≤ cutM H K)
    (h34 : ∀ i ∈ I, ∀ x ∈ π \ I.biUnion D, 4 * wtBetween H {x} (D i) < 3 * degM H x)
    (frozen : Finset V → Option (Finset (Finset V)))
    (hfrozen : ∀ x ∈ π \ I.biUnion D, ∀ A₀, frozen x = some A₀ →
      A₀ ⊆ I.biUnion D ∧ 7 * degM H x ≤ 8 * wtBetween H {x} A₀ ∧
      #(I.filter fun i ↦ (D i ∩ A₀).Nonempty) < 16 * 2 ^ t) :
    let d := 2 ^ t
    let S_clean := π \ I.biUnion D
    (∃ i₁ ∈ I, ∃ i₂ ∈ I, i₁ ≠ i₂ ∧
      w ≤ 16 * d * wtBetween H (D i₁) (D i₂)) ∨
    (∃ i₁ ∈ I, ∃ i₂ ∈ I, ∃ X ⊆ S_clean, i₁ ≠ i₂ ∧
      (∀ x ∈ X, match frozen x with
        | some A₀ => (D i₁ ∩ A₀).Nonempty ∧ (D i₂ ∩ A₀).Nonempty
        | none =>
            7 * degM H x ≤ 8 * wtBetween H {x} (I.biUnion D) ∧
            #(I.filter fun i ↦ 0 < wtBetween H {x} (D i)) < 16 * d ∧
            0 < wtBetween H {x} (D i₁) ∧ 0 < wtBetween H {x} (D i₂)) ∧
      w ≤ 220 * d * ∑ x ∈ X, min (wtEff H frozen D x i₁) (wtEff H frozen D x i₂)) := by
  classical
  intro d S_clean
  have hd_pos : 0 < d := by positivity
  let U_all : Finset (Finset V) := I.biUnion D
  have hU_sub : U_all ⊆ π := Finset.biUnion_subset.mpr hD_sub
  have hS_sub : S_clean ⊆ π := Finset.sdiff_subset
  let CompAll : Finset (Σ _ : ι, Finset (Finset V)) :=
    I.sigma fun i ↦ clusterComps H (D i)
  let C_tot : ℕ := #CompAll
  have hComp_card : C_tot = ∑ i ∈ I, #(clusterComps H (D i)) :=
    Finset.card_sigma I (fun i ↦ clusterComps H (D i))
  have hComp_pos : 0 < C_tot := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < #I)
    have hc_props := clusterComps_props hpart (hD_sub i₀ hi₀) hC_conn
    obtain ⟨C₀, hC₀⟩ := hD_ne i₀ hi₀
    have hmem : C₀ ∈ (clusterComps H (D i₀)).biUnion id := hc_props.2.2.1.symm ▸ hC₀
    rcases Finset.mem_biUnion.mp hmem with ⟨K₀, hK₀, -⟩
    exact Finset.card_pos.mpr ⟨⟨i₀, K₀⟩, Finset.mem_sigma.mpr ⟨hi₀, hK₀⟩⟩
  let compVerts : (Σ _ : ι, Finset (Finset V)) → Finset V := fun p ↦ p.2.biUnion id
  have hCV_ne : ∀ p ∈ CompAll, (compVerts p).Nonempty := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hi, hK⟩
    have hc := clusterComps_props hpart (hD_sub p.1 hi) hC_conn
    obtain ⟨C, hCK⟩ := (hc.1 p.2 hK).1
    obtain ⟨v, hv⟩ := hpart.1 C (hD_sub p.1 hi ((hc.1 p.2 hK).2 hCK))
    exact ⟨v, Finset.mem_biUnion.mpr ⟨C, hCK, hv⟩⟩
  have hCV_conn : ∀ p ∈ CompAll, (H.induce (compVerts p : Set V)).Connected := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hi, hK⟩
    exact (clusterComps_props hpart (hD_sub p.1 hi) hC_conn).2.2.2.2.1 p.2 hK
  have hCV_disj : (CompAll : Set (Σ _ : ι, Finset (Finset V))).PairwiseDisjoint compVerts := by
    intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁) with ⟨hi₁, hK₁⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂) with ⟨hi₂, hK₂⟩
    have hc₁ := clusterComps_props hpart (hD_sub p₁.1 hi₁) hC_conn
    have hc₂ := clusterComps_props hpart (hD_sub p₂.1 hi₂) hC_conn
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_biUnion.mp hv1 with ⟨C₁, hC₁, hvC₁⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨C₂, hC₂, hvC₂⟩
    have hCne : C₁ ≠ C₂ := by
      intro heq; subst heq
      by_cases hi : p₁.1 = p₂.1
      · rcases p₁ with ⟨i₁, K₁⟩; rcases p₂ with ⟨i₂, K₂⟩
        dsimp only at hi; subst hi
        have hKne : K₁ ≠ K₂ := fun h ↦ hne (by subst h; rfl)
        exact Finset.disjoint_left.mp (hc₁.2.1 hK₁ hK₂ hKne) hC₁ hC₂
      · exact Finset.disjoint_left.mp (hD_disj hi₁ hi₂ hi)
          ((hc₁.1 p₁.2 hK₁).2 hC₁) ((hc₂.1 p₂.2 hK₂).2 hC₂)
    exact Finset.disjoint_left.mp (hpart.2.1 (hD_sub p₁.1 hi₁ ((hc₁.1 p₁.2 hK₁).2 hC₁))
      (hD_sub p₂.1 hi₂ ((hc₂.1 p₂.2 hK₂).2 hC₂)) hCne) hvC₁ hvC₂
  let E_tot : ℕ := ∑ i ∈ I, cutM H (D i)
  have hEtot_ge : C_tot * (w / 2) ≤ E_tot := by
    rw [hComp_card, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hc := clusterComps_props hpart (hD_sub i hi) hC_conn
    rw [hc.2.2.2.2.2]
    calc #(clusterComps H (D i)) * (w / 2)
        = ∑ _K ∈ clusterComps H (D i), (w / 2) := by simp
      _ ≤ ∑ K ∈ clusterComps H (D i), cutM H K :=
          Finset.sum_le_sum fun K hK ↦ hcomp_bd i hi K hK
  let E_dir : ℕ := ∑ i ∈ I, ∑ j ∈ I.erase i, wtBetween H (D i) (D j)
  have hEtot_eq : E_tot = E_dir + cutM H S_clean := by
    have hper (i : ι) (hi : i ∈ I) :
        cutM H (D i) =
          (∑ j ∈ I.erase i, wtBetween H (D i) (D j)) + wtBetween H (D i) S_clean := by
      rw [cutM_eq_wtBetween_sdiff H hpart (hD_sub i hi),
        wtBetween_eq_sum H hpart (hD_sub i hi) Finset.sdiff_subset Finset.disjoint_sdiff]
      have hsp : π \ D i = ((I.erase i).biUnion D) ∪ S_clean := by
        ext C
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase,
          S_clean]
        constructor
        · rintro ⟨hCπ, hCnDi⟩
          by_cases hCU : ∃ j ∈ I, C ∈ D j
          · rcases hCU with ⟨j, hjI, hCDj⟩
            exact Or.inl ⟨j, ⟨fun h ↦ hCnDi (h ▸ hCDj), hjI⟩, hCDj⟩
          · exact Or.inr ⟨hCπ, hCU⟩
        · rintro (⟨j, ⟨hne, hjI⟩, hCDj⟩ | ⟨hCπ, hCnU⟩)
          · exact ⟨hD_sub j hjI hCDj, Finset.disjoint_right.mp (hD_disj hi hjI hne.symm) hCDj⟩
          · exact ⟨hCπ, fun hCDi ↦ hCnU ⟨i, hi, hCDi⟩⟩
      have hdisj_sp : Disjoint ((I.erase i).biUnion D) S_clean :=
        Finset.disjoint_left.mpr fun C h1 h2 ↦ by
          rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, hCDj⟩
          exact (Finset.mem_sdiff.mp h2).2
            (Finset.mem_biUnion.mpr ⟨j, (Finset.mem_erase.mp hj).2, hCDj⟩)
      rw [hsp, Finset.sum_congr rfl fun C _ ↦ Finset.sum_union hdisj_sp, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_congr rfl fun C _ ↦
            Finset.sum_biUnion (hD_disj.subset (by exact_mod_cast Finset.erase_subset i I)),
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases Finset.mem_erase.mp hj with ⟨hne, hjI⟩
        exact (wtBetween_eq_sum H hpart (hD_sub i hi) (hD_sub j hjI)
          (hD_disj hi hjI hne.symm)).symm
      · exact (wtBetween_eq_sum H hpart (hD_sub i hi) hS_sub
          (Finset.disjoint_sdiff.mono_left (Finset.subset_biUnion_of_mem D hi))).symm
    have hcutS : cutM H S_clean = ∑ i ∈ I, wtBetween H (D i) S_clean := by
      rw [cutM_sdiff H hpart hU_sub, cutM_eq_wtBetween_sdiff H hpart hU_sub,
        wtBetween_eq_sum H hpart hU_sub hS_sub Finset.disjoint_sdiff,
        Finset.sum_biUnion hD_disj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact (wtBetween_eq_sum H hpart (hD_sub i hi) hS_sub
        (Finset.disjoint_sdiff.mono_left (Finset.subset_biUnion_of_mem D hi))).symm
    dsimp only [E_tot, E_dir]
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, hcutS]
  have hw_half : 3 * w ≤ 8 * (w / 2) := by omega
  by_cases hcase1 : E_tot ≤ 2 * E_dir
  · -- Case 1: direct edges between distinct super-clusters carry ≥ 1/2 of `E_tot`
    left
    let Gc : SimpleGraph CompAll :=
      { Adj := fun p q ↦ p ≠ q ∧ (edgeBetween H (compVerts p.1) (compVerts q.1)).Nonempty
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeBetween_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hGc_minor : IsMinor Gc H := by
      refine ⟨fun p ↦ (compVerts p.1 : Set V), ?_, ?_, ?_, ?_⟩
      · intro p; exact Finset.coe_nonempty.mpr (hCV_ne p.1 p.2)
      · intro p; exact hCV_conn p.1 p.2
      · intro p q hne
        exact Finset.disjoint_coe.mpr (hCV_disj p.2 q.2 (fun h ↦ hne (Subtype.ext h)))
      · intro p q hadj
        obtain ⟨e, he⟩ := hadj.2
        rcases e with ⟨u, v⟩
        rw [mem_edgeBetween] at he
        rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨u, hu, v, hv, he.1⟩
        · exact ⟨v, hv, u, hu, he.1.symm⟩
    have hGc_free : ¬ IsMinor (completeGraph (Fin t)) Gc := fun hm ↦ hfree (hm.trans hGc_minor)
    have hGc_edges := card_ordered_adj_le_of_not_isMinor_completeGraph ht hGc_free
    let P_act := (I ×ˢ I).filter fun p : ι × ι ↦
      p.1 ≠ p.2 ∧ 0 < wtBetween H (D p.1) (D p.2)
    have hP_card : #P_act ≤ 2 * d * C_tot := by
      let adjPairs := (Finset.univ ×ˢ Finset.univ).filter fun pq : CompAll × CompAll ↦
        Gc.Adj pq.1 pq.2
      have hsurj : P_act ⊆ adjPairs.image fun pq ↦ (pq.1.1.1, pq.2.1.1) := by
        intro ⟨i, j⟩ hij
        rcases Finset.mem_filter.mp hij with ⟨hIJ, hne, hwt⟩
        rcases Finset.mem_product.mp hIJ with ⟨hi, hj⟩
        have hci := clusterComps_props hpart (hD_sub i hi) hC_conn
        have hcj := clusterComps_props hpart (hD_sub j hj) hC_conn
        rw [wtBetween_eq_sum H hpart (hD_sub i hi) (hD_sub j hj) (hD_disj hi hj hne),
          ← hci.2.2.1, Finset.sum_biUnion hci.2.1] at hwt
        simp only [id_eq] at hwt
        have hex1 : ∃ K₁ ∈ clusterComps H (D i),
            0 < ∑ C ∈ K₁, ∑ D' ∈ D j, #(edgeBetween H C D') := by
          by_contra hall; push Not at hall
          have hz : ∑ K₁ ∈ clusterComps H (D i),
              ∑ C ∈ K₁, ∑ D' ∈ D j, #(edgeBetween H C D') = 0 :=
            Finset.sum_eq_zero fun K₁ hK₁ ↦ Nat.eq_zero_of_le_zero (hall K₁ hK₁)
          omega
        obtain ⟨K₁, hK₁, hpos1⟩ := hex1
        rw [← hcj.2.2.1, Finset.sum_congr rfl fun C _ ↦ Finset.sum_biUnion hcj.2.1,
          Finset.sum_comm] at hpos1
        simp only [id_eq] at hpos1
        have hex2 : ∃ K₂ ∈ clusterComps H (D j),
            0 < ∑ C ∈ K₁, ∑ D' ∈ K₂, #(edgeBetween H C D') := by
          by_contra hall; push Not at hall
          have hz : ∑ K₂ ∈ clusterComps H (D j),
              ∑ C ∈ K₁, ∑ D' ∈ K₂, #(edgeBetween H C D') = 0 :=
            Finset.sum_eq_zero fun K₂ hK₂ ↦ Nat.eq_zero_of_le_zero (hall K₂ hK₂)
          omega
        obtain ⟨K₂, hK₂, hpos2⟩ := hex2
        have hK₁sub := (hci.1 K₁ hK₁).2.trans (hD_sub i hi)
        have hK₂sub := (hcj.1 K₂ hK₂).2.trans (hD_sub j hj)
        have hKdisj : Disjoint K₁ K₂ :=
          (hD_disj hi hj hne).mono (hci.1 K₁ hK₁).2 (hcj.1 K₂ hK₂).2
        rw [← wtBetween_eq_sum H hpart hK₁sub hK₂sub hKdisj] at hpos2
        let p₁ : CompAll := ⟨⟨i, K₁⟩, Finset.mem_sigma.mpr ⟨hi, hK₁⟩⟩
        let p₂ : CompAll := ⟨⟨j, K₂⟩, Finset.mem_sigma.mpr ⟨hj, hK₂⟩⟩
        have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg (fun z : CompAll ↦ z.1.1) h)
        refine Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hpne, Finset.card_pos.mp hpos2⟩, rfl⟩
      calc #P_act ≤ #(adjPairs.image fun pq ↦ (pq.1.1.1, pq.2.1.1)) := Finset.card_le_card hsurj
        _ ≤ #adjPairs := Finset.card_image_le
        _ ≤ 2 * d * Fintype.card CompAll := hGc_edges
        _ = 2 * d * C_tot := by rw [Fintype.card_coe]
    have hEdir_sum : E_dir = ∑ p ∈ P_act, wtBetween H (D p.1) (D p.2) := by
      have h1 : E_dir = ∑ p ∈ (I ×ˢ I).filter (fun p : ι × ι ↦ p.1 ≠ p.2),
          wtBetween H (D p.1) (D p.2) := by
        dsimp only [E_dir]
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun ⟨hne, hj⟩ ↦ ⟨hj, hne.symm⟩,
          fun ⟨hj, hne⟩ ↦ ⟨hne.symm, hj⟩⟩
      rw [h1]
      symm
      refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
      · rcases Finset.mem_filter.mp hp with ⟨hIJ, hne, _⟩
        exact Finset.mem_filter.mpr ⟨hIJ, hne⟩
      · rcases Finset.mem_filter.mp hp with ⟨hIJ, hne⟩
        by_contra hnz
        exact hnot (Finset.mem_filter.mpr ⟨hIJ, hne, Nat.pos_of_ne_zero hnz⟩)
    have hEdir_pos : 0 < E_dir := by
      have : 0 < C_tot * (w / 2) := Nat.mul_pos hComp_pos (by omega)
      omega
    have hP_ne : P_act.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hEdir_sum
      omega
    obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image P_act
      (fun p ↦ wtBetween H (D p.1) (D p.2)) hP_ne
    have hsum_le : E_dir ≤ #P_act * wtBetween H (D p₀.1) (D p₀.2) := by
      rw [hEdir_sum]
      calc ∑ p ∈ P_act, wtBetween H (D p.1) (D p.2)
          ≤ ∑ _p ∈ P_act, wtBetween H (D p₀.1) (D p₀.2) := Finset.sum_le_sum hmax
        _ = #P_act * wtBetween H (D p₀.1) (D p₀.2) := by simp
    have hle1 : E_dir ≤ 2 * d * C_tot * wtBetween H (D p₀.1) (D p₀.2) :=
      hsum_le.trans (Nat.mul_le_mul_right _ hP_card)
    have hmul : C_tot * (3 * w) ≤ C_tot * (32 * d * wtBetween H (D p₀.1) (D p₀.2)) := by
      have h1 : C_tot * (3 * w) ≤ 8 * (C_tot * (w / 2)) := by
        calc C_tot * (3 * w) ≤ C_tot * (8 * (w / 2)) := Nat.mul_le_mul_left _ hw_half
          _ = 8 * (C_tot * (w / 2)) := by ring
      have h2 : 8 * (C_tot * (w / 2)) ≤ 16 * E_dir := by omega
      have h3 : 16 * E_dir ≤ C_tot * (32 * d * wtBetween H (D p₀.1) (D p₀.2)) := by
        have := Nat.mul_le_mul_left 16 hle1
        linarith
      exact h1.trans (h2.trans h3)
    have hfinal : 3 * w ≤ 32 * d * wtBetween H (D p₀.1) (D p₀.2) :=
      Nat.le_of_mul_le_mul_left hmul hComp_pos
    have hfinal' : 3 * w ≤ 3 * (16 * d * wtBetween H (D p₀.1) (D p₀.2)) := by linarith
    rcases Finset.mem_filter.mp hp₀ with ⟨hIJ, hne, _⟩
    rcases Finset.mem_product.mp hIJ with ⟨hi₁, hi₂⟩
    exact ⟨p₀.1, hi₁, p₀.2, hi₂, hne, by omega⟩
  · -- Case 2: clean small clusters carry ≥ 1/2 of `E_tot`
    right
    have hcutS_ge_Etot : E_tot ≤ 2 * cutM H S_clean := by omega
    have hcutS_Cw : 3 * C_tot * w ≤ 16 * cutM H S_clean := by
      have h1 : 3 * C_tot * w ≤ 8 * (C_tot * (w / 2)) := by
        calc 3 * C_tot * w = C_tot * (3 * w) := by ring
          _ ≤ C_tot * (8 * (w / 2)) := Nat.mul_le_mul_left _ hw_half
          _ = 8 * (C_tot * (w / 2)) := by ring
      omega
    let extW : Finset V → ℕ := fun x ↦ wtBetween H {x} U_all
    let intW : Finset V → ℕ := fun x ↦ wtBetween H {x} (S_clean.erase x)
    have hdeg_split (x : Finset V) (hx : x ∈ S_clean) : degM H x = extW x + intW x := by
      have hxπ : x ∈ π := hS_sub hx
      have hxnU : x ∉ U_all := (Finset.mem_sdiff.mp hx).2
      rw [degM_eq_sum_sdiff H hpart hxπ]
      have hsp : π.erase x = U_all ∪ S_clean.erase x := by
        ext C
        simp only [Finset.mem_erase, Finset.mem_union, S_clean, U_all, Finset.mem_sdiff]
        by_cases hCU : C ∈ I.biUnion D
        · have hne : C ≠ x := fun h ↦ hxnU (h ▸ hCU)
          simp [hCU, hne, hU_sub hCU]
        · by_cases hxC : C = x <;> simp_all [Finset.mem_biUnion]
      have hdisj_sp : Disjoint U_all (S_clean.erase x) :=
        Finset.disjoint_left.mpr fun C h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp h2).2).2 h1
      rw [hsp, Finset.sum_union hdisj_sp,
        ← wtBetween_singleton_left H hpart hxπ hU_sub hxnU,
        ← wtBetween_singleton_left H hpart hxπ ((Finset.erase_subset x S_clean).trans hS_sub)
          (Finset.notMem_erase x S_clean)]
    have hsum_ext : ∑ x ∈ S_clean, extW x = cutM H S_clean := by
      rw [cutM_eq_wtBetween_sdiff H hpart hS_sub, Finset.sdiff_sdiff_eq_self hU_sub,
        wtBetween_eq_sum H hpart hS_sub hU_sub Finset.sdiff_disjoint]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact wtBetween_singleton_left H hpart (hS_sub hx) hU_sub (Finset.mem_sdiff.mp hx).2
    have hsum_int : ∑ x ∈ S_clean, intW x = 2 * #(internalCutEdges H S_clean) := by
      have hSdisj : (S_clean : Set (Finset V)).PairwiseDisjoint id :=
        hpart.2.1.subset (by exact_mod_cast hS_sub)
      have hhand := sum_card_edgeCut_eq H hSdisj
      have hsum_deg : ∑ x ∈ S_clean, degM H x =
          (∑ x ∈ S_clean, extW x) + ∑ x ∈ S_clean, intW x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hdeg_split
      have hhand' : ∑ x ∈ S_clean, degM H x =
          2 * #(internalCutEdges H S_clean) + cutM H S_clean := hhand
      omega
    have hsp_S : 100 * #(internalCutEdges H S_clean) ≤ cutM H S_clean :=
      hsmall_sparse S_clean hS_small
    let S_bad := S_clean.filter fun x ↦ (frozen x).isNone ∧ degM H x < 8 * intW x
    let R_16 := (S_clean \ S_bad).filter fun x ↦
      (frozen x).isNone ∧ 16 * d ≤ #(I.filter fun i ↦ 0 < wtBetween H {x} (D i))
    let S_low := (S_clean \ S_bad) \ R_16
    have hbad_sum : 50 * ∑ x ∈ S_bad, extW x ≤ 8 * cutM H S_clean := by
      have h1 : ∑ x ∈ S_bad, extW x ≤ 8 * ∑ x ∈ S_clean, intW x := by
        calc ∑ x ∈ S_bad, extW x
            ≤ ∑ x ∈ S_bad, 8 * intW x := Finset.sum_le_sum fun x hx ↦ by
              have hlt := (Finset.mem_filter.mp hx).2.2
              have hds := hdeg_split x (Finset.mem_filter.mp hx).1
              omega
          _ = 8 * ∑ x ∈ S_bad, intW x := (Finset.mul_sum ..).symm
          _ ≤ 8 * ∑ x ∈ S_clean, intW x := Nat.mul_le_mul_left 8
              (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      omega
    have hR16_card : 15 * #R_16 ≤ C_tot := by
      let GB : SimpleGraph (CompAll ⊕ R_16) :=
        { Adj := fun a b ↦ match a, b with
            | Sum.inl p, Sum.inr x => (edgeBetween H (compVerts p.1) x.1).Nonempty
            | Sum.inr x, Sum.inl p => (edgeBetween H x.1 (compVerts p.1)).Nonempty
            | _, _ => False
          symm := ⟨fun a b h ↦ by
            rcases a with p | x <;> rcases b with q | y <;>
              first | exact h | (dsimp only at h ⊢; rw [edgeBetween_comm]; exact h)⟩
          loopless := ⟨fun a ↦ by cases a <;> simp⟩ }
      have hGB_minor : IsMinor GB H := by
        refine ⟨fun a ↦ match a with
          | Sum.inl p => (compVerts p.1 : Set V)
          | Sum.inr x => (x.1 : Set V), ?_, ?_, ?_, ?_⟩
        · rintro (p | x)
          · exact Finset.coe_nonempty.mpr (hCV_ne p.1 p.2)
          · have hxS : x.1 ∈ S_clean := (Finset.mem_sdiff.mp (Finset.mem_filter.mp x.2).1).1
            exact Finset.coe_nonempty.mpr (hpart.1 x.1 (hS_sub hxS))
        · rintro (p | x)
          · exact hCV_conn p.1 p.2
          · have hxS : x.1 ∈ S_clean := (Finset.mem_sdiff.mp (Finset.mem_filter.mp x.2).1).1
            exact hC_conn x.1 (hS_sub hxS)
        · rintro (p₁ | x₁) (p₂ | x₂) hne
          · exact Finset.disjoint_coe.mpr (hCV_disj p₁.2 p₂.2
              (fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))))
          · refine Finset.disjoint_coe.mpr (Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_)
            rcases Finset.mem_biUnion.mp hv1 with ⟨C, hC, hvC⟩
            rcases Finset.mem_sigma.mp p₁.2 with ⟨hi, hK⟩
            have hc := clusterComps_props hpart (hD_sub p₁.1.1 hi) hC_conn
            have hCU : C ∈ U_all :=
              Finset.mem_biUnion.mpr ⟨p₁.1.1, hi, (hc.1 p₁.1.2 hK).2 hC⟩
            have hxS : x₂.1 ∈ S_clean := (Finset.mem_sdiff.mp (Finset.mem_filter.mp x₂.2).1).1
            have hCne : C ≠ x₂.1 := fun h ↦ (Finset.mem_sdiff.mp hxS).2 (h ▸ hCU)
            exact Finset.disjoint_left.mp (hpart.2.1 (hU_sub hCU) (hS_sub hxS) hCne) hvC hv2
          · refine Finset.disjoint_coe.mpr (Finset.disjoint_right.mpr fun v hv2 hv1 ↦ ?_)
            rcases Finset.mem_biUnion.mp hv2 with ⟨C, hC, hvC⟩
            rcases Finset.mem_sigma.mp p₂.2 with ⟨hi, hK⟩
            have hc := clusterComps_props hpart (hD_sub p₂.1.1 hi) hC_conn
            have hCU : C ∈ U_all :=
              Finset.mem_biUnion.mpr ⟨p₂.1.1, hi, (hc.1 p₂.1.2 hK).2 hC⟩
            have hxS : x₁.1 ∈ S_clean := (Finset.mem_sdiff.mp (Finset.mem_filter.mp x₁.2).1).1
            have hCne : x₁.1 ≠ C := fun h ↦ (Finset.mem_sdiff.mp hxS).2 (h ▸ hCU)
            exact Finset.disjoint_left.mp (hpart.2.1 (hS_sub hxS) (hU_sub hCU) hCne) hv1 hvC
          · have hx₁S : x₁.1 ∈ S_clean :=
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp x₁.2).1).1
            have hx₂S : x₂.1 ∈ S_clean :=
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp x₂.2).1).1
            exact Finset.disjoint_coe.mpr (hpart.2.1 (hS_sub hx₁S) (hS_sub hx₂S)
              (fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))))
        · rintro (p₁ | x₁) (p₂ | x₂) hadj
          · exact False.elim hadj
          · obtain ⟨e, he⟩ := hadj
            rcases e with ⟨u, v⟩
            rw [mem_edgeBetween] at he
            rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact ⟨u, hu, v, hv, he.1⟩
            · exact ⟨v, hv, u, hu, he.1.symm⟩
          · obtain ⟨e, he⟩ := hadj
            rcases e with ⟨u, v⟩
            rw [mem_edgeBetween] at he
            rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact ⟨u, hu, v, hv, he.1⟩
            · exact ⟨v, hv, u, hu, he.1.symm⟩
          · exact False.elim hadj
      have hGB_free : ¬ IsMinor (completeGraph (Fin t)) GB := fun hm ↦ hfree (hm.trans hGB_minor)
      have hGB_edges := card_ordered_adj_le_of_not_isMinor_completeGraph ht hGB_free
      have hdeg_R : ∀ x : R_16,
          16 * d ≤ #(Finset.univ.filter fun p : CompAll ↦ GB.Adj (Sum.inr x) (Sum.inl p)) := by
        intro x
        have hxR := (Finset.mem_filter.mp x.2).2.2
        have hxS : x.1 ∈ S_clean := (Finset.mem_sdiff.mp (Finset.mem_filter.mp x.2).1).1
        refine hxR.trans ?_
        have hsurj : (I.filter fun i ↦ 0 < wtBetween H {x.1} (D i)) ⊆
            (Finset.univ.filter fun p : CompAll ↦ GB.Adj (Sum.inr x) (Sum.inl p)).image
              fun p ↦ p.1.1 := by
          intro i hi_f
          rcases Finset.mem_filter.mp hi_f with ⟨hiI, hwt⟩
          have hc := clusterComps_props hpart (hD_sub i hiI) hC_conn
          have hxnDi : x.1 ∉ D i := fun h ↦
            (Finset.mem_sdiff.mp hxS).2 (Finset.mem_biUnion.mpr ⟨i, hiI, h⟩)
          rw [wtBetween_singleton_left H hpart (hS_sub hxS) (hD_sub i hiI) hxnDi,
            ← hc.2.2.1, Finset.sum_biUnion hc.2.1] at hwt
          simp only [id_eq] at hwt
          have hex : ∃ K ∈ clusterComps H (D i), 0 < ∑ C ∈ K, #(edgeBetween H x.1 C) := by
            by_contra hall; push Not at hall
            have hz : ∑ K ∈ clusterComps H (D i), ∑ C ∈ K, #(edgeBetween H x.1 C) = 0 :=
              Finset.sum_eq_zero fun K hK ↦ Nat.eq_zero_of_le_zero (hall K hK)
            omega
          obtain ⟨K, hK, hpos⟩ := hex
          have hKsub : K ⊆ D i := (hc.1 K hK).2
          rw [← wtBetween_singleton_left H hpart (hS_sub hxS) (hKsub.trans (hD_sub i hiI))
            (fun h ↦ hxnDi (hKsub h))] at hpos
          let p : CompAll := ⟨⟨i, K⟩, Finset.mem_sigma.mpr ⟨hiI, hK⟩⟩
          refine Finset.mem_image.mpr
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          refine Finset.card_pos.mp ?_
          rw [wtBetween_def] at hpos
          simpa [compVerts, Finset.biUnion_singleton] using hpos
        exact (Finset.card_le_card hsurj).trans Finset.card_image_le
      have hcard_ge : 32 * d * #R_16 ≤
          #((Finset.univ ×ˢ Finset.univ).filter
            fun ab : (CompAll ⊕ R_16) × (CompAll ⊕ R_16) ↦ GB.Adj ab.1 ab.2) := by
        let S1 := (Finset.univ : Finset R_16).biUnion fun x ↦
          (Finset.univ.filter fun p : CompAll ↦ GB.Adj (Sum.inr x) (Sum.inl p)).image
            fun p ↦ ((Sum.inr x : CompAll ⊕ R_16), (Sum.inl p : CompAll ⊕ R_16))
        let S2 := (Finset.univ : Finset R_16).biUnion fun x ↦
          (Finset.univ.filter fun p : CompAll ↦ GB.Adj (Sum.inr x) (Sum.inl p)).image
            fun p ↦ ((Sum.inl p : CompAll ⊕ R_16), (Sum.inr x : CompAll ⊕ R_16))
        have hdisj12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro ab h1 h2
          rcases Finset.mem_biUnion.mp h1 with ⟨x, -, h1'⟩
          rcases Finset.mem_image.mp h1' with ⟨p, -, rfl⟩
          rcases Finset.mem_biUnion.mp h2 with ⟨y, -, h2'⟩
          rcases Finset.mem_image.mp h2' with ⟨q, -, heq⟩
          cases heq
        have hsub : S1 ∪ S2 ⊆
            (Finset.univ ×ˢ Finset.univ).filter fun ab ↦ GB.Adj ab.1 ab.2 := by
          intro ab hab
          rcases Finset.mem_union.mp hab with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨x, -, h1'⟩
            rcases Finset.mem_image.mp h1' with ⟨p, hp, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (Finset.mem_filter.mp hp).2⟩
          · rcases Finset.mem_biUnion.mp h2 with ⟨x, -, h2'⟩
            rcases Finset.mem_image.mp h2' with ⟨p, hp, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (Finset.mem_filter.mp hp).2.symm⟩
        have hS1_card : 16 * d * #R_16 ≤ #S1 := by
          rw [Finset.card_biUnion]
          · calc 16 * d * #R_16 = ∑ _x : R_16, (16 * d) := by simp [mul_comm]
              _ ≤ ∑ x : R_16, #(Finset.univ.filter fun p : CompAll ↦
                    GB.Adj (Sum.inr x) (Sum.inl p)) := Finset.sum_le_sum fun x _ ↦ hdeg_R x
              _ = ∑ x : R_16, #((Finset.univ.filter fun p : CompAll ↦
                    GB.Adj (Sum.inr x) (Sum.inl p)).image
                    fun p ↦ ((Sum.inr x : CompAll ⊕ R_16), (Sum.inl p : CompAll ⊕ R_16))) :=
                Finset.sum_congr rfl fun x _ ↦ (Finset.card_image_of_injective _
                  (fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).2)).symm
          · intro x _ y _ hxy
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro ab h1 h2
            rcases Finset.mem_image.mp h1 with ⟨p, -, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨q, -, heq⟩
            exact hxy (Sum.inr.inj (Prod.mk.inj heq).1.symm)
        have hS2_card : 16 * d * #R_16 ≤ #S2 := by
          rw [Finset.card_biUnion]
          · calc 16 * d * #R_16 = ∑ _x : R_16, (16 * d) := by simp [mul_comm]
              _ ≤ ∑ x : R_16, #(Finset.univ.filter fun p : CompAll ↦
                    GB.Adj (Sum.inr x) (Sum.inl p)) := Finset.sum_le_sum fun x _ ↦ hdeg_R x
              _ = ∑ x : R_16, #((Finset.univ.filter fun p : CompAll ↦
                    GB.Adj (Sum.inr x) (Sum.inl p)).image
                    fun p ↦ ((Sum.inl p : CompAll ⊕ R_16), (Sum.inr x : CompAll ⊕ R_16))) :=
                Finset.sum_congr rfl fun x _ ↦ (Finset.card_image_of_injective _
                  (fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).1)).symm
          · intro x _ y _ hxy
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro ab h1 h2
            rcases Finset.mem_image.mp h1 with ⟨p, -, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨q, -, heq⟩
            exact hxy (Sum.inr.inj (Prod.mk.inj heq).2.symm)
        have hu := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj12] at hu
        have hsum32 : 32 * d * #R_16 = 16 * d * #R_16 + 16 * d * #R_16 := by ring
        omega
      have hcard_sum : Fintype.card (CompAll ⊕ R_16) = C_tot + #R_16 := by simp [C_tot]
      rw [hcard_sum] at hGB_edges
      have hgb : 32 * d * #R_16 ≤ 2 * d * (C_tot + #R_16) := hcard_ge.trans hGB_edges
      have h30 : 2 * d * (15 * #R_16) ≤ 2 * d * C_tot := by linarith
      exact Nat.le_of_mul_le_mul_left h30 (by positivity)
    have hR16_sum : 45 * ∑ x ∈ R_16, extW x ≤ 16 * cutM H S_clean := by
      have h1 : ∑ x ∈ R_16, extW x ≤ #R_16 * w := by
        calc ∑ x ∈ R_16, extW x
            ≤ ∑ _x ∈ R_16, w := Finset.sum_le_sum fun x hx ↦ by
              have hxS : x ∈ S_clean := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
              have hdw : degM H x < w := (Finset.mem_filter.mp (hS_small hxS)).2
              have hds := hdeg_split x hxS
              omega
          _ = #R_16 * w := by simp
      have h2 : 45 * (#R_16 * w) ≤ 3 * C_tot * w := by
        calc 45 * (#R_16 * w) = 3 * (15 * #R_16) * w := by ring
          _ ≤ 3 * C_tot * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 3 hR16_card)
      have h3 : 45 * ∑ x ∈ R_16, extW x ≤ 45 * (#R_16 * w) := Nat.mul_le_mul_left 45 h1
      omega
    have hSlow_sum : 2 * cutM H S_clean ≤ 5 * ∑ x ∈ S_low, extW x := by
      have hpart_S : ∑ x ∈ S_clean, extW x =
          (∑ x ∈ S_bad, extW x) + (∑ x ∈ R_16, extW x) + ∑ x ∈ S_low, extW x := by
        have h1 : S_bad ⊆ S_clean := Finset.filter_subset _ _
        have h2 : R_16 ⊆ S_clean \ S_bad := Finset.filter_subset _ _
        have heq1 := (Finset.sum_sdiff h1 (f := extW)).symm
        have heq2 := (Finset.sum_sdiff h2 (f := extW)).symm
        dsimp only [S_low]
        omega
      omega
    let extEff : Finset V → ℕ := fun x ↦ ∑ i ∈ I, wtEff H frozen D x i
    have hSlow_props : ∀ x ∈ S_low, x ∈ S_clean ∧
        7 * degM H x ≤ 8 * extEff x ∧
        (∀ i ∈ I, 4 * wtEff H frozen D x i < 3 * degM H x) ∧
        (∀ i ∈ I, wtEff H frozen D x i ≤ wtBetween H {x} (D i)) ∧
        #(I.filter fun i ↦ 0 < wtEff H frozen D x i) < 16 * d := by
      intro x hx
      have hx1 : x ∈ S_clean \ S_bad := (Finset.mem_sdiff.mp hx).1
      have hxnR : x ∉ R_16 := (Finset.mem_sdiff.mp hx).2
      have hxS : x ∈ S_clean := (Finset.mem_sdiff.mp hx1).1
      have hxnB : x ∉ S_bad := (Finset.mem_sdiff.mp hx1).2
      have hxπ : x ∈ π := hS_sub hxS
      have hxnU : x ∉ U_all := (Finset.mem_sdiff.mp hxS).2
      cases hfr : frozen x with
      | none =>
          have hnot_bad : 8 * intW x ≤ degM H x := by
            by_contra hlt; push Not at hlt
            exact hxnB (Finset.mem_filter.mpr ⟨hxS, by simp [hfr], hlt⟩)
          have hdeg_lt : #(I.filter fun i ↦ 0 < wtBetween H {x} (D i)) < 16 * d := by
            by_contra hge; push Not at hge
            exact hxnR (Finset.mem_filter.mpr ⟨hx1, by simp [hfr], hge⟩)
          have hext_eq : extEff x = extW x := by
            dsimp only [extEff, extW, wtEff, U_all]
            simp only [hfr]
            rw [wtBetween_singleton_left H hpart hxπ hU_sub hxnU, Finset.sum_biUnion hD_disj]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            exact wtBetween_singleton_left H hpart hxπ (hD_sub i hi)
              (fun h ↦ hxnU (Finset.mem_biUnion.mpr ⟨i, hi, h⟩))
          have hds := hdeg_split x hxS
          refine ⟨hxS, by omega, fun i hi ↦ by simpa [wtEff, hfr] using h34 i hi x hxS,
            fun i _ ↦ by simp [wtEff, hfr], by simpa [wtEff, hfr] using hdeg_lt⟩
      | some A₀ =>
          obtain ⟨hA₀U, hA₀wt, hA₀deg⟩ := hfrozen x hxS A₀ hfr
          have hext_eq : extEff x = wtBetween H {x} A₀ := by
            dsimp only [extEff, wtEff]
            simp only [hfr]
            have hbi : A₀ = I.biUnion fun i ↦ D i ∩ A₀ := by
              ext C
              simp only [Finset.mem_biUnion, Finset.mem_inter]
              constructor
              · intro hC
                rcases Finset.mem_biUnion.mp (hA₀U hC) with ⟨i, hi, hCDi⟩
                exact ⟨i, hi, hCDi, hC⟩
              · rintro ⟨_, _, _, hC⟩; exact hC
            have hdisjA : (I : Set ι).PairwiseDisjoint fun i ↦ D i ∩ A₀ :=
              fun i hi j hj hne ↦
                (hD_disj hi hj hne).mono Finset.inter_subset_left Finset.inter_subset_left
            have hsum_bi := Finset.sum_biUnion (s := I) (t := fun i ↦ D i ∩ A₀) hdisjA
              (f := fun C ↦ #(edgeBetween H x C))
            rw [← hbi] at hsum_bi
            rw [wtBetween_singleton_left H hpart hxπ (hA₀U.trans hU_sub)
              (fun h ↦ hxnU (hA₀U h)), hsum_bi]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hsub' : D i ∩ A₀ ⊆ π := Finset.inter_subset_left.trans (hD_sub i hi)
            exact wtBetween_singleton_left H hpart hxπ hsub'
              (fun h ↦ hxnU (Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_inter.mp h).1⟩))
          have hle_wt : ∀ i ∈ I, wtEff H frozen D x i ≤ wtBetween H {x} (D i) := by
            intro i hi
            simp only [wtEff, hfr]
            have hxnDi : x ∉ D i := fun h ↦ hxnU (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)
            rw [wtBetween_singleton_left H hpart hxπ
              (Finset.inter_subset_left.trans (hD_sub i hi))
              (fun h ↦ hxnDi (Finset.mem_inter.mp h).1),
              wtBetween_singleton_left H hpart hxπ (hD_sub i hi) hxnDi]
            exact Finset.sum_le_sum_of_subset Finset.inter_subset_left
          have hsub_f : (I.filter fun i ↦ 0 < wtEff H frozen D x i) ⊆
              (I.filter fun i ↦ (D i ∩ A₀).Nonempty) := by
            intro i hi_f
            rcases Finset.mem_filter.mp hi_f with ⟨hiI, hpos⟩
            refine Finset.mem_filter.mpr ⟨hiI, ?_⟩
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [wtEff, hfr, hemp] at hpos
          refine ⟨hxS, hext_eq ▸ hA₀wt, fun i hi ↦ ?_, hle_wt,
            (Finset.card_le_card hsub_f).trans_lt hA₀deg⟩
          have h1 := hle_wt i hi
          have h2 := h34 i hi x hxS
          omega
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega : 0 < #I)
    let sStar : Finset V → ι := fun x ↦
      (Finset.exists_max_image I (fun i ↦ wtEff H frozen D x i) hI_ne).choose
    have hsStar_mem (x : Finset V) : sStar x ∈ I :=
      (Finset.exists_max_image I (fun i ↦ wtEff H frozen D x i) hI_ne).choose_spec.1
    have hsStar_max (x : Finset V) :
        ∀ i ∈ I, wtEff H frozen D x i ≤ wtEff H frozen D x (sStar x) :=
      (Finset.exists_max_image I (fun i ↦ wtEff H frozen D x i) hI_ne).choose_spec.2
    let S_act := S_low.filter fun x ↦ 0 < extEff x
    have hSact_pos (x : Finset V) (hx : x ∈ S_act) :
        0 < wtEff H frozen D x (sStar x) := by
      have hpos : 0 < extEff x := (Finset.mem_filter.mp hx).2
      by_contra h0; push Not at h0
      have hz : extEff x = 0 := Finset.sum_eq_zero fun i hi ↦
        Nat.eq_zero_of_le_zero ((hsStar_max x i hi).trans h0)
      omega
    have hex_comp (x : Finset V) (hx : x ∈ S_act) :
        ∃ p : CompAll, p.1.1 = sStar x ∧ (edgeBetween H (compVerts p.1) x).Nonempty := by
      have hxL := (Finset.mem_filter.mp hx).1
      have hpr := hSlow_props x hxL
      have hpos : 0 < wtBetween H {x} (D (sStar x)) :=
        (hSact_pos x hx).trans_le (hpr.2.2.2.1 (sStar x) (hsStar_mem x))
      have hi := hsStar_mem x
      have hc := clusterComps_props hpart (hD_sub (sStar x) hi) hC_conn
      have hxnD : x ∉ D (sStar x) := fun h ↦
        (Finset.mem_sdiff.mp hpr.1).2 (Finset.mem_biUnion.mpr ⟨sStar x, hi, h⟩)
      rw [wtBetween_singleton_left H hpart (hS_sub hpr.1) (hD_sub (sStar x) hi) hxnD,
        ← hc.2.2.1, Finset.sum_biUnion hc.2.1] at hpos
      simp only [id_eq] at hpos
      have hex : ∃ K ∈ clusterComps H (D (sStar x)), 0 < ∑ C ∈ K, #(edgeBetween H x C) := by
        by_contra hall; push Not at hall
        have hz : ∑ K ∈ clusterComps H (D (sStar x)), ∑ C ∈ K, #(edgeBetween H x C) = 0 :=
          Finset.sum_eq_zero fun K hK ↦ Nat.eq_zero_of_le_zero (hall K hK)
        omega
      obtain ⟨K, hK, hKpos⟩ := hex
      have hKsub : K ⊆ D (sStar x) := (hc.1 K hK).2
      rw [← wtBetween_singleton_left H hpart (hS_sub hpr.1) (hKsub.trans (hD_sub (sStar x) hi))
        (fun h ↦ hxnD (hKsub h)), wtBetween_symm] at hKpos
      exact ⟨⟨⟨sStar x, K⟩, Finset.mem_sigma.mpr ⟨hi, hK⟩⟩, rfl,
        Finset.card_pos.mp (by
          rw [wtBetween_def] at hKpos
          simpa [compVerts, Finset.biUnion_singleton] using hKpos)⟩
    let compOfX (x : Finset V) (hx : x ∈ S_act) : CompAll := (hex_comp x hx).choose
    let expCluster (p : CompAll) : Finset V :=
      compVerts p.1 ∪ (S_act.attach.filter fun x ↦ compOfX x.1 x.2 = p).biUnion fun x ↦ x.1
    have hexp_ne (p : CompAll) : (expCluster p).Nonempty :=
      (hCV_ne p.1 p.2).mono Finset.subset_union_left
    have hexp_conn (p : CompAll) : (H.induce (expCluster p : Set V)).Connected := by
      let S_star : Finset (Finset V) :=
        insert (compVerts p.1)
          ((S_act.attach.filter fun x ↦ compOfX x.1 x.2 = p).image fun x ↦ x.1)
      have heq_bi : S_star.biUnion id = expCluster p := by
        ext v
        simp only [S_star, expCluster, Finset.biUnion_insert, Finset.mem_union, id_eq,
          Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro (h | ⟨C, ⟨x, hx, rfl⟩, hv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, hx, hv⟩
        · rintro (h | ⟨x, hx, hv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x.1, ⟨x, hx, rfl⟩, hv⟩
      rw [← heq_bi]
      refine connected_induce_biUnion_of_star_pub (Finset.mem_insert_self _ _) ?_ ?_ ?_
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact hCV_ne p.1 p.2
        · rcases Finset.mem_image.mp hC' with ⟨x, _, rfl⟩
          exact hpart.1 x.1 (hS_sub (hSlow_props x.1 (Finset.mem_filter.mp x.2).1).1)
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact hCV_conn p.1 p.2
        · rcases Finset.mem_image.mp hC' with ⟨x, _, rfl⟩
          exact hC_conn x.1 (hS_sub (hSlow_props x.1 (Finset.mem_filter.mp x.2).1).1)
      · intro C hC hne
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact (hne rfl).elim
        · rcases Finset.mem_image.mp hC' with ⟨x, hx, rfl⟩
          have hp_eq : compOfX x.1 x.2 = p := (Finset.mem_filter.mp hx).2
          have hspec := (hex_comp x.1 x.2).choose_spec.2
          rw [← hp_eq, edgeBetween_comm]
          exact hspec
    have hexp_disj (p₁ p₂ : CompAll) (hne : p₁ ≠ p₂) :
        Disjoint (expCluster p₁) (expCluster p₂) := by
      have hCV_x (p : CompAll) (x : {z // z ∈ S_act}) : Disjoint (compVerts p.1) x.1 := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_biUnion.mp hv1 with ⟨C, hC, hvC⟩
        rcases Finset.mem_sigma.mp p.2 with ⟨hi, hK⟩
        have hc := clusterComps_props hpart (hD_sub p.1.1 hi) hC_conn
        have hCU : C ∈ U_all := Finset.mem_biUnion.mpr ⟨p.1.1, hi, (hc.1 p.1.2 hK).2 hC⟩
        have hxS := (hSlow_props x.1 (Finset.mem_filter.mp x.2).1).1
        have hCne : C ≠ x.1 := fun h ↦ (Finset.mem_sdiff.mp hxS).2 (h ▸ hCU)
        exact Finset.disjoint_left.mp (hpart.2.1 (hU_sub hCU) (hS_sub hxS) hCne) hvC hv2
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_union.mp hv1 with hv1c | hv1b <;>
      rcases Finset.mem_union.mp hv2 with hv2c | hv2b
      · exact Finset.disjoint_left.mp
          (hCV_disj p₁.2 p₂.2 (fun h ↦ hne (Subtype.ext h))) hv1c hv2c
      · rcases Finset.mem_biUnion.mp hv2b with ⟨x, -, hvx⟩
        exact Finset.disjoint_left.mp (hCV_x p₁ x) hv1c hvx
      · rcases Finset.mem_biUnion.mp hv1b with ⟨x, -, hvx⟩
        exact Finset.disjoint_left.mp (hCV_x p₂ x) hv2c hvx
      · rcases Finset.mem_biUnion.mp hv1b with ⟨x, hx, hvx⟩
        rcases Finset.mem_biUnion.mp hv2b with ⟨y, hy, hvy⟩
        have hxy : x.1 ≠ y.1 := fun heq ↦ by
          have hx' : x = y := Subtype.ext heq
          subst hx'
          exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
        exact Finset.disjoint_left.mp
          (hpart.2.1 (hS_sub (hSlow_props x.1 (Finset.mem_filter.mp x.2).1).1)
            (hS_sub (hSlow_props y.1 (Finset.mem_filter.mp y.2).1).1) hxy) hvx hvy
    let Gexp : SimpleGraph CompAll :=
      { Adj := fun p q ↦ p ≠ q ∧ (edgeBetween H (expCluster p) (expCluster q)).Nonempty
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeBetween_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hGexp_minor : IsMinor Gexp H := by
      refine ⟨fun p ↦ (expCluster p : Set V), fun p ↦ Finset.coe_nonempty.mpr (hexp_ne p),
        fun p ↦ hexp_conn p, fun p q hne ↦ Finset.disjoint_coe.mpr (hexp_disj p q hne), ?_⟩
      intro p q hadj
      obtain ⟨e, he⟩ := hadj.2
      rcases e with ⟨u, v⟩
      rw [mem_edgeBetween] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, hu, v, hv, he.1⟩
      · exact ⟨v, hv, u, hu, he.1.symm⟩
    have hGexp_free : ¬ IsMinor (completeGraph (Fin t)) Gexp :=
      fun hm ↦ hfree (hm.trans hGexp_minor)
    have hGexp_edges := card_ordered_adj_le_of_not_isMinor_completeGraph ht hGexp_free
    let Xpair : ι → ι → Finset (Finset V) := fun i₁ i₂ ↦
      S_act.filter fun x ↦ sStar x = i₁ ∧ 0 < wtEff H frozen D x i₂
    let Fpair : ι → ι → ℕ := fun i₁ i₂ ↦
      ∑ x ∈ Xpair i₁ i₂, min (wtEff H frozen D x i₁) (wtEff H frozen D x i₂)
    let P_act := (I ×ˢ I).filter fun p : ι × ι ↦ p.1 ≠ p.2 ∧ (Xpair p.1 p.2).Nonempty
    have hP_card : #P_act ≤ 2 * d * C_tot := by
      let adjPairs := (Finset.univ ×ˢ Finset.univ).filter fun pq : CompAll × CompAll ↦
        Gexp.Adj pq.1 pq.2
      have hsurj : P_act ⊆ adjPairs.image fun pq ↦ (pq.1.1.1, pq.2.1.1) := by
        intro ⟨i₁, i₂⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hIJ, hne, ⟨x, hxX⟩⟩
        rcases Finset.mem_product.mp hIJ with ⟨hi₁, hi₂⟩
        rcases Finset.mem_filter.mp hxX with ⟨hxA, hsx, hwt2⟩
        have hpr := hSlow_props x (Finset.mem_filter.mp hxA).1
        have hpos2 : 0 < wtBetween H {x} (D i₂) := hwt2.trans_le (hpr.2.2.2.1 i₂ hi₂)
        have hc₂ := clusterComps_props hpart (hD_sub i₂ hi₂) hC_conn
        have hxnD2 : x ∉ D i₂ := fun h ↦
          (Finset.mem_sdiff.mp hpr.1).2 (Finset.mem_biUnion.mpr ⟨i₂, hi₂, h⟩)
        rw [wtBetween_singleton_left H hpart (hS_sub hpr.1) (hD_sub i₂ hi₂) hxnD2,
          ← hc₂.2.2.1, Finset.sum_biUnion hc₂.2.1] at hpos2
        simp only [id_eq] at hpos2
        have hex2 : ∃ K₂ ∈ clusterComps H (D i₂),
            0 < ∑ C ∈ K₂, #(edgeBetween H x C) := by
          by_contra hall; push Not at hall
          have hz : ∑ K₂ ∈ clusterComps H (D i₂),
              ∑ C ∈ K₂, #(edgeBetween H x C) = 0 :=
            Finset.sum_eq_zero fun K₂ hK₂ ↦ Nat.eq_zero_of_le_zero (hall K₂ hK₂)
          omega
        obtain ⟨K₂, hK₂, hK₂pos⟩ := hex2
        have hK₂sub : K₂ ⊆ D i₂ := (hc₂.1 K₂ hK₂).2
        rw [← wtBetween_singleton_left H hpart (hS_sub hpr.1) (hK₂sub.trans (hD_sub i₂ hi₂))
          (fun h ↦ hxnD2 (hK₂sub h))] at hK₂pos
        obtain ⟨e, he⟩ := Finset.card_pos.mp hK₂pos
        let p₁ : CompAll := compOfX x hxA
        let p₂ : CompAll := ⟨⟨i₂, K₂⟩, Finset.mem_sigma.mpr ⟨hi₂, hK₂⟩⟩
        have hp₁_id : p₁.1.1 = i₁ := ((hex_comp x hxA).choose_spec.1).trans hsx
        have hpne : p₁ ≠ p₂ := fun h ↦
          hne (hp₁_id.symm.trans (congrArg (fun z : CompAll ↦ z.1.1) h))
        have hx_sub : x ⊆ expCluster p₁ := fun v hv ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr
            ⟨⟨x, hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hv⟩)
        have hK₂_sub : K₂.biUnion id ⊆ expCluster p₂ := Finset.subset_union_left
        have he_exp : e ∈ edgeBetween H (expCluster p₁) (expCluster p₂) := by
          rcases e with ⟨u, v⟩
          simp only [Finset.singleton_biUnion, id_eq] at he
          rw [mem_edgeBetween] at he ⊢
          exact ⟨he.1, he.2.imp (fun h ↦ ⟨hx_sub h.1, hK₂_sub h.2⟩)
            (fun h ↦ ⟨hK₂_sub h.1, hx_sub h.2⟩)⟩
        refine Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hpne, ⟨e, he_exp⟩⟩, ?_⟩
        exact Prod.ext hp₁_id rfl
      calc #P_act ≤ #(adjPairs.image fun pq ↦ (pq.1.1.1, pq.2.1.1)) := Finset.card_le_card hsurj
        _ ≤ #adjPairs := Finset.card_image_le
        _ ≤ 2 * d * Fintype.card CompAll := hGexp_edges
        _ = 2 * d * C_tot := by rw [Fintype.card_coe]
    have hsum_F_eq : ∑ p ∈ P_act, Fpair p.1 p.2 =
        ∑ x ∈ S_act, (extEff x - wtEff H frozen D x (sStar x)) := by
      have h1 : ∑ p ∈ P_act, Fpair p.1 p.2 =
          ∑ i₁ ∈ I, ∑ i₂ ∈ I.erase i₁, Fpair i₁ i₂ := by
        have hP_sub : P_act ⊆ (I ×ˢ I).filter fun p : ι × ι ↦ p.1 ≠ p.2 := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hIJ, hne, _⟩
          exact Finset.mem_filter.mpr ⟨hIJ, hne⟩
        have hzero : ∀ p ∈ (I ×ˢ I).filter (fun p : ι × ι ↦ p.1 ≠ p.2), p ∉ P_act →
            Fpair p.1 p.2 = 0 := by
          intro p hp hnot
          rcases Finset.mem_filter.mp hp with ⟨hIJ, hne⟩
          have hemp : Xpair p.1 p.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hneX ↦
            hnot (Finset.mem_filter.mpr ⟨hIJ, hne, hneX⟩)
          simp [Fpair, hemp]
        rw [Finset.sum_subset hP_sub hzero, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i₂
        simp only [Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun ⟨hi₂, hne⟩ ↦ ⟨hne.symm, hi₂⟩,
          fun ⟨hne, hi₂⟩ ↦ ⟨hi₂, hne.symm⟩⟩
      rw [h1]
      have hmin_eq (i₁ i₂ : ι) (hi₂ : i₂ ∈ I) :
          Fpair i₁ i₂ =
            ∑ x ∈ S_act, if sStar x = i₁ then wtEff H frozen D x i₂ else 0 := by
        dsimp only [Fpair, Xpair]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hs : sStar x = i₁
        · subst hs
          have hle : wtEff H frozen D x i₂ ≤ wtEff H frozen D x (sStar x) :=
            hsStar_max x i₂ hi₂
          rw [min_eq_right hle]
          by_cases hpos : 0 < wtEff H frozen D x i₂
          · simp [hpos]
          · have h0 : wtEff H frozen D x i₂ = 0 := by omega
            simp [h0]
        · simp [hs]
      have hswap : ∑ i₁ ∈ I, ∑ i₂ ∈ I.erase i₁, Fpair i₁ i₂ =
          ∑ x ∈ S_act, ∑ i₂ ∈ I.erase (sStar x), wtEff H frozen D x i₂ := by
        calc ∑ i₁ ∈ I, ∑ i₂ ∈ I.erase i₁, Fpair i₁ i₂
            = ∑ i₁ ∈ I, ∑ i₂ ∈ I.erase i₁,
                ∑ x ∈ S_act, if sStar x = i₁ then wtEff H frozen D x i₂ else 0 :=
              Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ hi₂ ↦
                hmin_eq i₁ i₂ (Finset.mem_erase.mp hi₂).2
          _ = ∑ i₁ ∈ I, ∑ x ∈ S_act,
                if sStar x = i₁ then ∑ i₂ ∈ I.erase i₁, wtEff H frozen D x i₂
                else 0 := by
              refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              split_ifs <;> simp
          _ = ∑ x ∈ S_act, ∑ i₁ ∈ I,
                if sStar x = i₁ then ∑ i₂ ∈ I.erase i₁, wtEff H frozen D x i₂
                else 0 := Finset.sum_comm
          _ = ∑ x ∈ S_act, ∑ i₂ ∈ I.erase (sStar x), wtEff H frozen D x i₂ := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_eq_single (sStar x)]
              · simp
              · intro i₁ _ hne; simp [Ne.symm hne]
              · intro hnot; exact (hnot (hsStar_mem x)).elim
      rw [hswap]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hadd := Finset.add_sum_erase I (fun i ↦ wtEff H frozen D x i) (hsStar_mem x)
      dsimp only [extEff]
      omega
    have hsum_F_ge : 3 * C_tot * w ≤ 320 * ∑ p ∈ P_act, Fpair p.1 p.2 := by
      rw [hsum_F_eq]
      have hper (x : Finset V) (hx : x ∈ S_low) :
          extW x ≤ 8 * (extEff x - wtEff H frozen D x (sStar x)) := by
        have hpr := hSlow_props x hx
        have hds := hdeg_split x hpr.1
        have h1 : extW x ≤ degM H x := by omega
        have h2 : 7 * degM H x ≤ 8 * extEff x := hpr.2.1
        have h3 : 4 * wtEff H frozen D x (sStar x) ≤ 3 * degM H x :=
          (hpr.2.2.1 (sStar x) (hsStar_mem x)).le
        have h4 : wtEff H frozen D x (sStar x) ≤ extEff x :=
          Finset.single_le_sum (f := fun i ↦ wtEff H frozen D x i) (fun _ _ ↦ Nat.zero_le _)
            (hsStar_mem x)
        omega
      have hlow_eq : ∑ x ∈ S_low, (extEff x - wtEff H frozen D x (sStar x)) =
          ∑ x ∈ S_act, (extEff x - wtEff H frozen D x (sStar x)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
        have h0 : extEff x = 0 := by
          by_contra hnz
          exact hnot (Finset.mem_filter.mpr ⟨hx, Nat.pos_of_ne_zero hnz⟩)
        omega
      have hsum_low_le : ∑ x ∈ S_low, extW x ≤
          8 * ∑ x ∈ S_act, (extEff x - wtEff H frozen D x (sStar x)) := by
        rw [← hlow_eq, Finset.mul_sum]
        exact Finset.sum_le_sum hper
      omega
    have hP_ne : P_act.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum_F_ge
      have : 0 < 3 * C_tot * w := by positivity
      omega
    obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image P_act (fun p ↦ Fpair p.1 p.2) hP_ne
    have hsum_le : ∑ p ∈ P_act, Fpair p.1 p.2 ≤ 2 * d * C_tot * Fpair p₀.1 p₀.2 := by
      calc ∑ p ∈ P_act, Fpair p.1 p.2
          ≤ ∑ _p ∈ P_act, Fpair p₀.1 p₀.2 := Finset.sum_le_sum hmax
        _ = #P_act * Fpair p₀.1 p₀.2 := by simp
        _ ≤ 2 * d * C_tot * Fpair p₀.1 p₀.2 := Nat.mul_le_mul_right _ hP_card
    have hmul : C_tot * (3 * w) ≤ C_tot * (640 * d * Fpair p₀.1 p₀.2) := by
      have h1 : 3 * C_tot * w ≤ 320 * (2 * d * C_tot * Fpair p₀.1 p₀.2) :=
        hsum_F_ge.trans (Nat.mul_le_mul_left 320 hsum_le)
      linarith
    have hfinal : 3 * w ≤ 640 * d * Fpair p₀.1 p₀.2 :=
      Nat.le_of_mul_le_mul_left hmul hComp_pos
    have hfinal' : 3 * w ≤ 3 * (220 * d * Fpair p₀.1 p₀.2) := by linarith
    rcases Finset.mem_filter.mp hp₀ with ⟨hIJ, hne, _⟩
    rcases Finset.mem_product.mp hIJ with ⟨hi₁, hi₂⟩
    refine ⟨p₀.1, hi₁, p₀.2, hi₂, Xpair p₀.1 p₀.2, ?_, hne, ?_,
      by dsimp only [Fpair] at hfinal'; omega⟩
    · intro x hx
      exact (hSlow_props x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hsx, hwt2⟩
      have hxL := (Finset.mem_filter.mp hxA).1
      have hpr := hSlow_props x hxL
      have hwt1 : 0 < wtEff H frozen D x p₀.1 := hsx ▸ hSact_pos x hxA
      cases hfr : frozen x with
      | some A₀ =>
          refine ⟨?_, ?_⟩
          · by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [wtEff, hfr, hemp] at hwt1
          · by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [wtEff, hfr, hemp] at hwt2
      | none =>
          have h1 : 7 * degM H x ≤ 8 * wtBetween H {x} (I.biUnion D) := by
            have hxnU : x ∉ U_all := (Finset.mem_sdiff.mp hpr.1).2
            have heq : extEff x = wtBetween H {x} (I.biUnion D) := by
              dsimp only [extEff, wtEff]
              simp only [hfr]
              rw [wtBetween_singleton_left H hpart (hS_sub hpr.1) hU_sub hxnU,
                Finset.sum_biUnion hD_disj]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              exact wtBetween_singleton_left H hpart (hS_sub hpr.1) (hD_sub i hi)
                (fun h ↦ hxnU (Finset.mem_biUnion.mpr ⟨i, hi, h⟩))
            exact heq ▸ hpr.2.1
          have h2 : #(I.filter fun i ↦ 0 < wtBetween H {x} (D i)) < 16 * d := by
            simpa [wtEff, hfr] using hpr.2.2.2.2
          exact ⟨h1, h2, hwt1.trans_le (hpr.2.2.2.1 p₀.1 hi₁),
            hwt2.trans_le (hpr.2.2.2.1 p₀.2 hi₂)⟩

end GridBridge

end Papers.arxiv_2407_07051.ExcludedGrid
