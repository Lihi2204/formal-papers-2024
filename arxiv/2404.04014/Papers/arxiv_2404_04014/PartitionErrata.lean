module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.AsymOnePartitions
public import Papers.arxiv_2404_04014.AsymNegOneDown

/-!
# Counterexamples to Unstarred Dual-Strip Claims on Asymmetric Partitions

Formalized counterexamples demonstrating that the projection identities for `ℙ_asym^1` and
`ℙ_asym^{-1}` require the dual vertical-strip finsets `projDualDownSet` rather than unstarred
`projDownSet`, and that strip sizes in `𝒰_{ℙ_asym^{-1}}(lam, k)` need not be even, in
`arXiv:2404.04014v1` (`Littlewood_revisited.tex`). All
declarations in this module rely only on standard Lean axioms.
-/

public section
namespace Papers.arxiv_2404_04014
/-! ### Erratum 2 Counterexamples (`L1399–1400`, `L1624–1625`, `L1720`) -/

/-- Counterexample refuting unstarred `𝒟_{ℙ_asym^1}` in `L1399` and `L1624` (`lam = (3,2,2,1)`). -/
theorem erratum2_oneAsym_counterexample :
    let lam := YoungDiagram.ofRowLensFin ![3, 2, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    (projUpSet (kAsymPartitions 1) lam 2).card = 2 ∧
      (projDualDownSet (kAsymPartitions 1) lam 2).card = 2 ∧
      (projDownSet (kAsymPartitions 1) lam 2).card ≠ 2 := by
  classical
  intro lam
  have hc : lam.card = 8 := by rw [YoungDiagram.card_ofRowLensFin]; decide
  have hd : lam.durfee = 2 := durfee_ofRowLensFin ![3, 2, 2, 1] _ (by omega)
    (fun _ ↦ by decide +revert) (fun _ ↦ by decide +revert)
  obtain ⟨ha0, hb0⟩ := frob_rowLensFin (f := ![3, 2, 2, 1])
    (hf := Fin.antitone_iff_succ_le.mpr (by decide))
    (by decide : 0 < 4) 2 3 rfl (by rw [YoungDiagram.colLen_ofRowLensFin]; decide)
  obtain ⟨ha1, hb1⟩ := frob_rowLensFin (f := ![3, 2, 2, 1])
    (hf := Fin.antitone_iff_succ_le.mpr (by decide))
    (by decide : 1 < 4) 0 1 rfl (by rw [YoungDiagram.colLen_ofRowLensFin]; decide)
  change lam.frobeniusArm 0 = 2 at ha0; change lam.frobeniusLeg 0 = 3 at hb0
  change lam.frobeniusArm 1 = 0 at ha1; change lam.frobeniusLeg 1 = 1 at hb1
  have h1 : OneAsymInterlacing lam := oneAsymInterlacing_iff.mpr
    ⟨fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega,
      fun i hi ↦ by
        have : i = 0 := (by omega); subst this
        change lam.frobeniusLeg 1 ≤ lam.frobeniusArm 0; omega⟩
  have hbase : asymOneBaseOffset lam = 0 := by
    rw [asymOneBaseOffset_def, hd, Finset.sum_range_succ, Finset.sum_range_one,
      ha0, ha1, hb0, hb1]
    decide
  have hS : asymOneSetS lam = Finset.univ := by
    ext ⟨i, hi⟩; rw [mem_asymOneSetS]; dsimp; rw [hd] at hi
    simp only [Finset.mem_univ, iff_true]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨by omega, fun h ↦ absurd h (by omega)⟩
    · exact ⟨by omega, fun _ ↦ by change lam.frobeniusLeg 1 < lam.frobeniusArm 0; omega⟩
  have hup : (projUpSet (kAsymPartitions 1) lam 2).card = 2 := by
    let e := asymOneUpEquivPowerset h1
    let p : {ν // ν ∈ projUpSet (kAsymPartitions 1) lam 2} ≃
        {T : Finset (Fin 2) // T.card = 1} :=
      { toFun := fun ⟨ν, hν⟩ ↦
          let T := e ⟨ν, (mem_projUpSet.mp hν).1, (mem_projUpSet.mp hν).2.1⟩
          ⟨T.1.map (finCongr hd).toEmbedding, by
            have hc1 := card_asymOneUp_eq h1 ⟨ν, (mem_projUpSet.mp hν).1, (mem_projUpSet.mp hν).2.1⟩
            have hmem := (mem_projUpSet.mp hν).2.2
            change ν.card = lam.card + asymOneBaseOffset lam + 2 * T.1.card at hc1
            simp only [Finset.card_map]; omega⟩
        invFun := fun T ↦
          let T' : ↥(asymOneSetS lam).powerset := ⟨T.1.map (finCongr hd.symm).toEmbedding,
            by rw [hS]; exact Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
          ⟨(e.symm T').1, mem_projUpSet.mpr ⟨(e.symm T').2.1, (e.symm T').2.2, by
            have hc1 := card_asymOneUp_eq h1 (e.symm T'); rw [e.apply_symm_apply] at hc1
            change (e.symm T').1.card = lam.card + asymOneBaseOffset lam + 2 * T'.1.card at hc1
            simpa [T', hc, hbase, T.2] using hc1⟩⟩
        left_inv := fun ⟨ν, hν⟩ ↦ Subtype.ext (by
          dsimp
          have hmap : (e ⟨ν, (mem_projUpSet.mp hν).1, (mem_projUpSet.mp hν).2.1⟩).1 =
              ((e ⟨ν, (mem_projUpSet.mp hν).1, (mem_projUpSet.mp hν).2.1⟩).1.map
                (finCongr hd).toEmbedding).map (finCongr hd.symm).toEmbedding := by
            ext ⟨x, hx⟩; simp [finCongr]
          refine (congrArg (fun T ↦ (e.symm T).1) (Subtype.ext hmap.symm)).trans ?_
          exact congrArg Subtype.val (e.symm_apply_apply _))
        right_inv := fun ⟨T, hT⟩ ↦ Subtype.ext (by
          dsimp; rw [Subtype.eta, e.apply_symm_apply]; ext ⟨x, hx⟩; simp [finCongr]) }
    have hfc := Fintype.card_congr p; simp only [Fintype.card_coe] at hfc; rw [hfc]; decide
  have hdual : (projDualDownSet (kAsymPartitions 1) lam 2).card = 2 := by
    rw [← card_projUpSet_oneAsym_eq, hup]
  have hdown : (projDownSet (kAsymPartitions 1) lam 2).card ≤ 1 := by
    let μ₀ := YoungDiagram.ofRowLensFin ![2, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    refine (Finset.card_le_card (fun μ hμ ↦ Finset.mem_singleton.mpr ?_)).trans
      (Finset.card_singleton μ₀).le
    obtain ⟨hk1, hinter, hcard⟩ := mem_projDownSet.mp hμ
    have hr := YoungDiagram.interlacedBy_iff.mp hinter
    have hl0 : lam.rowLen 0 = 3 := by
      rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
    have hl1 : lam.rowLen 1 = 2 := by
      rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide
    have hl2 : lam.rowLen 2 = 2 := by
      rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨2, by decide⟩]; decide
    have hl3 : lam.rowLen 3 = 1 := by
      rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨3, by decide⟩]; decide
    have hl4 : lam.rowLen 4 = 0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
    have hl5 : lam.rowLen 5 = 0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
    have h0 := hr 0; have h1' := hr 1; have h2' := hr 2; have h3' := hr 3; have h4' := hr 4
    change lam.rowLen 1 ≤ μ.rowLen 0 ∧ μ.rowLen 0 ≤ lam.rowLen 0 at h0
    change lam.rowLen 2 ≤ μ.rowLen 1 ∧ μ.rowLen 1 ≤ lam.rowLen 1 at h1'
    change lam.rowLen 3 ≤ μ.rowLen 2 ∧ μ.rowLen 2 ≤ lam.rowLen 2 at h2'
    change lam.rowLen 4 ≤ μ.rowLen 3 ∧ μ.rowLen 3 ≤ lam.rowLen 3 at h3'
    change lam.rowLen 5 ≤ μ.rowLen 4 ∧ μ.rowLen 4 ≤ lam.rowLen 4 at h4'
    have hcol : μ.colLen 0 ≤ 4 := by
      by_contra! hlt
      have : 0 < μ.rowLen 4 :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      omega
    have hsum : μ.card = μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 + μ.rowLen 3 := by
      rw [YoungDiagram.card_eq_sum_range_rowLen μ hcol, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]; ring
    have ha1' := μ.rowLen_anti 1 2 (by omega); have ha2' := μ.rowLen_anti 2 3 (by omega)
    have hdur : μ.durfee = 2 := by
      have := YoungDiagram.lt_durfee_iff.mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 1 < μ.rowLen 1))
      have hn : ¬ 2 < μ.durfee := fun h ↦ by
        have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp h); omega
      omega
    have hk0 := mem_kAsymPartitions_one_iff.mp hk1 0 (by omega)
    rw [YoungDiagram.frobeniusArm_eq_rowLen_sub, YoungDiagram.frobeniusLeg_eq_colLen_sub] at hk0
    have h3 : μ.colLen 0 ≤ 3 → μ.rowLen 3 = 0 := fun h ↦
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    have hlt3 : 3 < μ.colLen 0 → 0 < μ.rowLen 3 := fun h ↦
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
    have hlt2 : 2 < μ.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < μ.rowLen 2))
    have : μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 2 ∧ μ.rowLen 2 = 2 ∧ μ.rowLen 3 = 0 := by omega
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
    · rw [this.1]; exact (YoungDiagram.rowLen_ofRowLensFin ![2, 2, 2] _ ⟨0, by decide⟩).symm
    · rw [this.2.1]; exact (YoungDiagram.rowLen_ofRowLensFin ![2, 2, 2] _ ⟨1, by decide⟩).symm
    · rw [this.2.2.1]; exact (YoungDiagram.rowLen_ofRowLensFin ![2, 2, 2] _ ⟨2, by decide⟩).symm
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi]
      have := μ.rowLen_anti 3 i hi; omega
  exact ⟨hup, hdual, fun heq ↦ by omega⟩

/-- Counterexample refuting unstarred `𝒟_{ℙ_asym^{-1}}` in `L1400` and `L1720` (`lam = (3,1,1)`). -/
theorem erratum2_negOneAsym_counterexample :
    let lam := YoungDiagram.ofRowLensFin ![3, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    (projUpSet (kAsymPartitions (-1)) lam 5).card = 1 ∧
      (projDownSet (kAsymPartitions (-1)) lam 5).card +
        (projDownSet (kAsymPartitions (-1)) lam 3).card ≠ 1 := by
  classical
  intro lam
  have hc : lam.card = 5 := by rw [YoungDiagram.card_ofRowLensFin]; decide
  have hd : lam.durfee = 1 := durfee_ofRowLensFin ![3, 1, 1] _ (by omega)
    (fun _ ↦ by decide +revert) (fun _ ↦ by decide +revert)
  obtain ⟨ha0, hb0⟩ := frob_rowLensFin (f := ![3, 1, 1])
    (hf := Fin.antitone_iff_succ_le.mpr (by decide))
    (by decide : 0 < 3) 2 2 rfl (by rw [YoungDiagram.colLen_ofRowLensFin]; decide)
  change lam.frobeniusArm 0 = 2 at ha0; change lam.frobeniusLeg 0 = 2 at hb0
  have h1 : NegOneAsymInterlacing lam := negOneAsymInterlacing_iff.mpr
    ⟨fun i hi ↦ by have : i = 0 := (by omega); subst this; omega, fun _ hi ↦ by omega⟩
  have hbase : asymNegOneBaseOffset lam = 1 := by
    rw [asymNegOneBaseOffset_def, hd, Finset.sum_range_one, ha0, hb0]; decide
  have hS : asymNegOneSetS lam = Finset.univ := by
    ext ⟨i, hi⟩; rw [mem_asymNegOneSetS]; dsimp; rw [hd] at hi
    simp only [Finset.mem_univ, iff_true]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [hd, zero_lt_one, ↓reduceIte]
      exact ⟨by omega, fun h ↦ absurd h (by omega)⟩
    · simp only [hd, lt_irrefl, ↓reduceIte]
      exact Or.inr (by change 2 ≤ lam.frobeniusArm 0; omega)
  let e := asymNegOneUpEquivPowerset h1
  let univS : ↥(asymNegOneSetS lam).powerset :=
    ⟨Finset.univ, by rw [hS]; exact Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  have hup : (projUpSet (kAsymPartitions (-1)) lam 5).card = 1 := by
    have hsub : projUpSet (kAsymPartitions (-1)) lam 5 = {(e.symm univS).1} := by
      ext ν; rw [mem_projUpSet, Finset.mem_singleton]; refine ⟨fun ⟨hk1, hi, hcard⟩ ↦ ?_, ?_⟩
      · have h2 := card_asymNegOneUp_eq h1 ⟨ν, hk1, hi⟩
        change ν.card = lam.card + asymNegOneBaseOffset lam + 2 * (e ⟨ν, hk1, hi⟩).1.card at h2
        have heq : e ⟨ν, hk1, hi⟩ = univS := Subtype.ext (Finset.eq_univ_of_card _ (by
          simpa [hd] using (by omega : (e ⟨ν, hk1, hi⟩).1.card = 2)))
        have := congrArg (fun x ↦ (e.symm x).1) heq
        rwa [congrArg Subtype.val (e.symm_apply_apply ⟨ν, hk1, hi⟩)] at this
      · rintro rfl; refine ⟨(e.symm univS).2.1, (e.symm univS).2.2, ?_⟩
        have h2 := card_asymNegOneUp_eq h1 (e.symm univS); rw [e.apply_symm_apply] at h2
        simpa [univS, hd, hc, hbase] using h2
    rw [hsub, Finset.card_singleton]
  have hd5 : projDownSet (kAsymPartitions (-1)) lam 5 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ by
      obtain ⟨_, hinter, hcard⟩ := mem_projDownSet.mp hμ
      have hbot : μ = ⊥ := by
        ext c; exact ⟨fun h ↦ absurd (Finset.card_pos.mpr ⟨c, h⟩) (by change ¬ 0 < μ.card; omega),
          fun h ↦ absurd h (by simp)⟩
      have hr := (YoungDiagram.interlacedBy_iff.mp hinter 0).1
      have hl : lam.rowLen 1 = 1 := by
        rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide
      rw [hbot, YoungDiagram.rowLen_bot, hl] at hr; omega
  have hd3 : projDownSet (kAsymPartitions (-1)) lam 3 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ by
      obtain ⟨hk1, hinter, hcard⟩ := mem_projDownSet.mp hμ
      have hr := YoungDiagram.interlacedBy_iff.mp hinter
      have hl0 : lam.rowLen 0 = 3 := by
        rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
      have hl1 : lam.rowLen 1 = 1 := by
        rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide
      have hl2 : lam.rowLen 2 = 1 := by
        rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨2, by decide⟩]; decide
      have hl3 : lam.rowLen 3 = 0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
      have h0 := hr 0; have h1' := hr 1; have h2' := hr 2; have h3' := hr 3
      change lam.rowLen 1 ≤ μ.rowLen 0 ∧ μ.rowLen 0 ≤ lam.rowLen 0 at h0
      change lam.rowLen 2 ≤ μ.rowLen 1 ∧ μ.rowLen 1 ≤ lam.rowLen 1 at h1'
      change lam.rowLen 3 ≤ μ.rowLen 2 ∧ μ.rowLen 2 ≤ lam.rowLen 2 at h2'
      change lam.rowLen 4 ≤ μ.rowLen 3 ∧ μ.rowLen 3 ≤ lam.rowLen 3 at h3'
      have hcol : μ.colLen 0 ≤ 3 := by
        by_contra! hlt
        have : 0 < μ.rowLen 3 :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
        omega
      have hsum : μ.card = μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 := by
        rw [YoungDiagram.card_eq_sum_range_rowLen μ hcol, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring
      have ha' := μ.rowLen_anti 1 2 (by omega)
      have hdur : μ.durfee = 1 := by
        have := YoungDiagram.lt_durfee_iff.mpr
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < μ.rowLen 0))
        have hn : ¬ 1 < μ.durfee := fun h ↦ by
          have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp h); omega
        omega
      have hk0 := mem_kAsymPartitions_neg_one_iff.mp hk1 0 (by omega)
      rw [YoungDiagram.frobeniusArm_eq_rowLen_sub, YoungDiagram.frobeniusLeg_eq_colLen_sub] at hk0
      have hle2 : μ.colLen 0 ≤ 2 := by
        by_contra! hlt
        have : 0 < μ.rowLen 2 :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
        omega
      have hge2 : 2 ≤ μ.colLen 0 :=
        YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < μ.rowLen 1))
      omega
  exact ⟨hup, by rw [hd5, hd3]; simp⟩

/-- Counterexample showing strip sizes in `𝒰_{ℙ_asym^{-1}}(lam, k)` need not be even (`L1625`,
`L1720`, Example 3.5 `lam = (3, 2)`). -/
theorem erratum2_oddStrip_counterexample :
    let lam := YoungDiagram.ofRowLensFin ![3, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    (projUpSet (kAsymPartitions (-1)) lam 1).Nonempty ∧
      ∀ m, projUpSet (kAsymPartitions (-1)) lam (2 * m) = ∅ := by
  intro lam
  have hc : lam.card = 5 := by rw [YoungDiagram.card_ofRowLensFin]; decide
  have hd : lam.durfee = 2 := durfee_ofRowLensFin ![3, 2] _ (by omega)
    (fun _ ↦ by decide +revert) (fun h ↦ by omega)
  obtain ⟨ha0, hb0⟩ := frob_rowLensFin (f := ![3, 2])
    (hf := Fin.antitone_iff_succ_le.mpr (by decide))
    (by decide : 0 < 2) 2 1 rfl (by rw [YoungDiagram.colLen_ofRowLensFin]; decide)
  obtain ⟨ha1, hb1⟩ := frob_rowLensFin (f := ![3, 2])
    (hf := Fin.antitone_iff_succ_le.mpr (by decide))
    (by decide : 1 < 2) 0 0 rfl (by rw [YoungDiagram.colLen_ofRowLensFin]; decide)
  change lam.frobeniusArm 0 = 2 at ha0; change lam.frobeniusLeg 0 = 1 at hb0
  change lam.frobeniusArm 1 = 0 at ha1; change lam.frobeniusLeg 1 = 0 at hb1
  have h1 : NegOneAsymInterlacing lam := negOneAsymInterlacing_iff.mpr
    ⟨fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega,
      fun i hi ↦ by
        have : i = 0 := (by omega); subst this
        change lam.frobeniusLeg 1 + 2 ≤ lam.frobeniusArm 0; omega⟩
  have hbase : asymNegOneBaseOffset lam = 1 := by
    rw [asymNegOneBaseOffset_def, hd, Finset.sum_range_succ, Finset.sum_range_one,
      ha0, ha1, hb0, hb1]; decide
  refine ⟨⟨((asymNegOneUpEquivPowerset h1).symm
        ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩).1,
      mem_projUpSet.mpr ?_⟩, fun m ↦ Finset.eq_empty_iff_forall_notMem.mpr fun ν hν ↦ ?_⟩
  · set ν := (asymNegOneUpEquivPowerset h1).symm
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have h2 := card_asymNegOneUp_eq h1 ν
    rw [(asymNegOneUpEquivPowerset h1).apply_symm_apply] at h2
    exact ⟨ν.2.1, ν.2.2, by simpa [hc, hbase] using h2⟩
  · obtain ⟨hk1, hinter, hcard⟩ := mem_projUpSet.mp hν
    have h2 := card_asymNegOneUp_eq h1 ⟨ν, hk1, hinter⟩
    change ν.card = lam.card + asymNegOneBaseOffset lam + 2 * _ at h2; omega
end Papers.arxiv_2404_04014
