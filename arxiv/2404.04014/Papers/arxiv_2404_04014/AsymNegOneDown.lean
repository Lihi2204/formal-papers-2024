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

public import Papers.arxiv_2404_04014.AsymNegOneUp

/-!
# Downward Strip and Boundary Bijections for `(-1)`-Asymmetric Partitions (`ℙ_asym^{-1}`)

Formalization of the downward vertical-strip bijection `asymNegOneDownEquivPowerset`, both
boundary projection bijections (`asymNegOneRowStarBij`, `asymNegOneColStarBij`), cardinality
projection identities, and triangular dual growth rules for `(-1)`-asymmetric partitions
(`ℙ_asym^{-1}`, §3.1.5, §3.2) in Florian Schreier-Aigner, *Growth diagram proofs for the
Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`). All declarations in this module rely
only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014
/-! ### Family 5: `(-1)`-Asymmetric Partitions (`ℙ_asym^{-1}`) — Downward Bijection -/

private noncomputable def fiberEquivSucc {P Q : YoungDiagram → Prop} {sD sU : Finset YoungDiagram}
    {n base k lamCard : ℕ} (emb : Fin n ↪ Fin (n + 1)) (p : Fin (n + 1))
    (hnp : ∀ i, emb i ≠ p) (hcov : ∀ j ≠ p, ∃ i, emb i = j)
    (eD : {μ // P μ} ≃ Finset (Fin n)) (eU : Finset (Fin (n + 1)) ≃ {ν // Q ν})
    (hD_mem : ∀ μ, μ ∈ sD ↔ P μ ∧ (μ.card + k = lamCard ∨ (2 ≤ k ∧ μ.card + (k - 2) = lamCard)))
    (hU_mem : ∀ ν, ν ∈ sU ↔ Q ν ∧ ν.card = lamCard + k)
    (hD_card : ∀ x : {μ // P μ}, x.1.card + (base + 2 * (eD x).card) = lamCard)
    (hU_card : ∀ J : Finset (Fin (n + 1)), (eU J).1.card = lamCard + base + 2 * J.card) :
    {μ // μ ∈ sD} ≃ {ν // ν ∈ sU} := by
  classical
  let mapS : Finset (Fin n) → Finset (Fin (n + 1)) := fun I ↦ I.map emb
  have hp_not : ∀ I : Finset (Fin n), p ∉ mapS I := fun I hm ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm; exact hnp i hi
  have hmap_card : ∀ I : Finset (Fin n), (mapS I).card = I.card := fun I ↦ Finset.card_map emb
  have hins_card : ∀ I : Finset (Fin n), (insert p (mapS I)).card = I.card + 1 := fun I ↦ by
    rw [Finset.card_insert_of_notMem (hp_not I), hmap_card]
  let fwd : Finset (Fin n) × Bool → Finset (Fin (n + 1)) := fun ⟨I, b⟩ ↦
    cond b (insert p (mapS I)) (mapS I)
  have hfwd_card : ∀ I b, (fwd (I, b)).card = I.card + cond b 1 0 := fun I b ↦ by
    cases b <;> simp [fwd, hmap_card, hins_card]
  have hp_mem : ∀ I b, p ∈ fwd (I, b) ↔ b = true := fun I b ↦ by
    cases b <;> simp [fwd, hp_not I]
  let inv : Finset (Fin (n + 1)) → Finset (Fin n) × Bool := fun J ↦
    (Finset.univ.filter fun i ↦ emb i ∈ J, decide (p ∈ J))
  have hleft : ∀ x : Finset (Fin n) × Bool, inv (fwd x) = x := fun ⟨I, b⟩ ↦ by
    ext j
    · simp only [inv, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b <;> simp [fwd, mapS, hnp j]
    · simp only [inv, hp_mem]; cases b <;> simp
  have hright : ∀ J : Finset (Fin (n + 1)), fwd (inv J) = J := fun J ↦ by
    have hsub : mapS (inv J).1 = J.erase p := by
      ext y; simp only [mapS, inv, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      refine ⟨?_, fun ⟨hpy, hy⟩ ↦ ?_⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨hnp i, hi⟩
      · obtain ⟨i, hi⟩ := hcov y hpy; exact ⟨i, hi ▸ hy, hi⟩
    by_cases hpJ : p ∈ J
    · have hdec : (inv J).2 = true := decide_eq_true hpJ
      simp only [fwd, hdec, Bool.cond_true, hsub, Finset.insert_erase hpJ]
    · have hdec : (inv J).2 = false := decide_eq_false hpJ
      simp only [fwd, hdec, Bool.cond_false, hsub, Finset.erase_eq_of_notMem hpJ]
  exact
    { toFun := fun ⟨μ, hμ⟩ ↦
        let hP := (hD_mem μ).mp hμ
        let I := eD ⟨μ, hP.1⟩
        let b := decide (μ.card + k ≠ lamCard)
        let J := fwd (I, b)
        ⟨(eU J).1, (hU_mem _).mpr ⟨(eU J).2, by
          have h1 : μ.card + (base + 2 * I.card) = lamCard := hD_card ⟨μ, hP.1⟩
          have h2 := hU_card J
          rcases hP.2 with hc | ⟨hk2, hc⟩
          · have hb : b = false := decide_eq_false (not_not.mpr hc)
            have hJ : J.card = I.card := by dsimp [J]; rw [hb]; exact hfwd_card I false
            omega
          · have hb : b = true := decide_eq_true (by omega)
            have hJ : J.card = I.card + 1 := by dsimp [J]; rw [hb]; exact hfwd_card I true
            omega⟩⟩
      invFun := fun ⟨ν, hν⟩ ↦
        let hQ := (hU_mem ν).mp hν
        let J := eU.symm ⟨ν, hQ.1⟩
        let I := (inv J).1
        ⟨(eD.symm I).1, (hD_mem _).mpr ⟨(eD.symm I).2, by
          have h1 := hD_card (eD.symm I); rw [eD.apply_symm_apply] at h1
          have h2 := hU_card J; rw [eU.apply_symm_apply] at h2
          change ν.card = lamCard + base + 2 * J.card at h2
          have hJ : J.card = I.card + cond (inv J).2 1 0 := by
            conv_lhs => rw [← hright J]
            exact hfwd_card I (inv J).2
          have h3 := hQ.2
          cases hb : (inv J).2 <;> rw [hb] at hJ
          · simp only [Bool.cond_false] at hJ; exact Or.inl (by omega)
          · simp only [Bool.cond_true] at hJ; exact Or.inr ⟨by omega, by omega⟩⟩⟩
      left_inv := fun ⟨μ, hμ⟩ ↦ Subtype.ext (by
        dsimp
        set hP := (hD_mem μ).mp hμ
        set I := eD ⟨μ, hP.1⟩
        set b := decide (μ.card + k ≠ lamCard)
        have h1 : (eU.symm ⟨(eU (fwd (I, b))).1, (eU (fwd (I, b))).2⟩) = fwd (I, b) :=
          eU.symm_apply_apply (fwd (I, b))
        change (eD.symm (inv (eU.symm ⟨(eU (fwd (I, b))).1, (eU (fwd (I, b))).2⟩)).1).1 = μ
        rw [h1, hleft (I, b)]; exact congrArg Subtype.val (eD.symm_apply_apply ⟨μ, hP.1⟩))
      right_inv := fun ⟨ν, hν⟩ ↦ Subtype.ext (by
        dsimp
        set hQ := (hU_mem ν).mp hν
        set J := eU.symm ⟨ν, hQ.1⟩
        have hb : decide ((eD.symm (inv J).1).1.card + k ≠ lamCard) = (inv J).2 := by
          have h1 := hD_card (eD.symm (inv J).1); rw [eD.apply_symm_apply] at h1
          have h2 := hU_card J; rw [eU.apply_symm_apply] at h2
          change ν.card = lamCard + base + 2 * J.card at h2
          have hJ : J.card = (inv J).1.card + cond (inv J).2 1 0 := by
            conv_lhs => rw [← hright J]
            exact hfwd_card (inv J).1 (inv J).2
          have h3 := hQ.2
          cases hc : (inv J).2 <;> rw [hc] at hJ
          · simp only [Bool.cond_false] at hJ; exact decide_eq_false (by omega)
          · simp only [Bool.cond_true] at hJ; exact decide_eq_true (by omega)
        have h1 : (eD ⟨(eD.symm (inv J).1).1, (eD.symm (inv J).1).2⟩) = (inv J).1 :=
          eD.apply_symm_apply (inv J).1
        change (eU (fwd (eD ⟨(eD.symm (inv J).1).1, (eD.symm (inv J).1).2⟩,
          decide ((eD.symm (inv J).1).1.card + k ≠ lamCard)))).1 = ν
        rw [h1, hb, hright J]
        exact congrArg Subtype.val (eU.apply_symm_apply ⟨ν, hQ.1⟩)) }

private def asymNegOneDownLeg (lam : YoungDiagram) (T : Finset (Fin lam.durfee)) (i : ℕ) : ℕ :=
  if lam.frobeniusArm i = lam.frobeniusLeg i + 2 ∨ ∃ hi : i < lam.durfee, ⟨i, hi⟩ ∈ T then
    lam.frobeniusArm i - 2
  else lam.frobeniusArm i - 1

private def asymNegOneDownDurfee (lam : YoungDiagram) : ℕ :=
  if 0 < lam.durfee ∧ lam.frobeniusArm (lam.durfee - 1) = 0 then lam.durfee - 1 else lam.durfee

private theorem asymNegOneDownDurfee_le (lam : YoungDiagram) :
    asymNegOneDownDurfee lam ≤ lam.durfee := by dsimp [asymNegOneDownDurfee]; split_ifs <;> omega

private theorem asymNegOneDownLeg_bounds {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymNegOneSetR lam) :
    (∀ i < asymNegOneDownDurfee lam, asymNegOneDownLeg lam T i ≤ lam.frobeniusLeg i ∧
      asymNegOneDownLeg lam T i + 1 ≤ lam.frobeniusArm i ∧
      lam.frobeniusArm i ≤ asymNegOneDownLeg lam T i + 2) ∧
    (∀ i, i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) + 1 ≤ asymNegOneDownLeg lam T i) := by
  rw [negOneAsymInterlacing_iff] at h
  have hm_le := asymNegOneDownDurfee_le lam
  refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
  · have hid : i < lam.durfee := hi.trans_le hm_le
    have h1 := h.1 i hid
    have hpos_a : 1 ≤ lam.frobeniusArm i := by
      by_cases hi1 : i + 1 < lam.durfee
      · have h2 := h.2 i hi1; omega
      · have heq : i = lam.durfee - 1 := by omega
        dsimp [asymNegOneDownDurfee] at hi; split_ifs at hi with h0
        · have := lam.frobeniusArm_lt_frobeniusArm (by omega : i < lam.durfee - 1)
            (by omega : lam.durfee - 1 < lam.durfee)
          omega
        · by_contra hle; exact h0 ⟨by omega, by rw [← heq]; omega⟩
    dsimp [asymNegOneDownLeg]; split_ifs with hc
    · rcases hc with heq | ⟨_, hm⟩
      · omega
      · have hr := mem_asymNegOneSetR.mp (hT hm); dsimp at hr
        split_ifs at hr with hi1
        · have h2 := h.2 i hi1; omega
        · omega
    · omega
  · have h2 := h.2 i hi1; dsimp [asymNegOneDownLeg]; split_ifs with hc
    · rcases hc with heq | ⟨_, hm⟩
      · have hlt := lam.frobeniusLeg_lt_frobeniusLeg (Nat.lt_add_one i) hi1; omega
      · have hr := mem_asymNegOneSetR.mp (hT hm); dsimp at hr
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hi1 hn] at hr; omega
    · omega

private theorem asymNegOneDownLeg_strictAnti {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymNegOneSetR lam) :
    StrictAntiOn (asymNegOneDownLeg lam T) (Set.Iio (asymNegOneDownDurfee lam)) :=
  strictAntiOn_Iio_of_lt_succ fun i hi1 ↦ by
    have hm_le := asymNegOneDownDurfee_le lam
    have h1 := (asymNegOneDownLeg_bounds h hT).1 (i + 1) hi1
    have h2 := (asymNegOneDownLeg_bounds h hT).2 i (by omega); omega

private def asymNegOneDownOfSubset {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    (T : Finset (Fin lam.durfee)) (hT : T ⊆ asymNegOneSetR lam) : YoungDiagram :=
  ofFrobeniusRange (asymNegOneDownDurfee lam)
    (fun i ↦ asymNegOneDownLeg lam T i + 1) (asymNegOneDownLeg lam T)
    (fun _ ha _ hb hab ↦ Nat.add_lt_add_right (asymNegOneDownLeg_strictAnti h hT ha hb hab) 1)
    (asymNegOneDownLeg_strictAnti h hT)

private theorem asymNegOneDownOfSubset_spec {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymNegOneSetR lam) :
    asymNegOneDownOfSubset h T hT ∈ kAsymPartitions (-1) ∧
      lam.IsVerticalStrip (asymNegOneDownOfSubset h T hT) ∧
      (asymNegOneDownOfSubset h T hT).card + (asymNegOneBaseOffset lam + 2 * T.card) = lam.card ∧
      (Finset.univ.filter fun i : Fin lam.durfee ↦
        i ∈ asymNegOneSetR lam ∧
          (i.1 < (asymNegOneDownOfSubset h T hT).durfee →
            (asymNegOneDownOfSubset h T hT).frobeniusLeg i.1 = lam.frobeniusArm i.1 - 2)) = T := by
  set μ := asymNegOneDownOfSubset h T hT
  set m := asymNegOneDownDurfee lam
  have hm_le := asymNegOneDownDurfee_le lam
  have hd : μ.durfee = m := durfee_ofFrobeniusRange m _ _ _ _
  have harm : ∀ i < m, μ.frobeniusArm i = asymNegOneDownLeg lam T i + 1 :=
    fun _ hi ↦ frobeniusArm_ofFrobeniusRange m _ _ _ _ hi
  have hleg : ∀ i < m, μ.frobeniusLeg i = asymNegOneDownLeg lam T i :=
    fun _ hi ↦ frobeniusLeg_ofFrobeniusRange m _ _ _ _ hi
  obtain ⟨hb1, hb2⟩ := asymNegOneDownLeg_bounds h hT
  have ha0_not_mem : ∀ h0 : 0 < lam.durfee ∧ lam.frobeniusArm (lam.durfee - 1) = 0,
      ¬ ∃ hi : lam.durfee - 1 < lam.durfee, ⟨lam.durfee - 1, hi⟩ ∈ T := by
    rintro ⟨hpos, ha0⟩ ⟨_, hm⟩
    have hr := mem_asymNegOneSetR.mp (hT hm); dsimp at hr
    rw [ite_eq_right_iff.mpr (by omega), ha0] at hr; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_kAsymPartitions_neg_one_iff]; intro i hi
    rw [harm i (hd ▸ hi), hleg i (hd ▸ hi)]
  · rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose]
    by_cases h0 : 0 < lam.durfee ∧ lam.frobeniusArm (lam.durfee - 1) = 0
    · have hm_eq : m = lam.durfee - 1 := by
        dsimp [m, asymNegOneDownDurfee]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn
      have hd_tr : lam.transpose.durfee = μ.transpose.durfee + 1 := by
        rw [YoungDiagram.durfee_transpose, YoungDiagram.durfee_transpose, hd, hm_eq]; omega
      rw [interlacedBy_iff_frobenius_succ hd_tr]
      simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusLeg_transpose,
        YoungDiagram.frobeniusArm_transpose, hd]
      refine ⟨hm_eq ▸ h0.2, fun i hi ↦ ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
      · rw [hleg i hi]; exact (hb1 i hi).1
      · rw [hleg i hi]; exact hb2 i (by omega)
      · rw [harm j hj]; have := hb1 j hj; omega
    · have hm_eq : m = lam.durfee := by
        dsimp [m, asymNegOneDownDurfee]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h0
      have hd_tr : lam.transpose.durfee = μ.transpose.durfee := by
        rw [YoungDiagram.durfee_transpose, YoungDiagram.durfee_transpose, hd, hm_eq]
      rw [interlacedBy_iff_frobenius_eq hd_tr]
      simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusLeg_transpose,
        YoungDiagram.frobeniusArm_transpose, hd, hm_eq]
      refine ⟨fun i hi ↦ ⟨?_, fun hi1 ↦ ?_⟩, fun j hj ↦ ?_⟩
      · rw [hleg i (by omega)]; exact (hb1 i (by omega)).1
      · rw [hleg i (by omega)]; exact hb2 i hi1
      · rw [harm j (by omega)]; have := hb1 j (by omega); omega
  · have hμ_card : μ.card = ∑ i ∈ Finset.range lam.durfee,
        (if lam.frobeniusArm i = 0 then 0 else 2 * asymNegOneDownLeg lam T i + 2) := by
      have hc0 : μ.card = m + (∑ i ∈ Finset.range m, (asymNegOneDownLeg lam T i + 1)) +
          ∑ i ∈ Finset.range m, asymNegOneDownLeg lam T i := card_ofFrobeniusRange m _ _ _ _
      have hc1 : μ.card = ∑ i ∈ Finset.range m, (2 * asymNegOneDownLeg lam T i + 2) := by
        have hsum : ∑ i ∈ Finset.range m, (2 * asymNegOneDownLeg lam T i + 2) =
            m + (∑ i ∈ Finset.range m, (asymNegOneDownLeg lam T i + 1)) +
              ∑ i ∈ Finset.range m, asymNegOneDownLeg lam T i := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            ← Finset.mul_sum]; ring
        exact hc0.trans hsum.symm
      rw [hc1]
      by_cases h0 : 0 < lam.durfee ∧ lam.frobeniusArm (lam.durfee - 1) = 0
      · have hm_eq : m = lam.durfee - 1 := by
          dsimp [m, asymNegOneDownDurfee]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn
        have hdl : lam.durfee = m + 1 := by omega
        have hm_sum : (∑ i ∈ Finset.range m, (2 * asymNegOneDownLeg lam T i + 2)) =
            ∑ i ∈ Finset.range m,
              if lam.frobeniusArm i = 0 then 0 else 2 * asymNegOneDownLeg lam T i + 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          have hlt := lam.frobeniusArm_lt_frobeniusArm (by omega : i < lam.durfee - 1)
            (by omega)
          exact (ite_eq_right_iff.mpr fun hzero ↦ by omega).symm
        have hlast_zero : (if lam.frobeniusArm m = 0 then 0
            else 2 * asymNegOneDownLeg lam T m + 2) = 0 := by
          rw [hm_eq]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h0.2 hn
        rw [hdl, Finset.sum_range_succ, hm_sum, hlast_zero, add_zero]
      · have hm_eq : m = lam.durfee := by
          dsimp [m, asymNegOneDownDurfee]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h0
        rw [hm_eq]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hpos_a : 1 ≤ lam.frobeniusArm i := by
          by_cases hil : i = lam.durfee - 1
          · subst hil; by_contra hle; exact h0 ⟨by omega, by omega⟩
          · have hlt := lam.frobeniusArm_lt_frobeniusArm (by omega : i < lam.durfee - 1)
              (by omega)
            omega
        exact (ite_eq_right_iff.mpr fun hzero ↦ by omega).symm
    rw [hμ_card, YoungDiagram.card_eq_durfee_add_sum_frobenius lam, Finset.sum_add_distrib,
      asymNegOneBaseOffset_def, two_mul_card_finset_fin T]
    have hpt : ∀ i ∈ Finset.range lam.durfee,
        (if lam.frobeniusArm i = 0 then 0 else 2 * asymNegOneDownLeg lam T i + 2) +
          (if lam.frobeniusArm i = lam.frobeniusLeg i + 2 then 1
            else lam.frobeniusLeg i + 1 - lam.frobeniusArm i) +
          (if ∃ hi : i < lam.durfee, ⟨i, hi⟩ ∈ T then 2 else 0) =
          1 + (lam.frobeniusArm i + lam.frobeniusLeg i) := by
      intro i hi; rw [Finset.mem_range] at hi
      have hle := (negOneAsymInterlacing_iff.mp h).1 i hi
      by_cases ha0 : lam.frobeniusArm i = 0
      · have hil : i = lam.durfee - 1 := by
          by_contra hne
          have hlt := lam.frobeniusArm_lt_frobeniusArm (by omega : i < lam.durfee - 1) (by omega)
          omega
        subst hil
        have hnotT := ha0_not_mem ⟨by omega, ha0⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha0 hn,
          ite_eq_right_iff.mpr fun hc ↦ by omega,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hnotT]; omega
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc ha0]
        dsimp [asymNegOneDownLeg]
        by_cases heq : lam.frobeniusArm i = lam.frobeniusLeg i + 2
        · have hnotT : ¬ ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T := by
            rintro ⟨_, hm⟩; have h1 := (mem_asymNegOneSetR.mp (hT hm)).1; dsimp at h1; omega
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl heq) hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd heq hn,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hnotT]; omega
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc heq]
          by_cases hm' : ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T
          · have hr := mem_asymNegOneSetR.mp (hT hm'.choose_spec); dsimp at hr
            have ha2 : 2 ≤ lam.frobeniusArm i := by
              split_ifs at hr with hi1
              · have := (negOneAsymInterlacing_iff.mp h).2 i hi1; omega
              · omega
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr hm') hn,
              ite_eq_left_iff.mpr fun hn ↦ absurd hm' hn]; omega
          · rw [ite_eq_right_iff.mpr fun hc ↦ hc.elim (fun h1 ↦ absurd h1 heq)
                (fun h2 ↦ absurd h2 hm'),
              ite_eq_right_iff.mpr fun hc ↦ absurd hc hm']; omega
    have hs := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one] at hs ⊢
    omega
  · ext ⟨i, hi⟩; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hd]
    refine ⟨fun ⟨hr, hval⟩ ↦ ?_, fun hm ↦ ⟨hT hm, fun him ↦ ?_⟩⟩
    · have hr' := mem_asymNegOneSetR.mp hr; dsimp at hr'
      by_cases him : i < m
      · have hv := hval him; rw [hleg i him] at hv
        have ha2 : 2 ≤ lam.frobeniusArm i := by
          split_ifs at hr' with hi1
          · have := (negOneAsymInterlacing_iff.mp h).2 i hi1; omega
          · omega
        dsimp [asymNegOneDownLeg] at hv; split_ifs at hv with hc
        · exact (hc.resolve_left (ne_of_lt hr'.1)).2
        · omega
      · exfalso
        have h0 : 0 < lam.durfee ∧ lam.frobeniusArm (lam.durfee - 1) = 0 := by
          by_contra hn
          have hm_eq : m = lam.durfee := by
            dsimp [m, asymNegOneDownDurfee]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hn
          omega
        have hm_eq : m = lam.durfee - 1 := by
          dsimp [m, asymNegOneDownDurfee]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn
        have hil : i = lam.durfee - 1 := by omega
        subst hil; rw [ite_eq_right_iff.mpr (by omega), h0.2] at hr'; omega
    · rw [hleg i him]; dsimp [asymNegOneDownLeg]
      exact ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr ⟨hi, hm⟩) hn

/-- Characterization of existence of `μ ∈ ℙ_asym^{-1}` with `μ ≺' lam` (`L1690–1694`). -/
theorem exists_negOneAsym_isVerticalStrip_iff (lam : YoungDiagram) :
    (∃ μ ∈ kAsymPartitions (-1), lam.IsVerticalStrip μ) ↔ NegOneAsymInterlacing lam := by
  refine ⟨?_, fun h ↦ ⟨asymNegOneDownOfSubset h ∅ (Finset.empty_subset _),
    (asymNegOneDownOfSubset_spec h (Finset.empty_subset _)).1,
    (asymNegOneDownOfSubset_spec h (Finset.empty_subset _)).2.1⟩⟩
  rintro ⟨μ, hμ, hvert⟩; rw [mem_kAsymPartitions_neg_one_iff] at hμ
  rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose] at hvert
  obtain ⟨hd1, hd2⟩ := interlacedBy_durfee_bounds hvert
  simp only [YoungDiagram.durfee_transpose] at hd1 hd2
  rw [negOneAsymInterlacing_iff]
  by_cases hdeq : lam.durfee = μ.durfee
  · obtain ⟨harm, hleg⟩ := (interlacedBy_iff_frobenius_eq (by simp [hdeq])).mp hvert
    simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusArm_transpose,
      YoungDiagram.frobeniusLeg_transpose] at harm hleg
    refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
    · have him : i < μ.durfee := by omega
      have h1 := (harm i him).1; have h2 := hleg i him; have h3 := hμ i him; omega
    · have him : i < μ.durfee := by omega
      have h1 := (harm i him).2 (by omega); have h2 := hleg i him; have h3 := hμ i him; omega
  · have hd_succ : lam.transpose.durfee = μ.transpose.durfee + 1 := by simp; omega
    obtain ⟨h0, harm, hleg⟩ := (interlacedBy_iff_frobenius_succ hd_succ).mp hvert
    simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusArm_transpose,
      YoungDiagram.frobeniusLeg_transpose] at h0 harm hleg
    refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
    · by_cases him : i < μ.durfee
      · have h1 := (harm i him).1; have h2 := hleg i him; have h3 := hμ i him; omega
      · have heq : i = μ.durfee := by omega
        subst heq; omega
    · have him : i < μ.durfee := by omega
      have h1 := (harm i him).2; have h2 := hleg i him; have h3 := hμ i him; omega

/-- Subset bijection `{μ ∈ ℙ_asym^{-1} // μ ≺' lam} ≃ Finset.powerset (asymNegOneSetR lam)`. -/
def asymNegOneDownEquivPowerset {lam : YoungDiagram} (h : NegOneAsymInterlacing lam) :
    {μ // μ ∈ kAsymPartitions (-1) ∧ lam.IsVerticalStrip μ} ≃ ↥(asymNegOneSetR lam).powerset where
  toFun μ := ⟨Finset.univ.filter fun i : Fin lam.durfee ↦
      i ∈ asymNegOneSetR lam ∧
        (i.1 < μ.1.durfee → μ.1.frobeniusLeg i.1 = lam.frobeniusArm i.1 - 2),
    Finset.mem_powerset.mpr fun _ hi ↦ (Finset.mem_filter.mp hi).2.1⟩
  invFun T := ⟨asymNegOneDownOfSubset h T.1 (Finset.mem_powerset.mp T.2),
    (asymNegOneDownOfSubset_spec h (Finset.mem_powerset.mp T.2)).1,
    (asymNegOneDownOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.1⟩
  left_inv := by
    rintro ⟨μ, hμ, hvert⟩; apply Subtype.ext; dsimp
    set T := Finset.univ.filter fun i : Fin lam.durfee ↦
      i ∈ asymNegOneSetR lam ∧ (i.1 < μ.durfee → μ.frobeniusLeg i.1 = lam.frobeniusArm i.1 - 2)
    have hT : T ⊆ asymNegOneSetR lam := fun _ hi ↦ (Finset.mem_filter.mp hi).2.1
    have hvert' := YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hvert
    obtain ⟨hd1, hd2⟩ := interlacedBy_durfee_bounds hvert'
    simp only [YoungDiagram.durfee_transpose] at hd1 hd2
    have hleg_eq : ∀ i < μ.durfee, μ.frobeniusLeg i = asymNegOneDownLeg lam T i := fun i him ↦ by
      have hk := mem_kAsymPartitions_neg_one_iff.mp hμ i him
      have hb_bounds : μ.frobeniusLeg i ≤ lam.frobeniusLeg i ∧
          (i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) + 1 ≤ μ.frobeniusLeg i) ∧
          μ.frobeniusArm i ≤ lam.frobeniusArm i ∧ lam.frobeniusArm i ≤ μ.frobeniusArm i + 1 := by
        by_cases hdeq : lam.durfee = μ.durfee
        · obtain ⟨harm, hleg⟩ := (interlacedBy_iff_frobenius_eq (by simp [hdeq])).mp hvert'
          simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusArm_transpose,
            YoungDiagram.frobeniusLeg_transpose] at harm hleg
          exact ⟨(harm i him).1, fun hi1 ↦ (harm i him).2 (by omega), hleg i him⟩
        · obtain ⟨_, harm, hleg⟩ :=
            (interlacedBy_iff_frobenius_succ (by simp; omega)).mp hvert'
          simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusArm_transpose,
            YoungDiagram.frobeniusLeg_transpose] at harm hleg
          exact ⟨(harm i him).1, fun _ ↦ (harm i him).2, hleg i him⟩
      have ha1 : 1 ≤ lam.frobeniusArm i := by omega
      dsimp [asymNegOneDownLeg]
      by_cases heq : lam.frobeniusArm i = lam.frobeniusLeg i + 2
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl heq) hn]; omega
      · by_cases hval : μ.frobeniusLeg i = lam.frobeniusArm i - 2
        · by_cases hlt2 : 2 ≤ lam.frobeniusArm i ∨ i + 1 < lam.durfee
          · have hr : (⟨i, by omega⟩ : Fin lam.durfee) ∈ asymNegOneSetR lam := by
              rw [mem_asymNegOneSetR]; dsimp; refine ⟨by omega, ?_⟩
              split_ifs with hi1
              · have := hb_bounds.2.1 hi1; omega
              · have := hlt2.resolve_right hi1; omega
            have hm : (⟨i, by omega⟩ : Fin lam.durfee) ∈ T :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, fun _ ↦ hval⟩
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr ⟨by omega, hm⟩) hn, hval]
          · push Not at hlt2
            have ha1_eq : lam.frobeniusArm i = 1 := by omega
            have hle_b := hb_bounds.1
            have hnot : ¬ (lam.frobeniusArm i = lam.frobeniusLeg i + 2 ∨
                  ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T) := by
              rintro (h1 | ⟨_, hm⟩)
              · exact heq h1
              · have hr := mem_asymNegOneSetR.mp (hT hm); dsimp at hr
                rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn (by omega))] at hr; omega
            rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]; omega
        · have hnot : ¬ (lam.frobeniusArm i = lam.frobeniusLeg i + 2 ∨
              ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T) := by
            rintro (h1 | ⟨_, hm⟩)
            · exact heq h1
            · exact hval ((Finset.mem_filter.mp hm).2.2 him)
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]; omega
    have hd_eq : μ.durfee = asymNegOneDownDurfee lam := by
      dsimp [asymNegOneDownDurfee]
      by_cases hdeq : lam.durfee = μ.durfee
      · rw [ite_eq_right_iff.mpr]
        · exact hdeq.symm
        · rintro ⟨_, ha0⟩
          have him : lam.durfee - 1 < μ.durfee := by omega
          have hl := hleg_eq (lam.durfee - 1) him
          have hk := mem_kAsymPartitions_neg_one_iff.mp hμ (lam.durfee - 1) him
          have hle : μ.frobeniusArm (lam.durfee - 1) ≤ lam.frobeniusArm (lam.durfee - 1) := by
            have := (interlacedBy_iff_frobenius_eq (by simp [hdeq])).mp hvert'
            have h1 := this.2 (lam.durfee - 1) (by simpa using him)
            simp only [YoungDiagram.frobeniusLeg_transpose] at h1
            exact h1.1
          omega
      · have hsucc : lam.transpose.durfee = μ.transpose.durfee + 1 := by simp; omega
        obtain ⟨h0, _, _⟩ := (interlacedBy_iff_frobenius_succ hsucc).mp hvert'
        simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusLeg_transpose] at h0
        have hp : 0 < lam.durfee := by omega
        have hl_sub : lam.durfee - 1 = μ.durfee := by omega
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hp, hl_sub ▸ h0⟩ hn]; omega
    exact (eq_ofFrobeniusRange hd_eq
      (fun _ ha _ hb hab ↦ Nat.add_lt_add_right (asymNegOneDownLeg_strictAnti h hT ha hb hab) 1)
      (asymNegOneDownLeg_strictAnti h hT)
      (fun i hi ↦ by
        have him : i < μ.durfee := hd_eq ▸ hi
        have hk := mem_kAsymPartitions_neg_one_iff.mp hμ i him
        have hl := hleg_eq i him; omega)
      (fun i hi ↦ hleg_eq i (hd_eq ▸ hi))).symm
  right_inv T := Subtype.ext (asymNegOneDownOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.2.2


/-- Card formula for downward vertical strips below `lam` in `ℙ_asym^{-1}`. -/
theorem card_asymNegOneDown_eq {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    (μ : {μ // μ ∈ kAsymPartitions (-1) ∧ lam.IsVerticalStrip μ}) :
    μ.1.card + (asymNegOneBaseOffset lam + 2 * (asymNegOneDownEquivPowerset h μ).1.card) =
      lam.card := by
  let T := asymNegOneDownEquivPowerset h μ
  have hμ : μ.1 = ((asymNegOneDownEquivPowerset h).symm T).1 :=
    congrArg Subtype.val ((asymNegOneDownEquivPowerset h).symm_apply_apply μ).symm
  rw [hμ]; exact (asymNegOneDownOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.2.1

/-- First boundary bijection `F^{row*}_{ℙ^{-1}_asym, lam, k}` inserting/removing `s_0`
(`L1722–1728`). -/
noncomputable def asymNegOneRowStarBij (lam : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet lam k} ≃
      {ν // ν ∈ projUpSet (kAsymPartitions (-1)) lam k} := by
  classical
  by_cases h : NegOneAsymInterlacing lam
  · have hcard := card_asymNegOneSetS_eq_succ h
    exact fiberEquivSucc (k := k) (lamCard := lam.card)
      (Fin.succEmb _) 0 (fun i ↦ Fin.succ_ne_zero i)
      (fun j hj ↦ Fin.exists_succ_eq.mpr hj)
      ((asymNegOneDownEquivPowerset h).trans (powersetFinEquiv (asymNegOneSetR lam) rfl).symm)
      ((powersetFinEquiv (asymNegOneSetS lam) hcard).trans (asymNegOneUpEquivPowerset h).symm)
      (fun μ ↦ by
        rw [mem_projDualDownUnion_iff_card]
        refine ⟨fun ⟨hk1, hv, j, hj, hc⟩ ↦ ⟨⟨hk1, hv⟩, ?_⟩,
          fun ⟨⟨hk1, hv⟩, hc⟩ ↦ ⟨hk1, hv, ?_⟩⟩
        · rw [mem_negOneAsymIndexSet] at hj; rcases hj with rfl | ⟨hk2, rfl⟩
          · exact Or.inl hc
          · exact Or.inr ⟨hk2, hc⟩
        · rcases hc with h0 | h2
          · exact ⟨k, mem_negOneAsymIndexSet.mpr (Or.inl rfl), h0⟩
          · exact ⟨k - 2, mem_negOneAsymIndexSet.mpr (Or.inr ⟨h2.1, rfl⟩), h2.2⟩)
      (fun ν ↦ by rw [mem_projUpSet]; tauto)
      (fun x ↦ by
        rw [Equiv.trans_apply, card_powersetFinEquiv_symm]
        exact card_asymNegOneDown_eq h x)
      (fun J ↦ by
        rw [Equiv.trans_apply]
        have hc := card_asymNegOneUp_eq h
          ((asymNegOneUpEquivPowerset h).symm (powersetFinEquiv (asymNegOneSetS lam) hcard J))
        rw [(asymNegOneUpEquivPowerset h).apply_symm_apply, card_powersetFinEquiv] at hc
        exact hc)
  · refine emptyFinsetEquiv (Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_)
      (Finset.eq_empty_iff_forall_notMem.mpr fun ν hν ↦ ?_)
    · obtain ⟨hk1, hv, _⟩ := mem_projDualDownUnion_iff_card.mp hμ
      exact h ((exists_negOneAsym_isVerticalStrip_iff lam).mp ⟨μ, hk1, hv⟩)
    · obtain ⟨hk1, hi, _⟩ := mem_projUpSet.mp hν
      exact h ((exists_negOneAsym_interlacedBy_iff lam).mp ⟨ν, hk1, hi⟩)

/-- Second boundary bijection `F^{col*}_{ℙ^{-1}_asym, lam, k}` inserting/removing `s_n`
(`L1731–1737`). -/
noncomputable def asymNegOneColStarBij (lam : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet lam k} ≃
      {ν // ν ∈ projUpSet (kAsymPartitions (-1)) lam k} := by
  classical
  by_cases h : NegOneAsymInterlacing lam
  · have hcard := card_asymNegOneSetS_eq_succ h
    exact fiberEquivSucc (k := k) (lamCard := lam.card)
      Fin.castSuccEmb (Fin.last _) (fun i ↦ Fin.castSucc_ne_last i)
      (fun j hj ↦ Fin.exists_castSucc_eq.mpr hj)
      ((asymNegOneDownEquivPowerset h).trans (powersetFinEquiv (asymNegOneSetR lam) rfl).symm)
      ((powersetFinEquiv (asymNegOneSetS lam) hcard).trans (asymNegOneUpEquivPowerset h).symm)
      (fun μ ↦ by
        rw [mem_projDualDownUnion_iff_card]
        refine ⟨fun ⟨hk1, hv, j, hj, hc⟩ ↦ ⟨⟨hk1, hv⟩, ?_⟩,
          fun ⟨⟨hk1, hv⟩, hc⟩ ↦ ⟨hk1, hv, ?_⟩⟩
        · rw [mem_negOneAsymIndexSet] at hj; rcases hj with rfl | ⟨hk2, rfl⟩
          · exact Or.inl hc
          · exact Or.inr ⟨hk2, hc⟩
        · rcases hc with h0 | h2
          · exact ⟨k, mem_negOneAsymIndexSet.mpr (Or.inl rfl), h0⟩
          · exact ⟨k - 2, mem_negOneAsymIndexSet.mpr (Or.inr ⟨h2.1, rfl⟩), h2.2⟩)
      (fun ν ↦ by rw [mem_projUpSet]; tauto)
      (fun x ↦ by
        rw [Equiv.trans_apply, card_powersetFinEquiv_symm]
        exact card_asymNegOneDown_eq h x)
      (fun J ↦ by
        rw [Equiv.trans_apply]
        have hc := card_asymNegOneUp_eq h
          ((asymNegOneUpEquivPowerset h).symm (powersetFinEquiv (asymNegOneSetS lam) hcard J))
        rw [(asymNegOneUpEquivPowerset h).apply_symm_apply, card_powersetFinEquiv] at hc
        exact hc)
  · refine emptyFinsetEquiv (Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_)
      (Finset.eq_empty_iff_forall_notMem.mpr fun ν hν ↦ ?_)
    · obtain ⟨hk1, hv, _⟩ := mem_projDualDownUnion_iff_card.mp hμ
      exact h ((exists_negOneAsym_isVerticalStrip_iff lam).mp ⟨μ, hk1, hv⟩)
    · obtain ⟨hk1, hi, _⟩ := mem_projUpSet.mp hν
      exact h ((exists_negOneAsym_interlacedBy_iff lam).mp ⟨ν, hk1, hi⟩)

/-- Universal cardinality projection identity for `ℙ_asym^{-1}` (`L1400` with `𝒟^*`). -/
theorem card_projUpSet_negOneAsym_eq_union (lam : YoungDiagram) (k : ℕ) :
    (projUpSet (kAsymPartitions (-1)) lam k).card =
      (projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet lam k).card := by
  classical
  simpa [Fintype.card_coe] using Fintype.card_congr (asymNegOneRowStarBij lam k).symm

/-- For `k < 2`, `|𝒰_{ℙ^{-1}_asym}(lam, k)| = |𝒟^*_{ℙ^{-1}_asym}(lam, k)|`. -/
theorem card_projUpSet_negOneAsym_of_lt_two {lam : YoungDiagram} {k : ℕ} (hk : k < 2) :
    (projUpSet (kAsymPartitions (-1)) lam k).card =
      (projDualDownSet (kAsymPartitions (-1)) lam k).card := by
  rw [card_projUpSet_negOneAsym_eq_union, card_projDualDownUnion]
  have hsub : negOneAsymIndexSet lam k = {k} := by
    ext j; rw [mem_negOneAsymIndexSet, Finset.mem_singleton]; omega
  rw [hsub, Finset.sum_singleton]

/-- Repaired cardinality identity (`L1400`) for `k + 2` on `ℙ_asym^{-1}` using `𝒟^*`. -/
theorem card_projUpSet_negOneAsym_add_two (lam : YoungDiagram) (k : ℕ) :
    (projUpSet (kAsymPartitions (-1)) lam (k + 2)).card =
      (projDualDownSet (kAsymPartitions (-1)) lam (k + 2)).card +
        (projDualDownSet (kAsymPartitions (-1)) lam k).card := by
  rw [card_projUpSet_negOneAsym_eq_union, card_projDualDownUnion]
  have hsub : negOneAsymIndexSet lam (k + 2) = {k + 2, k} := by
    ext j; rw [mem_negOneAsymIndexSet, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hsub, Finset.sum_pair (by omega)]

/-- First local triangular dual growth rules (`F^{row*}`) for `ℙ_asym^{-1}`. -/
noncomputable def negOneAsymRowTriangularRules (Fstar : LocalDualGrowthRules) :
    LocalTriangularDualGrowthRules (kAsymPartitions (-1)) negOneAsymIndexSet where
  toLocalDualGrowthRules := Fstar
  index_subset := negOneAsymIndexSet_subset_range
  projRule := asymNegOneRowStarBij

@[simp] theorem negOneAsymRowTriangularRules_toLocalDualGrowthRules
    (Fstar : LocalDualGrowthRules) :
    (negOneAsymRowTriangularRules Fstar).toLocalDualGrowthRules = Fstar := by rfl

@[simp] theorem negOneAsymRowTriangularRules_projRule (Fstar : LocalDualGrowthRules) :
    (negOneAsymRowTriangularRules Fstar).projRule = asymNegOneRowStarBij := by rfl

/-- Second local triangular dual growth rules (`F^{col*}`) for `ℙ_asym^{-1}`. -/
noncomputable def negOneAsymColTriangularRules (Fstar : LocalDualGrowthRules) :
    LocalTriangularDualGrowthRules (kAsymPartitions (-1)) negOneAsymIndexSet where
  toLocalDualGrowthRules := Fstar
  index_subset := negOneAsymIndexSet_subset_range
  projRule := asymNegOneColStarBij

@[simp] theorem negOneAsymColTriangularRules_toLocalDualGrowthRules
    (Fstar : LocalDualGrowthRules) :
    (negOneAsymColTriangularRules Fstar).toLocalDualGrowthRules = Fstar := by rfl

/-- Membership characterization for `asymNegOneDownEquivPowerset`. -/
theorem mem_asymNegOneDownEquivPowerset_iff {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    (μ : {μ // μ ∈ kAsymPartitions (-1) ∧ lam.IsVerticalStrip μ}) (i : Fin lam.durfee) :
    i ∈ (asymNegOneDownEquivPowerset h μ).1 ↔
      i ∈ asymNegOneSetR lam ∧
        (i.1 < μ.1.durfee → μ.1.frobeniusLeg i.1 = lam.frobeniusArm i.1 - 2) := by
  simp [asymNegOneDownEquivPowerset]

/-- Explicit characterization of `(asymNegOneRowStarBij lam k ⟨μ, hμ⟩).1 = ν` via the ordered
elements of `asymNegOneSetR lam` and `asymNegOneSetS lam`. -/
theorem asymNegOneRowStarBij_eq_of {lam μ ν : YoungDiagram} {k : ℕ}
    (h : NegOneAsymInterlacing lam)
    (hμ : μ ∈ projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet lam k)
    (hν : ν ∈ projUpSet (kAsymPartitions (-1)) lam k)
    (h0 : (asymNegOneSetS lam).orderEmbOfFin (card_asymNegOneSetS_eq_succ h) 0 ∈
        (asymNegOneUpEquivPowerset h ⟨ν, (mem_projUpSet.mp hν).1, (mem_projUpSet.mp hν).2.1⟩).1 ↔
      μ.card + k ≠ lam.card)
    (hsucc : ∀ i : Fin (asymNegOneSetR lam).card,
      (asymNegOneSetS lam).orderEmbOfFin (card_asymNegOneSetS_eq_succ h) i.succ ∈
          (asymNegOneUpEquivPowerset h ⟨ν, (mem_projUpSet.mp hν).1, (mem_projUpSet.mp hν).2.1⟩).1 ↔
        (asymNegOneSetR lam).orderEmbOfFin rfl i ∈
          (asymNegOneDownEquivPowerset h
            ⟨μ, (mem_projDualDownUnion_iff_card.mp hμ).1,
              (mem_projDualDownUnion_iff_card.mp hμ).2.1⟩).1) :
    (asymNegOneRowStarBij lam k ⟨μ, hμ⟩).1 = ν := by
  have hν_pair : ν ∈ kAsymPartitions (-1) ∧ ν.InterlacedBy lam :=
    ⟨(mem_projUpSet.mp hν).1, (mem_projUpSet.mp hν).2.1⟩
  have hμ_pair : μ ∈ kAsymPartitions (-1) ∧ lam.IsVerticalStrip μ :=
    ⟨(mem_projDualDownUnion_iff_card.mp hμ).1, (mem_projDualDownUnion_iff_card.mp hμ).2.1⟩
  suffices hsub :
      (asymNegOneUpEquivPowerset h ⟨(asymNegOneRowStarBij lam k ⟨μ, hμ⟩).1,
        (mem_projUpSet.mp (asymNegOneRowStarBij lam k ⟨μ, hμ⟩).2).1,
        (mem_projUpSet.mp (asymNegOneRowStarBij lam k ⟨μ, hμ⟩).2).2.1⟩) =
      asymNegOneUpEquivPowerset h ⟨ν, hν_pair⟩ by
    exact congrArg Subtype.val ((asymNegOneUpEquivPowerset h).injective hsub)
  apply (powersetFinEquiv (asymNegOneSetS lam) (card_asymNegOneSetS_eq_succ h)).symm.injective
  have hlhs : (powersetFinEquiv (asymNegOneSetS lam) (card_asymNegOneSetS_eq_succ h)).symm
      (asymNegOneUpEquivPowerset h ⟨(asymNegOneRowStarBij lam k ⟨μ, hμ⟩).1,
        (mem_projUpSet.mp (asymNegOneRowStarBij lam k ⟨μ, hμ⟩).2).1,
        (mem_projUpSet.mp (asymNegOneRowStarBij lam k ⟨μ, hμ⟩).2).2.1⟩) =
      cond (decide (μ.card + k ≠ lam.card))
        (insert 0 (((powersetFinEquiv (asymNegOneSetR lam) rfl).symm
          (asymNegOneDownEquivPowerset h ⟨μ, hμ_pair⟩)).map (Fin.succEmb _)))
        (((powersetFinEquiv (asymNegOneSetR lam) rfl).symm
          (asymNegOneDownEquivPowerset h ⟨μ, hμ_pair⟩)).map (Fin.succEmb _)) := by
    simp only [asymNegOneRowStarBij, h, ↓reduceDIte, fiberEquivSucc, Equiv.coe_fn_mk,
      Equiv.trans_apply, Subtype.coe_eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [hlhs]
  ext j
  rw [mem_powersetFinEquiv_symm_iff]
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · by_cases hne : μ.card + k ≠ lam.card
    · simp [hne, h0.mpr hne]
    · simp [hne, mt h0.mp hne]
  · by_cases hne : μ.card + k ≠ lam.card
    · simp [hne, hsucc i, mem_powersetFinEquiv_symm_iff]
    · simp [hne, hsucc i, mem_powersetFinEquiv_symm_iff]

end Papers.arxiv_2404_04014
