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

public import Papers.arxiv_2404_04014.PartitionFamilies

/-!
# Boundary Projection Bijections for `1`-Asymmetric Partitions (`ℙ_asym^1`)

Formalization of the Frobenius zigzag characterization (`OneAsymInterlacing`), free-choice index
sets (`asymOneSetS`, `asymOneSetR`), base strip-size offset, subset bijections, and the boundary
projection bijection `asymOneRowStarBij` and triangular dual growth rules for `1`-asymmetric
partitions (`ℙ_asym^1`, §3.1.4, §3.2) in Florian Schreier-Aigner, *Growth diagram proofs for the
Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`). All declarations in this module rely
only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014
/-! ### Family 4: `1`-Asymmetric Partitions (`ℙ_asym^1`) -/

/-- Frobenius interlacing condition `b_0 ≥ a_0 ≥ b_1 ≥ ⋯ ≥ b_{l-1} ≥ a_{l-1}` for `ℙ_asym^1`. -/
def OneAsymInterlacing (lam : YoungDiagram) : Prop :=
  (∀ i < lam.durfee, lam.frobeniusArm i ≤ lam.frobeniusLeg i) ∧
    (∀ i, i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) ≤ lam.frobeniusArm i)
theorem oneAsymInterlacing_def (lam : YoungDiagram) :
    OneAsymInterlacing lam = ((∀ i < lam.durfee, lam.frobeniusArm i ≤ lam.frobeniusLeg i) ∧
      (∀ i, i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) ≤ lam.frobeniusArm i)) := by rfl
@[simp, grind =] theorem oneAsymInterlacing_iff {lam : YoungDiagram} :
    OneAsymInterlacing lam ↔ (∀ i < lam.durfee, lam.frobeniusArm i ≤ lam.frobeniusLeg i) ∧
      (∀ i, i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) ≤ lam.frobeniusArm i) := by rfl

/-- Free-choice index set `S^1_lam = {i < l | a_{i-1} > b_i > a_i}` (with `a_{-1} = +∞`). -/
def asymOneSetS (lam : YoungDiagram) : Finset (Fin lam.durfee) :=
  Finset.univ.filter fun i ↦ lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 ∧
    ∀ _ : 0 < i.1, lam.frobeniusLeg i.1 < lam.frobeniusArm (i.1 - 1)
theorem asymOneSetS_def (lam : YoungDiagram) : asymOneSetS lam =
    Finset.univ.filter fun i ↦ lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 ∧
      ∀ _ : 0 < i.1, lam.frobeniusLeg i.1 < lam.frobeniusArm (i.1 - 1) := by rfl
@[simp, grind =] theorem mem_asymOneSetS {lam : YoungDiagram} {i : Fin lam.durfee} :
    i ∈ asymOneSetS lam ↔ lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 ∧
      ∀ _ : 0 < i.1, lam.frobeniusLeg i.1 < lam.frobeniusArm (i.1 - 1) := by
  rw [asymOneSetS_def, Finset.mem_filter]; simp

/-- Free-choice index set `R^1_lam = {i < l | b_{i+1} < a_i < b_i}` (with `b_l = -1`). -/
def asymOneSetR (lam : YoungDiagram) : Finset (Fin lam.durfee) :=
  Finset.univ.filter fun i ↦ lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 ∧
    ∀ _ : i.1 + 1 < lam.durfee, lam.frobeniusLeg (i.1 + 1) < lam.frobeniusArm i.1
theorem asymOneSetR_def (lam : YoungDiagram) : asymOneSetR lam =
    Finset.univ.filter fun i ↦ lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 ∧
      ∀ _ : i.1 + 1 < lam.durfee, lam.frobeniusLeg (i.1 + 1) < lam.frobeniusArm i.1 := by rfl
@[simp, grind =] theorem mem_asymOneSetR {lam : YoungDiagram} {i : Fin lam.durfee} :
    i ∈ asymOneSetR lam ↔ lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 ∧
      ∀ _ : i.1 + 1 < lam.durfee, lam.frobeniusLeg (i.1 + 1) < lam.frobeniusArm i.1 := by
  rw [asymOneSetR_def, Finset.mem_filter]; simp

/-- Minimum strip-size offset `∑_{i < l} (if a_i = b_i then 1 else b_i - a_i - 1)` for
`ℙ_asym^1`. -/
def asymOneBaseOffset (lam : YoungDiagram) : ℕ :=
  ∑ i ∈ Finset.range lam.durfee,
    if lam.frobeniusArm i = lam.frobeniusLeg i then 1
    else lam.frobeniusLeg i - lam.frobeniusArm i - 1
theorem asymOneBaseOffset_def (lam : YoungDiagram) :
    asymOneBaseOffset lam = ∑ i ∈ Finset.range lam.durfee,
      if lam.frobeniusArm i = lam.frobeniusLeg i then 1
      else lam.frobeniusLeg i - lam.frobeniusArm i - 1 := by rfl

/-- **Zigzag cardinality equality** (`|S^1_lam| = |R^1_lam|`) under `OneAsymInterlacing lam`. -/
theorem card_asymOneSetS_eq_card_asymOneSetR {lam : YoungDiagram} (h : OneAsymInterlacing lam) :
    (asymOneSetS lam).card = (asymOneSetR lam).card := by
  rw [oneAsymInterlacing_iff] at h
  simpa [asymOneSetS_def, asymOneSetR_def] using
    zigzag_card_eq (c := 0) lam.strictAntiOn_frobeniusArm lam.strictAntiOn_frobeniusLeg
      (fun i hi ↦ by simpa using h.1 i hi) (fun i hi ↦ by simpa using h.2 i hi)

private def asymOneUpArm (lam : YoungDiagram) (T : Finset (Fin lam.durfee)) (i : ℕ) : ℕ :=
  if lam.frobeniusArm i = lam.frobeniusLeg i ∨ ∃ hi : i < lam.durfee, ⟨i, hi⟩ ∈ T then
    lam.frobeniusLeg i else lam.frobeniusLeg i - 1

private theorem asymOneUpArm_bounds {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymOneSetS lam) :
    (∀ i < lam.durfee, lam.frobeniusArm i ≤ asymOneUpArm lam T i ∧
      asymOneUpArm lam T i ≤ lam.frobeniusLeg i ∧ lam.frobeniusLeg i ≤ asymOneUpArm lam T i + 1) ∧
    (∀ i, i + 1 < lam.durfee → asymOneUpArm lam T (i + 1) + 1 ≤ lam.frobeniusArm i) := by
  rw [oneAsymInterlacing_iff] at h
  refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
  · have := h.1 i hi; dsimp [asymOneUpArm]; split_ifs <;> omega
  · have := h.2 i hi1; have := h.1 (i + 1) hi1; dsimp [asymOneUpArm]; split_ifs with hc
    · rcases hc with heq | ⟨_, hm⟩
      · have := YoungDiagram.frobeniusArm_lt_frobeniusArm (Nat.lt_add_one i) hi1; omega
      · have hs := (mem_asymOneSetS.mp (hT hm)).2 (Nat.succ_pos i); dsimp at hs; omega
    · push Not at hc; have := hc.1; omega

private theorem asymOneUpArm_strictAnti {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymOneSetS lam) :
    StrictAntiOn (asymOneUpArm lam T) (Set.Iio lam.durfee) :=
  strictAntiOn_Iio_of_lt_succ fun i hi1 ↦ by
    have := (asymOneUpArm_bounds h hT).1 i (by omega)
    have := (asymOneUpArm_bounds h hT).2 i hi1; omega

private def asymOneUpOfSubset {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    (T : Finset (Fin lam.durfee)) (hT : T ⊆ asymOneSetS lam) : YoungDiagram :=
  ofFrobeniusRange lam.durfee (asymOneUpArm lam T) (fun i ↦ asymOneUpArm lam T i + 1)
    (asymOneUpArm_strictAnti h hT)
    (fun _ ha _ hb hab ↦ Nat.add_lt_add_right (asymOneUpArm_strictAnti h hT ha hb hab) 1)

private theorem asymOneUpOfSubset_spec {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymOneSetS lam) :
    asymOneUpOfSubset h T hT ∈ kAsymPartitions 1 ∧
      (asymOneUpOfSubset h T hT).InterlacedBy lam ∧
      (asymOneUpOfSubset h T hT).card = lam.card + asymOneBaseOffset lam + 2 * T.card ∧
      (Finset.univ.filter fun i : Fin lam.durfee ↦
        i ∈ asymOneSetS lam ∧
          (asymOneUpOfSubset h T hT).frobeniusArm i.1 = lam.frobeniusLeg i.1) = T := by
  set ν := asymOneUpOfSubset h T hT
  have hd : ν.durfee = lam.durfee := durfee_ofFrobeniusRange _ _ _ _ _
  have harm : ∀ i < lam.durfee, ν.frobeniusArm i = asymOneUpArm lam T i :=
    fun _ hi ↦ frobeniusArm_ofFrobeniusRange _ _ _ _ _ hi
  have hleg : ∀ i < lam.durfee, ν.frobeniusLeg i = asymOneUpArm lam T i + 1 :=
    fun _ hi ↦ frobeniusLeg_ofFrobeniusRange _ _ _ _ _ hi
  obtain ⟨hb1, hb2⟩ := asymOneUpArm_bounds h hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_kAsymPartitions_one_iff]; intro i hi; rw [harm i (hd ▸ hi), hleg i (hd ▸ hi)]
  · rw [interlacedBy_iff_frobenius_eq hd]
    refine ⟨fun i hi ↦ ⟨harm i hi ▸ (hb1 i hi).1, fun hi1 ↦ harm (i + 1) hi1 ▸ hb2 i hi1⟩,
      fun j hj ↦ by rw [hleg j hj]; have := hb1 j hj; omega⟩
  · have hcard : ν.card = lam.durfee + (∑ i ∈ Finset.range lam.durfee, asymOneUpArm lam T i) +
        ∑ i ∈ Finset.range lam.durfee, (asymOneUpArm lam T i + 1) :=
      card_ofFrobeniusRange _ _ _ _ _
    rw [hcard, YoungDiagram.card_eq_durfee_add_sum_frobenius lam,
      Finset.sum_add_distrib, asymOneBaseOffset_def, two_mul_card_finset_fin T]
    have hpt : ∀ i ∈ Finset.range lam.durfee,
        1 + asymOneUpArm lam T i + (asymOneUpArm lam T i + 1) =
          1 + (lam.frobeniusArm i + lam.frobeniusLeg i) +
            (if lam.frobeniusArm i = lam.frobeniusLeg i then 1
              else lam.frobeniusLeg i - lam.frobeniusArm i - 1) +
            if ∃ hi : i < lam.durfee, ⟨i, hi⟩ ∈ T then 2 else 0 := fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi; have hle := (oneAsymInterlacing_iff.mp h).1 i hi'
      dsimp [asymOneUpArm]
      by_cases heq : lam.frobeniusArm i = lam.frobeniusLeg i
      · have hnotT : ¬ ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T := by
          rintro ⟨_, hm⟩; exact (ne_of_lt (mem_asymOneSetS.mp (hT hm)).1) heq
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl heq) hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd heq hn,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hnotT]; omega
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc heq]
        by_cases hm : (⟨i, hi'⟩ : Fin lam.durfee) ∈ T
        · have hm' : ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T := ⟨hi', hm⟩
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr hm') hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd hm' hn]; omega
        · have hnot : ¬ (lam.frobeniusArm i = lam.frobeniusLeg i ∨
              ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T) :=
            fun hc ↦ hc.elim heq fun ⟨_, h'⟩ ↦ hm h'
          have hm' : ¬ ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T := fun ⟨_, h'⟩ ↦ hm h'
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hm']; omega
    have hs := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one] at hs ⊢; omega
  · ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, harm i hi]
    dsimp [asymOneUpArm]; split_ifs with hc
    · refine ⟨fun ⟨hs, _⟩ ↦ ?_, fun hm ↦ ⟨hT hm, rfl⟩⟩
      exact (hc.resolve_left (ne_of_lt (mem_asymOneSetS.mp hs).1)).2
    · refine ⟨fun ⟨_, hval⟩ ↦ ?_, fun hm ↦ absurd (Or.inr ⟨hi, hm⟩) hc⟩
      have := (oneAsymInterlacing_iff.mp h).1 i hi; omega

/-- Characterization of existence of `ν ∈ ℙ_asym^1` with `lam ≺ ν` (`L1586–1591`). -/
theorem exists_oneAsym_interlacedBy_iff (lam : YoungDiagram) :
    (∃ ν ∈ kAsymPartitions 1, ν.InterlacedBy lam) ↔ OneAsymInterlacing lam := by
  refine ⟨?_, fun h ↦ ⟨asymOneUpOfSubset h ∅ (Finset.empty_subset _),
    (asymOneUpOfSubset_spec h (Finset.empty_subset _)).1,
    (asymOneUpOfSubset_spec h (Finset.empty_subset _)).2.1⟩⟩
  rintro ⟨ν, hν, hinter⟩; rw [mem_kAsymPartitions_one_iff] at hν
  obtain ⟨hd1, hd2⟩ := interlacedBy_durfee_bounds hinter
  have hd : ν.durfee = lam.durfee := by
    by_contra hne
    have := (interlacedBy_iff_frobenius_succ (by omega)).mp hinter
    have := hν lam.durfee (by omega); omega
  obtain ⟨harm, hleg⟩ := (interlacedBy_iff_frobenius_eq hd).mp hinter
  rw [oneAsymInterlacing_iff]
  refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
  · have := (harm i hi).1; have := (hleg i hi).2; have := hν i (hd ▸ hi); omega
  · have := (harm i (by omega)).2 hi1; have := (hleg (i + 1) hi1).1
    have := hν (i + 1) (hd ▸ hi1); omega

/-- Subset bijection `{ν ∈ ℙ_asym^1 // lam ≺ ν} ≃ Finset.powerset (asymOneSetS lam)` (`L1592`). -/
def asymOneUpEquivPowerset {lam : YoungDiagram} (h : OneAsymInterlacing lam) :
    {ν // ν ∈ kAsymPartitions 1 ∧ ν.InterlacedBy lam} ≃ ↥(asymOneSetS lam).powerset where
  toFun ν := ⟨Finset.univ.filter fun i : Fin lam.durfee ↦
      i ∈ asymOneSetS lam ∧ ν.1.frobeniusArm i.1 = lam.frobeniusLeg i.1,
    Finset.mem_powerset.mpr fun _ hi ↦ (Finset.mem_filter.mp hi).2.1⟩
  invFun T := ⟨asymOneUpOfSubset h T.1 (Finset.mem_powerset.mp T.2),
    (asymOneUpOfSubset_spec h (Finset.mem_powerset.mp T.2)).1,
    (asymOneUpOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.1⟩
  left_inv := by
    rintro ⟨ν, hν, hinter⟩; apply Subtype.ext; dsimp
    let T := Finset.univ.filter fun i : Fin lam.durfee ↦
      i ∈ asymOneSetS lam ∧ ν.frobeniusArm i.1 = lam.frobeniusLeg i.1
    have hT : T ⊆ asymOneSetS lam := fun _ hi ↦ (Finset.mem_filter.mp hi).2.1
    obtain ⟨hd1, hd2⟩ := interlacedBy_durfee_bounds hinter
    have hd : ν.durfee = lam.durfee := by
      by_contra hne
      have := (interlacedBy_iff_frobenius_succ (by omega)).mp hinter
      have := mem_kAsymPartitions_one_iff.mp hν lam.durfee (by omega); omega
    obtain ⟨harm, hleg⟩ := (interlacedBy_iff_frobenius_eq hd).mp hinter
    have hc_eq : ∀ i < lam.durfee, ν.frobeniusArm i = asymOneUpArm lam T i := fun i hi ↦ by
      have ha := harm i hi; have hl := hleg i hi
      have hk := mem_kAsymPartitions_one_iff.mp hν i (hd ▸ hi)
      dsimp [asymOneUpArm]; split_ifs with hc
      · rcases hc with heq | ⟨_, hm⟩
        · omega
        · exact (Finset.mem_filter.mp hm).2.2
      · push Not at hc; rcases eq_or_ne (ν.frobeniusArm i) (lam.frobeniusLeg i) with hval | hne
        · exfalso; refine hc.2 hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hval⟩)
          rw [mem_asymOneSetS]; dsimp only
          refine ⟨by omega, fun hp ↦ ?_⟩
          have hp2 := (harm (i - 1) (by omega)).2 (by omega)
          rw [Nat.sub_add_cancel hp] at hp2; omega
        · omega
    exact (eq_ofFrobeniusRange hd (asymOneUpArm_strictAnti h hT)
      (fun _ ha _ hb hab ↦ Nat.add_lt_add_right (asymOneUpArm_strictAnti h hT ha hb hab) 1)
      hc_eq fun i hi ↦ by rw [mem_kAsymPartitions_one_iff.mp hν i (hd ▸ hi), hc_eq i hi]).symm
  right_inv T := Subtype.ext (asymOneUpOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.2.2

/-- Card formula for upward horizontal strips above `lam` in `ℙ_asym^1`. -/
theorem card_asymOneUp_eq {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    (ν : {ν // ν ∈ kAsymPartitions 1 ∧ ν.InterlacedBy lam}) :
    ν.1.card = lam.card + asymOneBaseOffset lam + 2 * (asymOneUpEquivPowerset h ν).1.card := by
  let T := asymOneUpEquivPowerset h ν
  have hν : ν.1 = ((asymOneUpEquivPowerset h).symm T).1 :=
    congrArg Subtype.val ((asymOneUpEquivPowerset h).symm_apply_apply ν).symm
  rw [hν]; exact (asymOneUpOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.2.1

private def asymOneDownShifted (lam : YoungDiagram) (T : Finset (Fin lam.durfee)) (i : ℕ) : ℕ :=
  if lam.frobeniusArm i = lam.frobeniusLeg i ∨ ∃ hi : i < lam.durfee, ⟨i, hi⟩ ∈ T then
    lam.frobeniusArm i else lam.frobeniusArm i + 1

private theorem asymOneDownShifted_bounds {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymOneSetR lam) :
    (∀ i < lam.durfee, lam.frobeniusArm i ≤ asymOneDownShifted lam T i ∧
      asymOneDownShifted lam T i ≤ lam.frobeniusArm i + 1 ∧
      asymOneDownShifted lam T i ≤ lam.frobeniusLeg i) ∧
    (∀ i, i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) + 1 ≤ asymOneDownShifted lam T i) := by
  rw [oneAsymInterlacing_iff] at h
  refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
  · have := h.1 i hi; dsimp [asymOneDownShifted]; split_ifs <;> omega
  · have := h.2 i hi1; dsimp [asymOneDownShifted]; split_ifs with hc
    · rcases hc with heq | ⟨_, hm⟩
      · have := YoungDiagram.frobeniusLeg_lt_frobeniusLeg (Nat.lt_add_one i) hi1; omega
      · have hr := (mem_asymOneSetR.mp (hT hm)).2 hi1; dsimp at hr; omega
    · omega

private theorem asymOneDownShifted_strictAnti {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymOneSetR lam) :
    StrictAntiOn (asymOneDownShifted lam T) (Set.Iio lam.durfee) :=
  strictAntiOn_Iio_of_lt_succ fun i hi1 ↦ by
    have := (asymOneDownShifted_bounds h hT).1 (i + 1) hi1
    have := (asymOneDownShifted_bounds h hT).2 i hi1; omega

private def asymOneDownDurfee (lam : YoungDiagram) (T : Finset (Fin lam.durfee)) : ℕ :=
  if 0 < lam.durfee ∧ asymOneDownShifted lam T (lam.durfee - 1) = 0 then lam.durfee - 1
  else lam.durfee

private theorem asymOneDownShifted_pos {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymOneSetR lam)
    {i : ℕ} (hi : i < asymOneDownDurfee lam T) : 1 ≤ asymOneDownShifted lam T i := by
  have hanti := asymOneDownShifted_strictAnti h hT
  dsimp [asymOneDownDurfee] at hi; split_ifs at hi with h0
  · have := hanti (by omega : i < lam.durfee) (by omega : lam.durfee - 1 < lam.durfee) (by omega)
    omega
  · by_cases hil : i = lam.durfee - 1
    · subst hil; push Not at h0; have := h0 (by omega); omega
    · have := hanti hi (by omega : lam.durfee - 1 < lam.durfee) (by omega); omega

private theorem asymOneDownShifted_sub_strictAnti {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymOneSetR lam) :
    StrictAntiOn (fun i ↦ asymOneDownShifted lam T i - 1) (Set.Iio (asymOneDownDurfee lam T)) := by
  have hm_le : asymOneDownDurfee lam T ≤ lam.durfee := by
    dsimp [asymOneDownDurfee]; split_ifs <;> omega
  intro a ha b hb hab; dsimp only
  have := asymOneDownShifted_strictAnti h hT (ha.trans_le hm_le) (hb.trans_le hm_le) hab
  have := asymOneDownShifted_pos h hT ha; have := asymOneDownShifted_pos h hT hb; omega

private def asymOneDownOfSubset {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    (T : Finset (Fin lam.durfee)) (hT : T ⊆ asymOneSetR lam) : YoungDiagram :=
  ofFrobeniusRange (asymOneDownDurfee lam T) (fun i ↦ asymOneDownShifted lam T i - 1)
    (asymOneDownShifted lam T) (asymOneDownShifted_sub_strictAnti h hT)
    ((asymOneDownShifted_strictAnti h hT).mono
      (Set.Iio_subset_Iio (by dsimp [asymOneDownDurfee]; split_ifs <;> omega)))

private theorem asymOneDownOfSubset_spec {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    {T : Finset (Fin lam.durfee)} (hT : T ⊆ asymOneSetR lam) :
    asymOneDownOfSubset h T hT ∈ kAsymPartitions 1 ∧
      lam.IsVerticalStrip (asymOneDownOfSubset h T hT) ∧
      (asymOneDownOfSubset h T hT).card + (asymOneBaseOffset lam + 2 * T.card) = lam.card ∧
      (Finset.univ.filter fun i : Fin lam.durfee ↦
        i ∈ asymOneSetR lam ∧
          (i.1 < (asymOneDownOfSubset h T hT).durfee →
            (asymOneDownOfSubset h T hT).frobeniusLeg i.1 = lam.frobeniusArm i.1)) = T := by
  set μ := asymOneDownOfSubset h T hT; set m := asymOneDownDurfee lam T
  have hm_le : m ≤ lam.durfee := by dsimp [m, asymOneDownDurfee]; split_ifs <;> omega
  have hd : μ.durfee = m := durfee_ofFrobeniusRange m _ _ _ _
  have harm : ∀ i < m, μ.frobeniusArm i = asymOneDownShifted lam T i - 1 :=
    fun _ hi ↦ frobeniusArm_ofFrobeniusRange m _ _ _ _ hi
  have hleg : ∀ i < m, μ.frobeniusLeg i = asymOneDownShifted lam T i :=
    fun _ hi ↦ frobeniusLeg_ofFrobeniusRange m _ _ _ _ hi
  obtain ⟨hb1, hb2⟩ := asymOneDownShifted_bounds h hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_kAsymPartitions_one_iff]; intro i hi
    have hi' : i < m := hd ▸ hi; have := asymOneDownShifted_pos h hT hi'
    rw [harm i hi', hleg i hi']; omega
  · rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose]
    by_cases h0 : 0 < lam.durfee ∧ asymOneDownShifted lam T (lam.durfee - 1) = 0
    · have hm_eq : m = lam.durfee - 1 := by
        dsimp [m, asymOneDownDurfee]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn
      rw [interlacedBy_iff_frobenius_succ (by simp [hd, hm_eq]; omega)]
      simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusLeg_transpose,
        YoungDiagram.frobeniusArm_transpose, hd]
      refine ⟨by have := (hb1 (lam.durfee - 1) (by omega)).1; rw [hm_eq]; omega,
        fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hleg i hi]
        have := (hb1 i (hi.trans_le hm_le)).2.2; have := hb2 i (by omega); omega
      · rw [harm j hj]
        have := asymOneDownShifted_pos h hT hj; have := hb1 j (hj.trans_le hm_le); omega
    · have hm_eq : m = lam.durfee := by
        dsimp [m, asymOneDownDurfee]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h0
      rw [interlacedBy_iff_frobenius_eq (by simp [hd, hm_eq])]
      simp only [YoungDiagram.durfee_transpose, YoungDiagram.frobeniusLeg_transpose,
        YoungDiagram.frobeniusArm_transpose, hd, hm_eq]
      refine ⟨fun i hi ↦ ⟨hleg i (hm_eq ▸ hi) ▸ (hb1 i hi).2.2,
          fun hi1 ↦ hleg i (hm_eq ▸ hi) ▸ hb2 i hi1⟩, fun j hj ↦ ?_⟩
      rw [harm j (hm_eq ▸ hj)]
      have := asymOneDownShifted_pos h hT (hm_eq ▸ hj); have := hb1 j hj; omega
  · have hμ_card : μ.card = ∑ i ∈ Finset.range lam.durfee, 2 * asymOneDownShifted lam T i := by
      have hc0 := card_ofFrobeniusRange m (fun i ↦ asymOneDownShifted lam T i - 1)
        (asymOneDownShifted lam T) (asymOneDownShifted_sub_strictAnti h hT)
        ((asymOneDownShifted_strictAnti h hT).mono (Set.Iio_subset_Iio hm_le))
      change μ.card = m + (∑ i ∈ Finset.range m, (asymOneDownShifted lam T i - 1)) +
        ∑ i ∈ Finset.range m, asymOneDownShifted lam T i at hc0
      have hs := Finset.sum_congr rfl fun i (hi : i ∈ Finset.range m) ↦ show 1 +
          (asymOneDownShifted lam T i - 1) + asymOneDownShifted lam T i =
          2 * asymOneDownShifted lam T i by
        have := asymOneDownShifted_pos h hT (Finset.mem_range.mp hi); omega
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one] at hs
      have hc1 : μ.card = ∑ i ∈ Finset.range m, 2 * asymOneDownShifted lam T i := by omega
      rw [hc1]; by_cases h0 : 0 < lam.durfee ∧ asymOneDownShifted lam T (lam.durfee - 1) = 0
      · have hm_eq : m = lam.durfee - 1 := by
          dsimp [m, asymOneDownDurfee]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn
        rw [show lam.durfee = m + 1 by omega, Finset.sum_range_succ, hm_eq, h0.2]; omega
      · have hm_eq : m = lam.durfee := by
          dsimp [m, asymOneDownDurfee]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h0
        rw [hm_eq]
    rw [hμ_card, YoungDiagram.card_eq_durfee_add_sum_frobenius lam, Finset.sum_add_distrib,
      asymOneBaseOffset_def, two_mul_card_finset_fin T]
    have hpt : ∀ i ∈ Finset.range lam.durfee,
        2 * asymOneDownShifted lam T i +
          (if lam.frobeniusArm i = lam.frobeniusLeg i then 1
            else lam.frobeniusLeg i - lam.frobeniusArm i - 1) +
          (if ∃ hi : i < lam.durfee, ⟨i, hi⟩ ∈ T then 2 else 0) =
          1 + (lam.frobeniusArm i + lam.frobeniusLeg i) := fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi; have hle := (oneAsymInterlacing_iff.mp h).1 i hi'
      dsimp [asymOneDownShifted]
      by_cases heq : lam.frobeniusArm i = lam.frobeniusLeg i
      · have hnotT : ¬ ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T := by
          rintro ⟨_, hm⟩; exact (ne_of_lt (mem_asymOneSetR.mp (hT hm)).1) heq
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl heq) hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd heq hn,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hnotT]; omega
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc heq]
        by_cases hm : (⟨i, hi'⟩ : Finset.range lam.durfee |> fun _ ↦ Fin lam.durfee) ∈ T
        · have hm' : ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T := ⟨hi', hm⟩
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr hm') hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd hm' hn]; omega
        · have hnot : ¬ (lam.frobeniusArm i = lam.frobeniusLeg i ∨
              ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T) :=
            fun hc ↦ hc.elim heq fun ⟨_, h'⟩ ↦ hm h'
          have hm' : ¬ ∃ hi' : i < lam.durfee, ⟨i, hi'⟩ ∈ T := fun ⟨_, h'⟩ ↦ hm h'
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hm']; omega
    have hs := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one] at hs ⊢; omega
  · ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd]
    refine ⟨fun ⟨hr, hval⟩ ↦ ?_, fun hm ↦ ⟨hT hm, fun him ↦ by
      rw [hleg i him]; dsimp [asymOneDownShifted]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Or.inr ⟨hi, hm⟩) hnot⟩⟩
    have hlt := (mem_asymOneSetR.mp hr).1
    by_cases him : i < m
    · have hv := hval him; rw [hleg i him] at hv
      dsimp [asymOneDownShifted] at hv; split_ifs at hv with hc
      · exact (hc.resolve_left (ne_of_lt hlt)).2
      · omega
    · have h0 : 0 < lam.durfee ∧ asymOneDownShifted lam T (lam.durfee - 1) = 0 := by
        by_contra hn
        have hm_eq : m = lam.durfee := by
          dsimp [m, asymOneDownDurfee]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hn
        omega
      have hm_eq : m = lam.durfee - 1 := by
        dsimp [m, asymOneDownDurfee]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn
      have hil : i = lam.durfee - 1 := by omega
      subst hil; have hsh := h0.2; dsimp [asymOneDownShifted] at hsh
      split_ifs at hsh with hc; exact (hc.resolve_left (ne_of_lt hlt)).2

/-- Characterization of existence of `μ ∈ ℙ_asym^1` with `μ ≺' lam` (`L1597–1601`). -/
theorem exists_oneAsym_isVerticalStrip_iff (lam : YoungDiagram) :
    (∃ μ ∈ kAsymPartitions 1, lam.IsVerticalStrip μ) ↔ OneAsymInterlacing lam := by
  refine ⟨?_, fun h ↦ ⟨asymOneDownOfSubset h ∅ (Finset.empty_subset _),
    (asymOneDownOfSubset_spec h (Finset.empty_subset _)).1,
    (asymOneDownOfSubset_spec h (Finset.empty_subset _)).2.1⟩⟩
  rintro ⟨μ, hμ, hvert⟩; rw [mem_kAsymPartitions_one_iff] at hμ
  obtain ⟨hd1, hd2, hsucc, hrow⟩ := isVerticalStrip_frobenius_bounds hvert
  rw [oneAsymInterlacing_iff]; refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
  · by_cases him : i < μ.durfee
    · have := hrow i him; have := hμ i him; omega
    · have := hsucc (by omega); have : i = μ.durfee := by omega
      subst this; omega
  · have := (hrow i (by omega)).2.1 hi1; have := (hrow i (by omega)).2.2
    have := hμ i (by omega); omega

/-- Subset bijection `{μ ∈ ℙ_asym^1 // μ ≺' lam} ≃ Finset.powerset (asymOneSetR lam)` (`L1601`). -/
def asymOneDownEquivPowerset {lam : YoungDiagram} (h : OneAsymInterlacing lam) :
    {μ // μ ∈ kAsymPartitions 1 ∧ lam.IsVerticalStrip μ} ≃ ↥(asymOneSetR lam).powerset where
  toFun μ := ⟨Finset.univ.filter fun i : Fin lam.durfee ↦
      i ∈ asymOneSetR lam ∧ (i.1 < μ.1.durfee → μ.1.frobeniusLeg i.1 = lam.frobeniusArm i.1),
    Finset.mem_powerset.mpr fun _ hi ↦ (Finset.mem_filter.mp hi).2.1⟩
  invFun T := ⟨asymOneDownOfSubset h T.1 (Finset.mem_powerset.mp T.2),
    (asymOneDownOfSubset_spec h (Finset.mem_powerset.mp T.2)).1,
    (asymOneDownOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.1⟩
  left_inv := by
    rintro ⟨μ, hμ, hvert⟩; apply Subtype.ext; dsimp
    set T := Finset.univ.filter fun i : Fin lam.durfee ↦
      i ∈ asymOneSetR lam ∧ (i.1 < μ.durfee → μ.frobeniusLeg i.1 = lam.frobeniusArm i.1)
    have hT : T ⊆ asymOneSetR lam := fun _ hi ↦ (Finset.mem_filter.mp hi).2.1
    obtain ⟨hd1, hd2, hsucc, hrow⟩ := isVerticalStrip_frobenius_bounds hvert
    have hleg_eq : ∀ i < μ.durfee, μ.frobeniusLeg i = asymOneDownShifted lam T i := fun i him ↦ by
      have hk := mem_kAsymPartitions_one_iff.mp hμ i him; have hb := hrow i him
      dsimp [asymOneDownShifted]; split_ifs with hc
      · rcases hc with heq | ⟨_, hm⟩
        · omega
        · exact (Finset.mem_filter.mp hm).2.2 him
      · push Not at hc; rcases eq_or_ne (μ.frobeniusLeg i) (lam.frobeniusArm i) with hval | hne
        · exfalso
          refine hc.2 (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun _ ↦ hval⟩)
          rw [mem_asymOneSetR]; exact ⟨by dsimp; omega, fun hi1 ↦ by
            have := hb.2.1 hi1; exact by dsimp; omega⟩
        · omega
    have hd_eq : μ.durfee = asymOneDownDurfee lam T := by
      dsimp [asymOneDownDurfee]; split_ifs with h0
      · by_contra hne; have him : lam.durfee - 1 < μ.durfee := by omega
        have := hleg_eq (lam.durfee - 1) him
        have := mem_kAsymPartitions_one_iff.mp hμ (lam.durfee - 1) him; omega
      · by_cases hdeq : lam.durfee = μ.durfee
        · exact hdeq.symm
        · exfalso; have h0' := hsucc (by omega)
          have hp : 0 < lam.durfee := by omega
          have hsh0 : asymOneDownShifted lam T (lam.durfee - 1) = 0 := by
            dsimp [asymOneDownShifted]; rw [show lam.durfee - 1 = μ.durfee by omega]
            split_ifs with hc
            · exact h0'
            · exfalso; refine hc (Or.inr ⟨by omega, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, mem_asymOneSetR.mpr ⟨by
                  have := (oneAsymInterlacing_iff.mp h).1 μ.durfee (by omega); dsimp; omega,
                  fun hi1 ↦ by dsimp at hi1; omega⟩, fun hlt ↦ absurd hlt (lt_irrefl _)⟩⟩)
          exact h0 ⟨hp, hsh0⟩
    exact (eq_ofFrobeniusRange hd_eq (asymOneDownShifted_sub_strictAnti h hT)
      ((asymOneDownShifted_strictAnti h hT).mono
        (Set.Iio_subset_Iio (by dsimp [asymOneDownDurfee]; split_ifs <;> omega)))
      (fun i hi ↦ by
        have him : i < μ.durfee := hd_eq ▸ hi
        have hk := mem_kAsymPartitions_one_iff.mp hμ i him; have := hleg_eq i him; omega)
      (fun i hi ↦ hleg_eq i (hd_eq ▸ hi))).symm
  right_inv T := Subtype.ext (asymOneDownOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.2.2


/-- Card formula for downward vertical strips below `lam` in `ℙ_asym^1`. -/
theorem card_asymOneDown_eq {lam : YoungDiagram} (h : OneAsymInterlacing lam)
    (μ : {μ // μ ∈ kAsymPartitions 1 ∧ lam.IsVerticalStrip μ}) :
    μ.1.card + (asymOneBaseOffset lam + 2 * (asymOneDownEquivPowerset h μ).1.card) = lam.card := by
  let T := asymOneDownEquivPowerset h μ
  have hμ : μ.1 = ((asymOneDownEquivPowerset h).symm T).1 :=
    congrArg Subtype.val ((asymOneDownEquivPowerset h).symm_apply_apply μ).symm
  rw [hμ]; exact (asymOneDownOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.2.1

/-- Explicit boundary projection bijection `F^{row*}_{ℙ^1_asym, lam, k} :
𝒟^*_{ℙ^1_asym}(lam, k) ≃ 𝒰_{ℙ^1_asym}(lam, k)` (`L1624–1626`). -/
noncomputable def asymOneRowStarBij (lam : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ projDualDownSet (kAsymPartitions 1) lam k} ≃
      {ν // ν ∈ projUpSet (kAsymPartitions 1) lam k} := by
  classical
  by_cases h : OneAsymInterlacing lam
  · have hcard := card_asymOneSetS_eq_card_asymOneSetR h
    exact fiberEquivEq (lamCard := lam.card)
      ((asymOneDownEquivPowerset h).trans (powersetFinEquiv (asymOneSetR lam) rfl).symm)
      ((powersetFinEquiv (asymOneSetS lam) hcard).trans (asymOneUpEquivPowerset h).symm)
      (fun _ ↦ by rw [mem_projDualDownSet]; tauto) (fun _ ↦ by rw [mem_projUpSet]; tauto)
      (fun x ↦ by rw [Equiv.trans_apply, card_powersetFinEquiv_symm]; exact card_asymOneDown_eq h x)
      (fun I ↦ by
        rw [Equiv.trans_apply]
        have hc := card_asymOneUp_eq h
          ((asymOneUpEquivPowerset h).symm (powersetFinEquiv (asymOneSetS lam) hcard I))
        rw [(asymOneUpEquivPowerset h).apply_symm_apply, card_powersetFinEquiv] at hc; exact hc)
  · exact emptyFinsetEquiv
      (Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
        h ((exists_oneAsym_isVerticalStrip_iff lam).mp
        ⟨μ, (mem_projDualDownSet.mp hμ).1, (mem_projDualDownSet.mp hμ).2.1⟩))
      (Finset.eq_empty_iff_forall_notMem.mpr fun ν hν ↦ h ((exists_oneAsym_interlacedBy_iff lam).mp
        ⟨ν, (mem_projUpSet.mp hν).1, (mem_projUpSet.mp hν).2.1⟩))

/-- Repaired cardinality projection identity for `ℙ_asym^1` (`L1399` left, with dual `𝒟^*`). -/
theorem card_projUpSet_oneAsym_eq (lam : YoungDiagram) (k : ℕ) :
    (projUpSet (kAsymPartitions 1) lam k).card =
      (projDualDownSet (kAsymPartitions 1) lam k).card := by
  classical
  simpa [Fintype.card_coe] using Fintype.card_congr (asymOneRowStarBij lam k).symm


/-- Local triangular dual growth rules for `ℙ_asym^1` with boundary index set `{k}`. -/
noncomputable def oneAsymTriangularRules (Fstar : LocalDualGrowthRules) :
    LocalTriangularDualGrowthRules (kAsymPartitions 1) zeroDiagIndexSet where
  toLocalDualGrowthRules := Fstar
  index_subset := zeroDiagIndexSet_subset_range
  projRule lam k := (Equiv.subtypeEquivRight fun _ ↦ by simp).trans (asymOneRowStarBij lam k)

@[simp] theorem oneAsymTriangularRules_toLocalDualGrowthRules (Fstar : LocalDualGrowthRules) :
    (oneAsymTriangularRules Fstar).toLocalDualGrowthRules = Fstar := by rfl
end Papers.arxiv_2404_04014
