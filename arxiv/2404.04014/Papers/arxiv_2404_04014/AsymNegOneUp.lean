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
# Upward Strip Bijection for `(-1)`-Asymmetric Partitions (`ℙ_asym^{-1}`)

Formalization of the Frobenius zigzag characterization (`NegOneAsymInterlacing`), free-choice
index sets (`asymNegOneSetS`, `asymNegOneSetR`), base offset, zigzag cardinality equality
`card_asymNegOneSetS_eq_succ`, and the upward horizontal-strip bijection `asymNegOneUpEquivPowerset`
for `(-1)`-asymmetric partitions (`ℙ_asym^{-1}`, §3.1.5) in Florian Schreier-Aigner, *Growth
diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`). All declarations in this module rely
only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014
/-! ### Family 5: `(-1)`-Asymmetric Partitions (`ℙ_asym^{-1}`) — Upward Bijection -/

/-- Frobenius interlacing condition `b_0+2 ≥ a_0 ≥ b_1+2 ≥ ⋯ ≥ b_{l-1}+2 ≥ a_{l-1}`
for `ℙ_asym^{-1}`. -/
def NegOneAsymInterlacing (lam : YoungDiagram) : Prop :=
  (∀ i < lam.durfee, lam.frobeniusArm i ≤ lam.frobeniusLeg i + 2) ∧
    (∀ i, i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) + 2 ≤ lam.frobeniusArm i)
theorem negOneAsymInterlacing_def (lam : YoungDiagram) :
    NegOneAsymInterlacing lam = ((∀ i < lam.durfee, lam.frobeniusArm i ≤ lam.frobeniusLeg i + 2) ∧
      (∀ i, i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) + 2 ≤ lam.frobeniusArm i)) := by rfl
@[simp, grind =] theorem negOneAsymInterlacing_iff {lam : YoungDiagram} :
    NegOneAsymInterlacing lam ↔ (∀ i < lam.durfee, lam.frobeniusArm i ≤ lam.frobeniusLeg i + 2) ∧
      (∀ i, i + 1 < lam.durfee → lam.frobeniusLeg (i + 1) + 2 ≤ lam.frobeniusArm i) := by rfl

/-- Free-choice index set `S^{-1}_lam ⊆ Fin (l + 1)` (`L1688`). -/
def asymNegOneSetS (lam : YoungDiagram) : Finset (Fin (lam.durfee + 1)) :=
  Finset.univ.filter fun i ↦
    if i.1 < lam.durfee then
      lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 + 2 ∧
        ∀ _ : 0 < i.1, lam.frobeniusLeg i.1 + 2 < lam.frobeniusArm (i.1 - 1)
    else lam.durfee = 0 ∨ 2 ≤ lam.frobeniusArm (lam.durfee - 1)
theorem asymNegOneSetS_def (lam : YoungDiagram) : asymNegOneSetS lam =
    Finset.univ.filter fun i ↦
      if i.1 < lam.durfee then
        lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 + 2 ∧
          ∀ _ : 0 < i.1, lam.frobeniusLeg i.1 + 2 < lam.frobeniusArm (i.1 - 1)
      else lam.durfee = 0 ∨ 2 ≤ lam.frobeniusArm (lam.durfee - 1) := by rfl
@[simp, grind =] theorem mem_asymNegOneSetS {lam : YoungDiagram} {i : Fin (lam.durfee + 1)} :
    i ∈ asymNegOneSetS lam ↔
      if i.1 < lam.durfee then
        lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 + 2 ∧
          ∀ _ : 0 < i.1, lam.frobeniusLeg i.1 + 2 < lam.frobeniusArm (i.1 - 1)
      else lam.durfee = 0 ∨ 2 ≤ lam.frobeniusArm (lam.durfee - 1) := by
  rw [asymNegOneSetS_def, Finset.mem_filter]; simp

/-- Free-choice index set `R^{-1}_lam ⊆ Fin l` (`L1694`). -/
def asymNegOneSetR (lam : YoungDiagram) : Finset (Fin lam.durfee) :=
  Finset.univ.filter fun i ↦
    lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 + 2 ∧
      if i.1 + 1 < lam.durfee then lam.frobeniusLeg (i.1 + 1) + 2 < lam.frobeniusArm i.1
      else 1 < lam.frobeniusArm i.1
theorem asymNegOneSetR_def (lam : YoungDiagram) : asymNegOneSetR lam =
    Finset.univ.filter fun i ↦
      lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 + 2 ∧
        if i.1 + 1 < lam.durfee then lam.frobeniusLeg (i.1 + 1) + 2 < lam.frobeniusArm i.1
        else 1 < lam.frobeniusArm i.1 := by rfl
@[simp, grind =] theorem mem_asymNegOneSetR {lam : YoungDiagram} {i : Fin lam.durfee} :
    i ∈ asymNegOneSetR lam ↔
      lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 + 2 ∧
        if i.1 + 1 < lam.durfee then lam.frobeniusLeg (i.1 + 1) + 2 < lam.frobeniusArm i.1
        else 1 < lam.frobeniusArm i.1 := by
  rw [asymNegOneSetR_def, Finset.mem_filter]; simp

/-- Minimum strip-size offset `|ν_0 / lam|` (`L1698–1699`) for `ℙ_asym^{-1}`. -/
def asymNegOneBaseOffset (lam : YoungDiagram) : ℕ :=
  ∑ i ∈ Finset.range lam.durfee,
    if lam.frobeniusArm i = lam.frobeniusLeg i + 2 then 1
    else lam.frobeniusLeg i + 1 - lam.frobeniusArm i
theorem asymNegOneBaseOffset_def (lam : YoungDiagram) :
    asymNegOneBaseOffset lam = ∑ i ∈ Finset.range lam.durfee,
      if lam.frobeniusArm i = lam.frobeniusLeg i + 2 then 1
      else lam.frobeniusLeg i + 1 - lam.frobeniusArm i := by rfl

/-- **Zigzag cardinality theorem** (`|S^{-1}_lam| = |R^{-1}_lam| + 1`) under
`NegOneAsymInterlacing lam`. -/
theorem card_asymNegOneSetS_eq_succ {lam : YoungDiagram} (h : NegOneAsymInterlacing lam) :
    (asymNegOneSetS lam).card = (asymNegOneSetR lam).card + 1 := by
  rw [negOneAsymInterlacing_iff] at h
  rcases Nat.eq_zero_or_pos lam.durfee with hd0 | hpos
  · have hs : asymNegOneSetS lam = Finset.univ := by
      ext i; simp only [mem_asymNegOneSetS, Finset.mem_univ, iff_true]
      split_ifs with h1 <;> [omega; exact Or.inl hd0]
    have hr : asymNegOneSetR lam = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i _ ↦ by
      have := i.2; omega
    rw [hs, hr, Finset.card_univ, Fintype.card_fin, hd0, Finset.card_empty]
  · let S0 : Finset (Fin lam.durfee) := Finset.univ.filter fun i ↦
      lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 + 2 ∧
        ∀ _ : 0 < i.1, lam.frobeniusLeg i.1 + 2 < lam.frobeniusArm (i.1 - 1)
    let R0 : Finset (Fin lam.durfee) := Finset.univ.filter fun i ↦
      lam.frobeniusArm i.1 < lam.frobeniusLeg i.1 + 2 ∧
        ∀ _ : i.1 + 1 < lam.durfee, lam.frobeniusLeg (i.1 + 1) + 2 < lam.frobeniusArm i.1
    have hzig : S0.card = R0.card :=
      zigzag_card_eq lam.strictAntiOn_frobeniusArm lam.strictAntiOn_frobeniusLeg h.1 h.2
    let last : Fin lam.durfee := ⟨lam.durfee - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hlast_not_in_S0_or_R0 :
        (2 ≤ lam.frobeniusArm (lam.durfee - 1) ∧
          asymNegOneSetS lam = insert (Fin.last lam.durfee) (S0.map (Fin.castSuccEmb)) ∧
          asymNegOneSetR lam = R0) ∨
        (lam.frobeniusArm (lam.durfee - 1) ≤ 1 ∧
          asymNegOneSetS lam = S0.map (Fin.castSuccEmb) ∧
          asymNegOneSetR lam = R0.erase last ∧ last ∈ R0) := by
      have hS_sub : (asymNegOneSetS lam).filter (fun i : Fin (lam.durfee + 1) ↦ i.1 < lam.durfee) =
          S0.map Fin.castSuccEmb := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_filter, mem_asymNegOneSetS, Finset.mem_map, Fin.castSuccEmb_apply,
          S0, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hc, hlt⟩ ↦ ⟨⟨i, hlt⟩, by simpa [hlt] using hc, rfl⟩, ?_⟩
        rintro ⟨⟨j, hj⟩, hc, heq⟩
        have hij : j = i := congrArg Fin.val heq
        subst hij; exact ⟨by simpa [hj] using hc, hj⟩
      have hS_split : asymNegOneSetS lam =
          (if 2 ≤ lam.frobeniusArm (lam.durfee - 1) then {Fin.last lam.durfee} else ∅) ∪
            S0.map Fin.castSuccEmb := by
        rw [← hS_sub]; ext ⟨i, hi⟩
        rw [Finset.mem_union, Finset.mem_filter, mem_asymNegOneSetS]
        by_cases hlt : i < lam.durfee
        · have hne : (⟨i, hi⟩ : Fin (lam.durfee + 1)) ≠ Fin.last lam.durfee := by
            simp [Fin.ext_iff]; omega
          have hsub : ¬ (⟨i, hi⟩ ∈ if 2 ≤ lam.frobeniusArm (lam.durfee - 1) then
              ({Fin.last lam.durfee} : Finset (Fin (lam.durfee + 1))) else ∅) := by
            split_ifs <;> simp [hne]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn)]
          exact ⟨fun hs ↦ Or.inr ⟨hs, hlt⟩, fun h1 ↦ (h1.resolve_left hsub).1⟩
        · have heq : i = lam.durfee := by omega
          subst heq
          have hmem : (⟨lam.durfee, hi⟩ : Fin (lam.durfee + 1)) = Fin.last lam.durfee := rfl
          rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hlt), hmem]
          split_ifs with ha
          · simp only [Finset.mem_singleton, Fin.val_last, lt_irrefl, and_false, or_false]
            exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr ha⟩
          · simp only [Finset.notMem_empty, Fin.val_last, lt_irrefl, and_false, or_false]
            exact ⟨fun hc ↦ hc.elim (fun h0 ↦ absurd h0 (by omega)) ha, False.elim⟩
      by_cases ha : 2 ≤ lam.frobeniusArm (lam.durfee - 1)
      · left; refine ⟨ha, ?_, ?_⟩
        · rw [hS_split, ite_eq_left_iff.mpr fun hc ↦ absurd ha hc, Finset.singleton_union]
        · ext ⟨i, hi⟩; simp only [mem_asymNegOneSetR, R0, Finset.mem_filter, Finset.mem_univ,
            true_and]
          split_ifs with h1
          · exact ⟨fun ⟨ha', h2⟩ ↦ ⟨ha', fun _ ↦ h2⟩, fun ⟨ha', h2⟩ ↦ ⟨ha', h2 h1⟩⟩
          · have heq : i = lam.durfee - 1 := by omega
            subst heq
            exact ⟨fun ⟨ha', _⟩ ↦ ⟨ha', fun hlt ↦ absurd hlt h1⟩,
              fun ⟨ha', _⟩ ↦ ⟨ha', by omega⟩⟩
      · right; refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hS_split, ite_eq_right_iff.mpr fun hc ↦ absurd hc ha, Finset.empty_union]
        · ext ⟨i, hi⟩; simp only [Finset.mem_erase, mem_asymNegOneSetR, R0, Finset.mem_filter,
            Finset.mem_univ, true_and, last]
          split_ifs with h1
          · exact ⟨fun ⟨ha', h2⟩ ↦ ⟨by simp [Fin.ext_iff]; omega, ha', fun _ ↦ h2⟩,
              fun ⟨_, ha', h2⟩ ↦ ⟨ha', h2 h1⟩⟩
          · have heq : i = lam.durfee - 1 := by omega
            subst heq; simp [show ¬ 1 < lam.frobeniusArm (lam.durfee - 1) by omega]
        · simp only [R0, last, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by have := h.1 (lam.durfee - 1) (Nat.sub_lt hpos Nat.one_pos); omega,
            fun hlt ↦ by omega⟩
    rcases hlast_not_in_S0_or_R0 with ⟨_, hS, hR⟩ | ⟨_, hS, hR, hmem⟩
    · have hnot : Fin.last lam.durfee ∉ S0.map Fin.castSuccEmb := by
        simp [Finset.mem_map, Fin.ext_iff]; omega
      rw [hS, hR, Finset.card_insert_of_notMem hnot, Finset.card_map, hzig]
    · rw [hS, hR, Finset.card_map, Finset.card_erase_of_mem hmem, hzig]
      have hposR : 0 < R0.card := Finset.card_pos.mpr ⟨last, hmem⟩; omega

private def asymNegOneUpArm (lam : YoungDiagram) (T : Finset (Fin (lam.durfee + 1)))
    (i : ℕ) : ℕ :=
  if hi : i < lam.durfee then
    if lam.frobeniusArm i = lam.frobeniusLeg i + 2 ∨ ⟨i, by omega⟩ ∈ T then lam.frobeniusLeg i + 2
    else lam.frobeniusLeg i + 1
  else 1

private def asymNegOneUpDurfee (lam : YoungDiagram) (T : Finset (Fin (lam.durfee + 1))) : ℕ :=
  if Fin.last lam.durfee ∈ T then lam.durfee + 1 else lam.durfee

private theorem asymNegOneUpArm_bounds {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    {T : Finset (Fin (lam.durfee + 1))} (hT : T ⊆ asymNegOneSetS lam) :
    (∀ i < lam.durfee, lam.frobeniusArm i ≤ asymNegOneUpArm lam T i ∧
      lam.frobeniusLeg i + 1 ≤ asymNegOneUpArm lam T i ∧
      asymNegOneUpArm lam T i ≤ lam.frobeniusLeg i + 2) ∧
    (∀ i, i + 1 < lam.durfee → asymNegOneUpArm lam T (i + 1) + 1 ≤ lam.frobeniusArm i) ∧
    (Fin.last lam.durfee ∈ T → 0 < lam.durfee → 2 ≤ lam.frobeniusArm (lam.durfee - 1)) := by
  rw [negOneAsymInterlacing_iff] at h
  refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_, fun hm hpos ↦ ?_⟩
  · have h1 := h.1 i hi; simp only [asymNegOneUpArm, hi, ↓reduceDIte]
    split_ifs <;> omega
  · have h2 := h.2 i hi1; have h1 := h.1 (i + 1) hi1
    simp only [asymNegOneUpArm, hi1, ↓reduceDIte]
    split_ifs with hc
    · rcases hc with heq | hm
      · have hlt := YoungDiagram.frobeniusArm_lt_frobeniusArm (Nat.lt_add_one i) hi1; omega
      · have hs := (mem_asymNegOneSetS.mp (hT hm))
        simp only [show i + 1 < lam.durfee from hi1, ↓reduceIte] at hs
        have hp := hs.2 (Nat.succ_pos i); rw [Nat.add_sub_cancel] at hp; omega
    · push Not at hc; have hne := hc.1; omega
  · have hs := mem_asymNegOneSetS.mp (hT hm)
    simp only [Fin.val_last, lt_irrefl, ↓reduceIte] at hs
    exact hs.resolve_left (by omega)

private theorem asymNegOneUpArm_strictAnti {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    {T : Finset (Fin (lam.durfee + 1))} (hT : T ⊆ asymNegOneSetS lam) :
    StrictAntiOn (asymNegOneUpArm lam T) (Set.Iio (asymNegOneUpDurfee lam T)) :=
  strictAntiOn_Iio_of_lt_succ fun i hi1 ↦ by
    obtain ⟨hb1, hb2, hb3⟩ := asymNegOneUpArm_bounds h hT
    dsimp [asymNegOneUpDurfee] at hi1; split_ifs at hi1 with hlast
    · by_cases hi : i + 1 < lam.durfee
      · have := hb1 i (by omega); have := hb2 i hi; omega
      · have heq : i + 1 = lam.durfee := by omega
        have hpos : 0 < lam.durfee := by omega
        have hi0 : i = lam.durfee - 1 := by omega
        subst hi0
        have hval : asymNegOneUpArm lam T lam.durfee = 1 := by simp [asymNegOneUpArm]
        have := hb1 (lam.durfee - 1) (by omega)
        have := hb3 hlast hpos; rw [heq, hval]; omega
    · have := hb1 i (by omega); have := hb2 i hi1; omega

private theorem asymNegOneUpArm_pos {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    {T : Finset (Fin (lam.durfee + 1))} (hT : T ⊆ asymNegOneSetS lam)
    (i : ℕ) : 1 ≤ asymNegOneUpArm lam T i := by
  by_cases hid : i < lam.durfee
  · have := (asymNegOneUpArm_bounds h hT).1 i hid; omega
  · simp [asymNegOneUpArm, hid]

private theorem asymNegOneUpArm_sub_strictAnti {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    {T : Finset (Fin (lam.durfee + 1))} (hT : T ⊆ asymNegOneSetS lam) :
    StrictAntiOn (fun i ↦ asymNegOneUpArm lam T i - 1) (Set.Iio (asymNegOneUpDurfee lam T)) :=
  fun a ha b hb hab ↦ by
    dsimp only
    have h1 := asymNegOneUpArm_strictAnti h hT ha hb hab
    have h2 := asymNegOneUpArm_pos h hT a; have h3 := asymNegOneUpArm_pos h hT b; omega

private def asymNegOneUpOfSubset {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    (T : Finset (Fin (lam.durfee + 1))) (hT : T ⊆ asymNegOneSetS lam) : YoungDiagram :=
  ofFrobeniusRange (asymNegOneUpDurfee lam T) (asymNegOneUpArm lam T)
    (fun i ↦ asymNegOneUpArm lam T i - 1)
    (asymNegOneUpArm_strictAnti h hT) (asymNegOneUpArm_sub_strictAnti h hT)

private theorem asymNegOneUpOfSubset_spec {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    {T : Finset (Fin (lam.durfee + 1))} (hT : T ⊆ asymNegOneSetS lam) :
    asymNegOneUpOfSubset h T hT ∈ kAsymPartitions (-1) ∧
      (asymNegOneUpOfSubset h T hT).InterlacedBy lam ∧
      (asymNegOneUpOfSubset h T hT).card = lam.card + asymNegOneBaseOffset lam + 2 * T.card ∧
      (Finset.univ.filter fun i : Fin (lam.durfee + 1) ↦
        i ∈ asymNegOneSetS lam ∧
          if i.1 < lam.durfee then (asymNegOneUpOfSubset h T hT).frobeniusArm i.1 =
            lam.frobeniusLeg i.1 + 2
          else (asymNegOneUpOfSubset h T hT).durfee = lam.durfee + 1) = T := by
  set ν := asymNegOneUpOfSubset h T hT
  set m := asymNegOneUpDurfee lam T
  have hd : ν.durfee = m := durfee_ofFrobeniusRange m _ _ _ _
  have harm : ∀ i < m, ν.frobeniusArm i = asymNegOneUpArm lam T i :=
    fun _ hi ↦ frobeniusArm_ofFrobeniusRange m _ _ _ _ hi
  have hleg : ∀ i < m, ν.frobeniusLeg i = asymNegOneUpArm lam T i - 1 :=
    fun _ hi ↦ frobeniusLeg_ofFrobeniusRange m _ _ _ _ hi
  obtain ⟨hb1, hb2, hb3⟩ := asymNegOneUpArm_bounds h hT
  have hm_ge : lam.durfee ≤ m := by dsimp [m, asymNegOneUpDurfee]; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_kAsymPartitions_neg_one_iff]; intro i hi
    have him : i < m := hd ▸ hi
    have hp := asymNegOneUpArm_pos h hT i
    rw [harm i him, hleg i him]; omega
  · by_cases hlast : Fin.last lam.durfee ∈ T
    · have hm_eq : m = lam.durfee + 1 := by
        dsimp [m, asymNegOneUpDurfee]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hlast hn
      have hd_succ : ν.durfee = lam.durfee + 1 := hd.trans hm_eq
      rw [interlacedBy_iff_frobenius_succ hd_succ]
      refine ⟨?_, fun i hi ↦ ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
      · rw [hleg lam.durfee (by omega)]; simp [asymNegOneUpArm]
      · rw [harm i (by omega)]; exact (hb1 i hi).1
      · rw [harm (i + 1) (by omega)]
        by_cases hi1 : i + 1 < lam.durfee
        · exact hb2 i hi1
        · have hi0 : i = lam.durfee - 1 := by omega
          have hval : asymNegOneUpArm lam T (lam.durfee - 1 + 1) = 1 := by
            rw [Nat.sub_add_cancel (by omega : 0 < lam.durfee)]; simp [asymNegOneUpArm]
          have := hb3 hlast (by omega); rw [hi0, hval]; omega
      · rw [hleg j (by omega)]; have := hb1 j hj; omega
    · have hm_eq : m = lam.durfee := by
        dsimp [m, asymNegOneUpDurfee]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hlast
      have hd_eq : ν.durfee = lam.durfee := hd.trans hm_eq
      rw [interlacedBy_iff_frobenius_eq hd_eq]
      refine ⟨fun i hi ↦ ⟨?_, fun hi1 ↦ ?_⟩, fun j hj ↦ ?_⟩
      · rw [harm i (hm_eq ▸ hi)]; exact (hb1 i hi).1
      · rw [harm (i + 1) (hm_eq ▸ hi1)]; exact hb2 i hi1
      · rw [hleg j (hm_eq ▸ hj)]; have := hb1 j hj; omega
  · have hν_base : m + (∑ i ∈ Finset.range m, asymNegOneUpArm lam T i) +
        (∑ i ∈ Finset.range m, (asymNegOneUpArm lam T i - 1)) =
        (∑ i ∈ Finset.range lam.durfee, 2 * asymNegOneUpArm lam T i) +
          if Fin.last lam.durfee ∈ T then 2 else 0 := by
      have hc0 : ∑ i ∈ Finset.range m, (1 + asymNegOneUpArm lam T i +
          (asymNegOneUpArm lam T i - 1)) = ∑ i ∈ Finset.range m, 2 * asymNegOneUpArm lam T i :=
        Finset.sum_congr rfl fun i _ ↦ by have := asymNegOneUpArm_pos h hT i; omega
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one] at hc0
      by_cases hlast : Fin.last lam.durfee ∈ T
      · have hm_eq : m = lam.durfee + 1 := by
          dsimp [m, asymNegOneUpDurfee]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hlast hn
        have hval : asymNegOneUpArm lam T lam.durfee = 1 := by simp [asymNegOneUpArm]
        rw [hm_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          hval] at hc0
        rw [hm_eq, ite_eq_left_iff.mpr fun hn ↦ absurd hlast hn,
          Finset.sum_range_succ, Finset.sum_range_succ, hval]; omega
      · have hm_eq : m = lam.durfee := by
          dsimp [m, asymNegOneUpDurfee]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hlast
        rw [hm_eq] at hc0
        rw [hm_eq, ite_eq_right_iff.mpr fun hc ↦ absurd hc hlast]; omega
    have hcard : ν.card = m + (∑ i ∈ Finset.range m, asymNegOneUpArm lam T i) +
        ∑ i ∈ Finset.range m, (asymNegOneUpArm lam T i - 1) := card_ofFrobeniusRange m _ _ _ _
    rw [hcard, hν_base, YoungDiagram.card_eq_durfee_add_sum_frobenius lam, Finset.sum_add_distrib,
      asymNegOneBaseOffset_def, two_mul_card_finset_fin T, Finset.sum_range_succ]
    have hpt : ∀ i ∈ Finset.range lam.durfee,
        2 * asymNegOneUpArm lam T i =
          1 + (lam.frobeniusArm i + lam.frobeniusLeg i) +
            (if lam.frobeniusArm i = lam.frobeniusLeg i + 2 then 1
              else lam.frobeniusLeg i + 1 - lam.frobeniusArm i) +
            if ∃ hi : i < lam.durfee + 1, ⟨i, hi⟩ ∈ T then 2 else 0 := by
      intro i hi; rw [Finset.mem_range] at hi
      have hle := (negOneAsymInterlacing_iff.mp h).1 i hi
      simp only [asymNegOneUpArm, hi, ↓reduceDIte]
      by_cases heq : lam.frobeniusArm i = lam.frobeniusLeg i + 2
      · have hnotT : ¬ ∃ hi' : i < lam.durfee + 1, ⟨i, hi'⟩ ∈ T := by
          rintro ⟨_, hm⟩; have hs := mem_asymNegOneSetS.mp (hT hm)
          simp only [hi, ↓reduceIte] at hs; exact (ne_of_lt hs.1) heq
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl heq) hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd heq hn,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hnotT]; omega
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc heq]
        by_cases hm : (⟨i, by omega⟩ : Fin (lam.durfee + 1)) ∈ T
        · have hm' : ∃ hi' : i < lam.durfee + 1, ⟨i, hi'⟩ ∈ T := ⟨by omega, hm⟩
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr hm) hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd hm' hn]; omega
        · have hnot : ¬ (lam.frobeniusArm i = lam.frobeniusLeg i + 2 ∨
              (⟨i, by omega⟩ : Fin (lam.durfee + 1)) ∈ T) := fun hc ↦ hc.elim heq hm
          have hm' : ¬ ∃ hi' : i < lam.durfee + 1, ⟨i, hi'⟩ ∈ T := fun ⟨_, h'⟩ ↦ hm h'
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hm']; omega
    have hsum1 := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one] at hsum1
    have hlast_eq : (if ∃ hi : lam.durfee < lam.durfee + 1, ⟨lam.durfee, hi⟩ ∈ T then 2 else 0) =
        if Fin.last lam.durfee ∈ T then 2 else 0 := by
      by_cases hl : Fin.last lam.durfee ∈ T
      · have hm' : ∃ hi : lam.durfee < lam.durfee + 1, ⟨lam.durfee, hi⟩ ∈ T := ⟨by omega, hl⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hm' hn, ite_eq_left_iff.mpr fun hn ↦ absurd hl hn]
      · have hm' : ¬ ∃ hi : lam.durfee < lam.durfee + 1, ⟨lam.durfee, hi⟩ ∈ T :=
          fun ⟨_, h'⟩ ↦ hl h'
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hm',
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hl]
    omega
  · ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hid : i < lam.durfee
    · simp only [hid, ↓reduceIte]
      rw [harm i (hid.trans_le hm_ge)]
      refine ⟨fun ⟨hs, hval⟩ ↦ ?_, fun hm ↦ ⟨hT hm, ?_⟩⟩
      · have hs' := mem_asymNegOneSetS.mp hs
        simp only [hid, ↓reduceIte] at hs'
        simp only [asymNegOneUpArm, hid, ↓reduceDIte] at hval
        split_ifs at hval with hc
        · exact hc.resolve_left (ne_of_lt hs'.1)
        · omega
      · simp only [asymNegOneUpArm, hid, ↓reduceDIte]
        exact ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr hm) hn
    · have heq : i = lam.durfee := by omega
      subst heq
      simp only [lt_irrefl, ↓reduceIte, hd]
      dsimp [m, asymNegOneUpDurfee]
      split_ifs with hlast
      · exact ⟨fun _ ↦ hlast, fun hm ↦ ⟨hT hm, rfl⟩⟩
      · refine ⟨fun ⟨_, h⟩ ↦ absurd h (by omega), fun hm ↦ absurd hm hlast⟩

/-- Characterization of existence of `ν ∈ ℙ_asym^{-1}` with `lam ≺ ν` (`L1685`). -/
theorem exists_negOneAsym_interlacedBy_iff (lam : YoungDiagram) :
    (∃ ν ∈ kAsymPartitions (-1), ν.InterlacedBy lam) ↔ NegOneAsymInterlacing lam := by
  refine ⟨?_, fun h ↦ ⟨asymNegOneUpOfSubset h ∅ (Finset.empty_subset _),
    (asymNegOneUpOfSubset_spec h (Finset.empty_subset _)).1,
    (asymNegOneUpOfSubset_spec h (Finset.empty_subset _)).2.1⟩⟩
  rintro ⟨ν, hν, hinter⟩; rw [mem_kAsymPartitions_neg_one_iff] at hν
  obtain ⟨hd1, hd2⟩ := interlacedBy_durfee_bounds hinter
  rw [negOneAsymInterlacing_iff]
  by_cases hdeq : ν.durfee = lam.durfee
  · obtain ⟨harm, hleg⟩ := (interlacedBy_iff_frobenius_eq hdeq).mp hinter
    refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
    · have h1 := (harm i hi).1; have h2 := (hleg i hi).2; have h3 := hν i (hdeq ▸ hi); omega
    · have h1 := (harm i (by omega)).2 hi1; have h2 := (hleg (i + 1) hi1).1
      have h3 := hν (i + 1) (hdeq ▸ hi1); omega
  · have hsucc : ν.durfee = lam.durfee + 1 := by omega
    obtain ⟨_, harm, hleg⟩ := (interlacedBy_iff_frobenius_succ hsucc).mp hinter
    refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
    · have h1 := (harm i hi).1; have h2 := (hleg i hi).2; have h3 := hν i (by omega); omega
    · have h1 := (harm i (by omega)).2; have h2 := (hleg (i + 1) hi1).1
      have h3 := hν (i + 1) (by omega); omega

/-- Subset bijection `{ν ∈ ℙ_asym^{-1} // lam ≺ ν} ≃ Finset.powerset (asymNegOneSetS lam)`. -/
def asymNegOneUpEquivPowerset {lam : YoungDiagram} (h : NegOneAsymInterlacing lam) :
    {ν // ν ∈ kAsymPartitions (-1) ∧ ν.InterlacedBy lam} ≃ ↥(asymNegOneSetS lam).powerset where
  toFun ν := ⟨Finset.univ.filter fun i : Fin (lam.durfee + 1) ↦
      i ∈ asymNegOneSetS lam ∧
        if i.1 < lam.durfee then ν.1.frobeniusArm i.1 = lam.frobeniusLeg i.1 + 2
        else ν.1.durfee = lam.durfee + 1,
    Finset.mem_powerset.mpr fun _ hi ↦ (Finset.mem_filter.mp hi).2.1⟩
  invFun T := ⟨asymNegOneUpOfSubset h T.1 (Finset.mem_powerset.mp T.2),
    (asymNegOneUpOfSubset_spec h (Finset.mem_powerset.mp T.2)).1,
    (asymNegOneUpOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.1⟩
  left_inv := by
    rintro ⟨ν, hν, hinter⟩; apply Subtype.ext; dsimp
    set T := Finset.univ.filter fun i : Fin (lam.durfee + 1) ↦
      i ∈ asymNegOneSetS lam ∧
        if i.1 < lam.durfee then ν.frobeniusArm i.1 = lam.frobeniusLeg i.1 + 2
        else ν.durfee = lam.durfee + 1
    have hT : T ⊆ asymNegOneSetS lam := fun _ hi ↦ (Finset.mem_filter.mp hi).2.1
    obtain ⟨hd1, hd2⟩ := interlacedBy_durfee_bounds hinter
    have hmem_last : Fin.last lam.durfee ∈ T ↔ ν.durfee = lam.durfee + 1 := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, lt_irrefl,
        ↓reduceIte, and_iff_right_iff_imp]
      intro hd_succ
      rw [mem_asymNegOneSetS]; simp only [Fin.val_last, lt_irrefl, ↓reduceIte]
      rcases Nat.eq_zero_or_pos lam.durfee with h0 | hpos
      · exact Or.inl h0
      · right
        obtain ⟨hleg0, harm, _⟩ := (interlacedBy_iff_frobenius_succ hd_succ).mp hinter
        have h1 := (harm (lam.durfee - 1) (Nat.sub_lt hpos Nat.one_pos)).2
        have h2 := mem_kAsymPartitions_neg_one_iff.mp hν lam.durfee (by omega)
        rw [Nat.sub_add_cancel hpos] at h1; rw [hleg0] at h2; omega
    have hd_eq : ν.durfee = asymNegOneUpDurfee lam T := by
      dsimp [asymNegOneUpDurfee]; split_ifs with hlast
      · exact hmem_last.mp hlast
      · have := hmem_last.not.mp hlast; omega
    have harm_eq : ∀ i < ν.durfee, ν.frobeniusArm i = asymNegOneUpArm lam T i := fun i hi ↦ by
      have hk := mem_kAsymPartitions_neg_one_iff.mp hν i hi
      by_cases hid : i < lam.durfee
      · have ha_hl : lam.frobeniusArm i ≤ ν.frobeniusArm i ∧
            (0 < i → ν.frobeniusArm i + 1 ≤ lam.frobeniusArm (i - 1)) ∧
            lam.frobeniusLeg i ≤ ν.frobeniusLeg i ∧ ν.frobeniusLeg i ≤ lam.frobeniusLeg i + 1 := by
          by_cases hdeq : ν.durfee = lam.durfee
          · obtain ⟨harm, hleg⟩ := (interlacedBy_iff_frobenius_eq hdeq).mp hinter
            refine ⟨(harm i hid).1, fun hp ↦ ?_, hleg i hid⟩
            have h2 := (harm (i - 1) (by omega)).2 (by omega)
            rw [Nat.sub_add_cancel hp] at h2; exact h2
          · obtain ⟨_, harm, hleg⟩ := (interlacedBy_iff_frobenius_succ (by omega)).mp hinter
            refine ⟨(harm i hid).1, fun hp ↦ ?_, hleg i hid⟩
            have h2 := (harm (i - 1) (by omega)).2
            rw [Nat.sub_add_cancel hp] at h2; exact h2
        simp only [asymNegOneUpArm, hid, ↓reduceDIte]
        by_cases heq : lam.frobeniusArm i = lam.frobeniusLeg i + 2
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl heq) hn]; omega
        · by_cases hval : ν.frobeniusArm i = lam.frobeniusLeg i + 2
          · have hs : (⟨i, by omega⟩ : Fin (lam.durfee + 1)) ∈ asymNegOneSetS lam := by
              rw [mem_asymNegOneSetS]; simp only [hid, ↓reduceIte]
              refine ⟨by omega, fun hp ↦ ?_⟩; have := ha_hl.2.1 hp; omega
            have hm : (⟨i, by omega⟩ : Fin (lam.durfee + 1)) ∈ T := by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hid, ↓reduceIte]
              exact ⟨hs, hval⟩
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr hm) hn, hval]
          · have hnot : ¬ (lam.frobeniusArm i = lam.frobeniusLeg i + 2 ∨
                (⟨i, by omega⟩ : Fin (lam.durfee + 1)) ∈ T) := by
              rintro (h1 | hm)
              · exact heq h1
              · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hid, ↓reduceIte] at hm
                exact hval hm.2
            rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]; omega
      · have heq : i = lam.durfee := by omega
        have hsucc : ν.durfee = lam.durfee + 1 := by omega
        obtain ⟨hleg0, _, _⟩ := (interlacedBy_iff_frobenius_succ hsucc).mp hinter
        subst heq; simp only [asymNegOneUpArm, lt_irrefl, ↓reduceDIte]; omega
    exact (eq_ofFrobeniusRange hd_eq (asymNegOneUpArm_strictAnti h hT)
      (asymNegOneUpArm_sub_strictAnti h hT) (fun i hi ↦ harm_eq i (hd_eq ▸ hi))
      (fun i hi ↦ by
        have him : i < ν.durfee := hd_eq ▸ hi
        have hk := mem_kAsymPartitions_neg_one_iff.mp hν i him
        have ha := harm_eq i him; omega)).symm
  right_inv T := Subtype.ext (asymNegOneUpOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.2.2


/-- Card formula for upward horizontal strips above `lam` in `ℙ_asym^{-1}`. -/
theorem card_asymNegOneUp_eq {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    (ν : {ν // ν ∈ kAsymPartitions (-1) ∧ ν.InterlacedBy lam}) :
    ν.1.card =
      lam.card + asymNegOneBaseOffset lam + 2 * (asymNegOneUpEquivPowerset h ν).1.card := by
  let T := asymNegOneUpEquivPowerset h ν
  have hν : ν.1 = ((asymNegOneUpEquivPowerset h).symm T).1 :=
    congrArg Subtype.val ((asymNegOneUpEquivPowerset h).symm_apply_apply ν).symm
  rw [hν]; exact (asymNegOneUpOfSubset_spec h (Finset.mem_powerset.mp T.2)).2.2.1

/-- Membership characterization for `asymNegOneUpEquivPowerset`. -/
theorem mem_asymNegOneUpEquivPowerset_iff {lam : YoungDiagram} (h : NegOneAsymInterlacing lam)
    (ν : {ν // ν ∈ kAsymPartitions (-1) ∧ ν.InterlacedBy lam}) (i : Fin (lam.durfee + 1)) :
    i ∈ (asymNegOneUpEquivPowerset h ν).1 ↔
      i ∈ asymNegOneSetS lam ∧
        if i.1 < lam.durfee then ν.1.frobeniusArm i.1 = lam.frobeniusLeg i.1 + 2
        else ν.1.durfee = lam.durfee + 1 := by
  simp [asymNegOneUpEquivPowerset]

end Papers.arxiv_2404_04014
