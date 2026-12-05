module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.OneStepRecurrences
public import Papers.arxiv_2406_00831.OutcomeProbabilities

/-!
# One-Step PGF Game Recurrences (`\eqref{recurrence_1}`–`\eqref{recurrence_4}`)

This module establishes root-weight invariance of all root game outcome events and proves the
finite-horizon and infinite-horizon recursive distributional equations `\eqref{recurrence_1}`–
`\eqref{recurrence_4}` expressing $\ell_{i,j}^{(n+1)}$, $w_{i,j}^{(n+1)}$, $\ell_{i,j}$, and
$w_{i,j}$ in terms of the offspring probability generating function $G$.

## Main declarations

- `Papers.arxiv_2406_00831.rootWeightInvariant_winFinSet`,
  `Papers.arxiv_2406_00831.rootWeightInvariant_lossFinSet`,
  `Papers.arxiv_2406_00831.rootWeightInvariant_drawFinSet`,
  `Papers.arxiv_2406_00831.rootWeightInvariant_winSet`,
  `Papers.arxiv_2406_00831.rootWeightInvariant_lossSet`,
  `Papers.arxiv_2406_00831.rootWeightInvariant_drawSet`
- `Papers.arxiv_2406_00831.lossFinProb_succ`: finite-horizon losing recurrence
  `\eqref{recurrence_1}`.
- `Papers.arxiv_2406_00831.winFinProb_succ`: finite-horizon winning recurrence
  `\eqref{recurrence_2}`.
- `Papers.arxiv_2406_00831.lossProb_eq`: infinite-horizon losing recurrence
  `\eqref{recurrence_3}`.
- `Papers.arxiv_2406_00831.winProb_eq`,
  `Papers.arxiv_2406_00831.winProb_eq_one_sub_pgf`: infinite-horizon winning recurrences
  `\eqref{recurrence_4'}` and `\eqref{recurrence_4}`.

## Source correspondence

- `arXiv:2406.00831v1` §6.2 (`\eqref{recurrence_1}`, `\eqref{recurrence_2}`):
  `lossFinProb_succ`, `winFinProb_succ`.
- `arXiv:2406.00831v1` §6.3 (`\eqref{recurrence_3}`, `\eqref{recurrence_4'}`,
  `\eqref{recurrence_4}`): `lossProb_eq`, `winProb_eq`, `winProb_eq_one_sub_pgf`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Root-weight invariance of root game outcome sets -/

section RootWeightInvariance

private lemma finHorizonPair_eraseRootWeight (leafLoss : Bool) (t : GameTree) (κ n i j : ℕ) :
    finHorizonPair leafLoss (eraseRootWeight t) κ n i j = finHorizonPair leafLoss t κ n i j := by
  have herr : ∀ m i' j' u, u ≠ [] →
      (u ∈ (finHorizonPair leafLoss (eraseRootWeight t) κ m i' j').1 ↔
        u ∈ (finHorizonPair leafLoss t κ m i' j').1) ∧
      (u ∈ (finHorizonPair leafLoss (eraseRootWeight t) κ m i' j').2 ↔
        u ∈ (finHorizonPair leafLoss t κ m i' j').2) := by
    intro m; induction m with
    | zero =>
      intro i' j' u hu; by_cases h1 : κ ≤ i' ∨ j' = 0
      · simp [finHorizonPair_win_boundary, h1, eraseRootWeight_fst]
      · by_cases h2 : i' = 0 ∨ κ ≤ j'
        · simp [finHorizonPair_loss_boundary, h1, h2, eraseRootWeight_fst]
        · simp [finHorizonPair_zero, h1, h2, eraseRootWeight_fst]
    | succ m ih =>
      intro i' j' u hu; by_cases h1 : κ ≤ i' ∨ j' = 0
      · simp [finHorizonPair_win_boundary, h1, eraseRootWeight_fst]
      · by_cases h2 : i' = 0 ∨ κ ≤ j'
        · simp [finHorizonPair_loss_boundary, h1, h2, eraseRootWeight_fst]
        · simp only [finHorizonPair_succ, ite_eq_right h1, ite_eq_right h2, eraseRootWeight_fst,
            Set.mem_sep_iff, eraseRootWeight_snd_of_ne_nil t (List.append_ne_nil_of_right_ne_nil
              u (List.cons_ne_nil _ _))]
          constructor
          · exact and_congr_right fun _ ↦ exists_congr fun k ↦ and_congr_right fun _ ↦
              (ih j' _ (u ++ [k]) (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil _ _))).2
          · exact and_congr_right fun _ ↦ forall₂_congr fun k _ ↦
              (ih j' _ (u ++ [k]) (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil _ _))).1
  cases n with
  | zero =>
    by_cases h1 : κ ≤ i ∨ j = 0
    · simp [finHorizonPair_win_boundary, h1, eraseRootWeight_fst]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [finHorizonPair_loss_boundary, h1, h2, eraseRootWeight_fst]
      · simp [finHorizonPair_zero, h1, h2, eraseRootWeight_fst]
  | succ m =>
    by_cases h1 : κ ≤ i ∨ j = 0
    · simp [finHorizonPair_win_boundary, h1, eraseRootWeight_fst]
    · by_cases h2 : i = 0 ∨ κ ≤ j
      · simp [finHorizonPair_loss_boundary, h1, h2, eraseRootWeight_fst]
      · rw [finHorizonPair_succ, finHorizonPair_succ]
        simp only [ite_eq_right h1, ite_eq_right h2]
        ext u <;> simp only [eraseRootWeight_fst, Set.mem_sep_iff]
        · exact and_congr_right fun _ ↦ exists_congr fun k ↦ and_congr_right fun _ ↦ by
            rw [eraseRootWeight_snd_of_ne_nil t (List.append_ne_nil_of_right_ne_nil u
              (List.cons_ne_nil k []))]
            exact (herr m j _ (u ++ [k]) (List.append_ne_nil_of_right_ne_nil u
              (List.cons_ne_nil k []))).2
        · exact and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ by
            rw [eraseRootWeight_snd_of_ne_nil t (List.append_ne_nil_of_right_ne_nil u
              (List.cons_ne_nil k []))]
            exact (herr m j _ (u ++ [k]) (List.append_ne_nil_of_right_ne_nil u
              (List.cons_ne_nil k []))).1

/-- Every root finite-horizon winning event is `RootWeightInvariant`. -/
theorem rootWeightInvariant_winFinSet (κ n i j : ℕ) :
    RootWeightInvariant {t : GameTree | [] ∈ winFinSet t κ n i j} := fun t ↦ by
  simp [winFinSet_def, finHorizonPair_eraseRootWeight]

/-- Every root finite-horizon losing event is `RootWeightInvariant`. -/
theorem rootWeightInvariant_lossFinSet (κ n i j : ℕ) :
    RootWeightInvariant {t : GameTree | [] ∈ lossFinSet t κ n i j} := fun t ↦ by
  simp [lossFinSet_def, finHorizonPair_eraseRootWeight]

/-- Every root finite-horizon drawing event is `RootWeightInvariant`. -/
theorem rootWeightInvariant_drawFinSet (κ n i j : ℕ) :
    RootWeightInvariant {t : GameTree | [] ∈ drawFinSet t κ n i j} := fun t ↦ by
  simp [drawFinSet_def, winFinSet_def, lossFinSet_def, finHorizonPair_eraseRootWeight]

/-- Every root infinite-horizon winning event is `RootWeightInvariant`. -/
theorem rootWeightInvariant_winSet (κ i j : ℕ) :
    RootWeightInvariant {t : GameTree | [] ∈ winSet t κ i j} := fun t ↦ by
  simp [winSet_eq_iUnion_winFinSet, winFinSet_def, finHorizonPair_eraseRootWeight]

/-- Every root infinite-horizon losing event is `RootWeightInvariant`. -/
theorem rootWeightInvariant_lossSet (κ i j : ℕ) :
    RootWeightInvariant {t : GameTree | [] ∈ lossSet t κ i j} := fun t ↦ by
  simp [lossSet_eq_iUnion_lossFinSet, lossFinSet_def, finHorizonPair_eraseRootWeight]

/-- Every root infinite-horizon drawing event is `RootWeightInvariant`. -/
theorem rootWeightInvariant_drawSet (κ i j : ℕ) :
    RootWeightInvariant {t : GameTree | [] ∈ drawSet t κ i j} := fun t ↦ by
  simp [drawSet_eq_iInter_drawFinSet, drawFinSet_def, winFinSet_def, lossFinSet_def,
    finHorizonPair_eraseRootWeight]

end RootWeightInvariance

/-! ### 2. One-step PGF recurrences for `(n+1)` and infinite horizon -/

section InteriorRecurrences

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

/-- Finite-horizon losing probability recurrence `\eqref{recurrence_1}`. -/
theorem lossFinProb_succ {κ n i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    lossFinProb χ pm1 p0 p1 κ (n + 1) i j =
      TauCeti.Probability.pgf id χ
        (p1 * winFinProb χ pm1 p0 p1 κ n j (i + 1) +
          p0 * winFinProb χ pm1 p0 p1 κ n j i +
          pm1 * winFinProb χ pm1 p0 p1 κ n j (i - 1)) := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let S₁ : Set GameTree := {s | [] ∈ winFinSet s κ n j (i + 1)}
  let S₂ : Set GameTree := {s | [] ∈ winFinSet s κ n j i}
  let S₃ : Set GameTree := {s | [] ∈ winFinSet s κ n j (i - 1)}
  have h₁₂ : S₁ ⊆ S₂ := fun s hs ↦ winFinSet_antitone_right s κ n (Nat.le_succ i) hs
  have h₂₃ : S₂ ⊆ S₃ := fun s hs ↦ winFinSet_antitone_right s κ n (Nat.sub_le i 1) hs
  have hae : {t : GameTree | [] ∈ lossFinSet t κ (n + 1) i j} =ᵐ[gwEdgeWeightedMeasure χ pm1 p0 p1]
      {t : GameTree | ∀ k < t.1 [],
        shiftSubtree [k] t ∈ S₁ ∨
        (shiftSubtree [k] t ∈ S₂ ∧ t.2 [k] ∈ ({-1, 0} : Set ℤ)) ∨
        (shiftSubtree [k] t ∈ S₃ ∧ t.2 [k] = -1)} := by
    filter_upwards [ae_gwEdgeWeightedMeasure_weights χ hpm1 hp0 hp1 hsum] with t hw
    simp only [mem_lossFinSet_succ_iff hi0 hiκ hj0 hjκ,
      ProbabilityTheory.nil_mem_ulamHarrisAliveSet, true_and, List.nil_append]
    refine forall₂_congr fun k hk_lt ↦ ?_
    have hk_al : [k] ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 :=
      ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr
        ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, hk_lt⟩
    rw [mem_winFinSet_iff_treeShift, and_iff_right hk_al]
    change [] ∈ winFinSet (shiftSubtree [k] t) κ n j (capStep i (t.2 [k])) ↔ _
    rcases hw [k] with hk | hk | hk
    · rw [hk, capStep_neg_one]
      simp only [S₁, S₂, S₃, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Or.inr (Or.inr ⟨h, trivial⟩), ?_⟩
      rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exact winFinSet_antitone_right _ κ n (by omega) h
      · exact winFinSet_antitone_right _ κ n (by omega) h
      · exact h
    · rw [hk, capStep_zero]
      simp only [S₁, S₂, S₃, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Or.inr (Or.inl ⟨h, Or.inr trivial⟩), ?_⟩
      rintro (h | ⟨h, _⟩ | ⟨h, hneg⟩)
      · exact winFinSet_antitone_right _ κ n (by omega) h
      · exact h
      · norm_num at hneg
    · rw [Set.mem_singleton_iff] at hk
      rw [hk, capStep_one]
      simp only [S₁, S₂, S₃, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Or.inl h, ?_⟩
      rintro (h | ⟨_, hneg⟩ | ⟨_, hneg⟩)
      · exact h
      · rcases hneg with hneg | hneg <;> norm_num at hneg
      · norm_num at hneg
  rw [lossFinProb_def, measureReal_congr hae,
    gwEdgeWeightedMeasure_real_forall_child_monotone χ hpm1 hp0 hp1 hsum
      (measurableSet_root_winFinSet κ n j (i + 1)) (measurableSet_root_winFinSet κ n j i)
      (measurableSet_root_winFinSet κ n j (i - 1))
      (rootWeightInvariant_winFinSet κ n j (i + 1)) (rootWeightInvariant_winFinSet κ n j i)
      (rootWeightInvariant_winFinSet κ n j (i - 1)) h₁₂ h₂₃]
  rfl

/-- Finite-horizon winning probability recurrence `\eqref{recurrence_2}`. -/
theorem winFinProb_succ {κ n i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    winFinProb χ pm1 p0 p1 κ (n + 1) i j =
      1 - TauCeti.Probability.pgf id χ
        (1 - p1 * lossFinProb χ pm1 p0 p1 κ n j (i + 1) -
          p0 * lossFinProb χ pm1 p0 p1 κ n j i -
          pm1 * lossFinProb χ pm1 p0 p1 κ n j (i - 1)) := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let T₁ : Set GameTree := {s | [] ∈ lossFinSet s κ n j (i - 1)}
  let T₂ : Set GameTree := {s | [] ∈ lossFinSet s κ n j i}
  let T₃ : Set GameTree := {s | [] ∈ lossFinSet s κ n j (i + 1)}
  have h₁₂ : T₁ ⊆ T₂ := fun s hs ↦ lossFinSet_mono_right s κ n (Nat.sub_le i 1) hs
  have h₂₃ : T₂ ⊆ T₃ := fun s hs ↦ lossFinSet_mono_right s κ n (Nat.le_succ i) hs
  have hae : {t : GameTree | [] ∈ winFinSet t κ (n + 1) i j} =ᵐ[gwEdgeWeightedMeasure χ pm1 p0 p1]
      {t : GameTree | ∃ k < t.1 [],
        shiftSubtree [k] t ∈ T₁ ∨
        (shiftSubtree [k] t ∈ T₂ ∧ t.2 [k] ∈ ({0, 1} : Set ℤ)) ∨
        (shiftSubtree [k] t ∈ T₃ ∧ t.2 [k] = 1)} := by
    filter_upwards [ae_gwEdgeWeightedMeasure_weights χ hpm1 hp0 hp1 hsum] with t hw
    simp only [mem_winFinSet_succ_iff hi0 hiκ hj0 hjκ,
      ProbabilityTheory.nil_mem_ulamHarrisAliveSet, true_and, List.nil_append]
    refine exists_congr fun k ↦ and_congr_right fun hk_lt ↦ ?_
    have hk_al : [k] ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 :=
      ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr
        ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, hk_lt⟩
    rw [mem_lossFinSet_iff_treeShift, and_iff_right hk_al]
    change [] ∈ lossFinSet (shiftSubtree [k] t) κ n j (capStep i (t.2 [k])) ↔ _
    rcases hw [k] with hk | hk | hk
    · rw [hk, capStep_neg_one]
      simp only [T₁, T₂, T₃, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Or.inl h, ?_⟩
      rintro (h | ⟨_, hpos⟩ | ⟨_, hpos⟩)
      · exact h
      · rcases hpos with hpos | hpos <;> norm_num at hpos
      · norm_num at hpos
    · rw [hk, capStep_zero]
      simp only [T₁, T₂, T₃, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Or.inr (Or.inl ⟨h, Or.inl trivial⟩), ?_⟩
      rintro (h | ⟨h, _⟩ | ⟨h, hpos⟩)
      · exact lossFinSet_mono_right _ κ n (by omega) h
      · exact h
      · norm_num at hpos
    · rw [Set.mem_singleton_iff] at hk
      rw [hk, capStep_one]
      simp only [T₁, T₂, T₃, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Or.inr (Or.inr ⟨h, trivial⟩), ?_⟩
      rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exact lossFinSet_mono_right _ κ n (by omega) h
      · exact lossFinSet_mono_right _ κ n (by omega) h
      · exact h
  rw [winFinProb_def, measureReal_congr hae,
    gwEdgeWeightedMeasure_real_exists_child_monotone χ hpm1 hp0 hp1 hsum
      (measurableSet_root_lossFinSet κ n j (i - 1)) (measurableSet_root_lossFinSet κ n j i)
      (measurableSet_root_lossFinSet κ n j (i + 1))
      (rootWeightInvariant_lossFinSet κ n j (i - 1)) (rootWeightInvariant_lossFinSet κ n j i)
      (rootWeightInvariant_lossFinSet κ n j (i + 1)) h₁₂ h₂₃]
  rfl

/-- Infinite-horizon losing probability recurrence `\eqref{recurrence_3}`. -/
theorem lossProb_eq {κ i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    lossProb χ pm1 p0 p1 κ i j =
      TauCeti.Probability.pgf id χ
        (p1 * winProb χ pm1 p0 p1 κ j (i + 1) +
          p0 * winProb χ pm1 p0 p1 κ j i +
          pm1 * winProb χ pm1 p0 p1 κ j (i - 1)) := by
  let a : ℕ → ℝ := fun n ↦
    p1 * winFinProb χ pm1 p0 p1 κ n j (i + 1) +
      p0 * winFinProb χ pm1 p0 p1 κ n j i +
      pm1 * winFinProb χ pm1 p0 p1 κ n j (i - 1)
  let L : ℝ :=
    p1 * winProb χ pm1 p0 p1 κ j (i + 1) +
      p0 * winProb χ pm1 p0 p1 κ j i +
      pm1 * winProb χ pm1 p0 p1 κ j (i - 1)
  have ha_tend : Tendsto a atTop (𝓝 L) :=
    ((tendsto_const_nhds.mul (tendsto_winFinProb_winProb χ hpm1 hp0 hp1 hsum κ j (i + 1))).add
      (tendsto_const_nhds.mul (tendsto_winFinProb_winProb χ hpm1 hp0 hp1 hsum κ j i))).add
      (tendsto_const_nhds.mul (tendsto_winFinProb_winProb χ hpm1 hp0 hp1 hsum κ j (i - 1)))
  have hmem : ∀ n, a n ∈ Icc (-1 : ℝ) 1 := fun n ↦ by
    have h0 : 0 ≤ a n :=
      add_nonneg (add_nonneg (mul_nonneg hp1 (winFinProb_nonneg χ pm1 p0 p1 κ n j (i + 1)))
        (mul_nonneg hp0 (winFinProb_nonneg χ pm1 p0 p1 κ n j i)))
        (mul_nonneg hpm1 (winFinProb_nonneg χ pm1 p0 p1 κ n j (i - 1)))
    have h1 : a n ≤ 1 := by
      have hw1 := winFinProb_le_one χ hpm1 hp0 hp1 hsum κ n j (i + 1)
      have hw2 := winFinProb_le_one χ hpm1 hp0 hp1 hsum κ n j i
      have hw3 := winFinProb_le_one χ hpm1 hp0 hp1 hsum κ n j (i - 1)
      nlinarith
    exact ⟨by linarith, h1⟩
  have hL_mem : L ∈ Icc (-1 : ℝ) 1 := by
    have h0 : 0 ≤ L :=
      add_nonneg (add_nonneg (mul_nonneg hp1 (winProb_nonneg χ pm1 p0 p1 κ j (i + 1)))
        (mul_nonneg hp0 (winProb_nonneg χ pm1 p0 p1 κ j i)))
        (mul_nonneg hpm1 (winProb_nonneg χ pm1 p0 p1 κ j (i - 1)))
    have h1 : L ≤ 1 := by
      have hw1 := winProb_le_one χ hpm1 hp0 hp1 hsum κ j (i + 1)
      have hw2 := winProb_le_one χ hpm1 hp0 hp1 hsum κ j i
      have hw3 := winProb_le_one χ hpm1 hp0 hp1 hsum κ j (i - 1)
      nlinarith
    exact ⟨by linarith, h1⟩
  have hcont : Tendsto (fun n ↦ TauCeti.Probability.pgf id χ (a n)) atTop
      (𝓝 (TauCeti.Probability.pgf id χ L)) :=
    ((continuousOn_pgf_Icc χ L hL_mem).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tend
        (Eventually.of_forall hmem))
  have hl_tend : Tendsto (fun n ↦ lossFinProb χ pm1 p0 p1 κ (n + 1) i j) atTop
      (𝓝 (lossProb χ pm1 p0 p1 κ i j)) :=
    (tendsto_lossFinProb_lossProb χ hpm1 hp0 hp1 hsum κ i j).comp (tendsto_add_atTop_nat 1)
  have heq : (fun n ↦ lossFinProb χ pm1 p0 p1 κ (n + 1) i j) =
      (fun n ↦ TauCeti.Probability.pgf id χ (a n)) :=
    funext fun n ↦ lossFinProb_succ χ hpm1 hp0 hp1 hsum hi0 hiκ hj0 hjκ
  exact tendsto_nhds_unique (heq ▸ hl_tend) hcont

/-- Infinite-horizon winning probability recurrence `\eqref{recurrence_4'}`. -/
theorem winProb_eq {κ i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    winProb χ pm1 p0 p1 κ i j =
      1 - TauCeti.Probability.pgf id χ
        (1 - p1 * lossProb χ pm1 p0 p1 κ j (i + 1) -
          p0 * lossProb χ pm1 p0 p1 κ j i -
          pm1 * lossProb χ pm1 p0 p1 κ j (i - 1)) := by
  let a : ℕ → ℝ := fun n ↦
    1 - p1 * lossFinProb χ pm1 p0 p1 κ n j (i + 1) -
      p0 * lossFinProb χ pm1 p0 p1 κ n j i -
      pm1 * lossFinProb χ pm1 p0 p1 κ n j (i - 1)
  let L : ℝ :=
    1 - p1 * lossProb χ pm1 p0 p1 κ j (i + 1) -
      p0 * lossProb χ pm1 p0 p1 κ j i -
      pm1 * lossProb χ pm1 p0 p1 κ j (i - 1)
  have ha_tend : Tendsto a atTop (𝓝 L) :=
    ((tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_lossFinProb_lossProb χ hpm1 hp0 hp1 hsum κ j (i + 1)))).sub
      (tendsto_const_nhds.mul (tendsto_lossFinProb_lossProb χ hpm1 hp0 hp1 hsum κ j i))).sub
      (tendsto_const_nhds.mul (tendsto_lossFinProb_lossProb χ hpm1 hp0 hp1 hsum κ j (i - 1)))
  have hmem : ∀ n, a n ∈ Icc (-1 : ℝ) 1 := fun n ↦ by
    have hl1_0 := lossFinProb_nonneg χ pm1 p0 p1 κ n j (i + 1)
    have hl2_0 := lossFinProb_nonneg χ pm1 p0 p1 κ n j i
    have hl3_0 := lossFinProb_nonneg χ pm1 p0 p1 κ n j (i - 1)
    have hl1_1 := lossFinProb_le_one χ hpm1 hp0 hp1 hsum κ n j (i + 1)
    have hl2_1 := lossFinProb_le_one χ hpm1 hp0 hp1 hsum κ n j i
    have hl3_1 := lossFinProb_le_one χ hpm1 hp0 hp1 hsum κ n j (i - 1)
    dsimp only [a]; constructor <;> nlinarith
  have hL_mem : L ∈ Icc (-1 : ℝ) 1 := by
    have hl1_0 := lossProb_nonneg χ pm1 p0 p1 κ j (i + 1)
    have hl2_0 := lossProb_nonneg χ pm1 p0 p1 κ j i
    have hl3_0 := lossProb_nonneg χ pm1 p0 p1 κ j (i - 1)
    have hl1_1 := lossProb_le_one χ hpm1 hp0 hp1 hsum κ j (i + 1)
    have hl2_1 := lossProb_le_one χ hpm1 hp0 hp1 hsum κ j i
    have hl3_1 := lossProb_le_one χ hpm1 hp0 hp1 hsum κ j (i - 1)
    dsimp only [L]; constructor <;> nlinarith
  have hcont : Tendsto (fun n ↦ 1 - TauCeti.Probability.pgf id χ (a n)) atTop
      (𝓝 (1 - TauCeti.Probability.pgf id χ L)) :=
    tendsto_const_nhds.sub (((continuousOn_pgf_Icc χ L hL_mem).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tend
        (Eventually.of_forall hmem)))
  have hw_tend : Tendsto (fun n ↦ winFinProb χ pm1 p0 p1 κ (n + 1) i j) atTop
      (𝓝 (winProb χ pm1 p0 p1 κ i j)) :=
    (tendsto_winFinProb_winProb χ hpm1 hp0 hp1 hsum κ i j).comp (tendsto_add_atTop_nat 1)
  have heq : (fun n ↦ winFinProb χ pm1 p0 p1 κ (n + 1) i j) =
      (fun n ↦ 1 - TauCeti.Probability.pgf id χ (a n)) :=
    funext fun n ↦ winFinProb_succ χ hpm1 hp0 hp1 hsum hi0 hiκ hj0 hjκ
  exact tendsto_nhds_unique (heq ▸ hw_tend) hcont

/-- Complementary form `\eqref{recurrence_4}` of `winProb_eq`. -/
theorem winProb_eq_one_sub_pgf {κ i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ)
    (hj0 : 1 ≤ j) (hjκ : j < κ) :
    winProb χ pm1 p0 p1 κ i j =
      1 - TauCeti.Probability.pgf id χ
        (p1 * (1 - lossProb χ pm1 p0 p1 κ j (i + 1)) +
          p0 * (1 - lossProb χ pm1 p0 p1 κ j i) +
          pm1 * (1 - lossProb χ pm1 p0 p1 κ j (i - 1))) := by
  rw [winProb_eq χ hpm1 hp0 hp1 hsum hi0 hiκ hj0 hjκ]
  congr 2; linarith

end InteriorRecurrences

end Papers.arxiv_2406_00831
