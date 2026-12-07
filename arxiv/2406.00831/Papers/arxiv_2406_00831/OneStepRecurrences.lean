module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.TreeDisintegration

/-!
# One-Step Child-Event Probability Generating Function Recurrences

This module derives the one-step child-event measurability, `RootWeightInvariant` inheritance, and
probability generating function recurrences for universal and existential child conditions under
`gwEdgeWeightedMeasure`, corresponding to Section 6.2 of `arXiv:2406.00831v2`.

## Main declarations

- `Papers.arxiv_2406_00831.measurableSet_forall_child`,
  `Papers.arxiv_2406_00831.measurableSet_exists_child`: measurability of one-step universal and
  existential child events.
- `Papers.arxiv_2406_00831.rootWeightInvariant_forall_child`,
  `Papers.arxiv_2406_00831.rootWeightInvariant_exists_child`: root-weight invariance of one-step
  child events.
- `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_real_forall_childPair`,
  `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_real_exists_childPair`,
  `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_real_forall_child`,
  `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_real_exists_child`: general one-step child-event
  PGF identities.
- `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_real_forall_child_monotone`,
  `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_real_exists_child_monotone`,
  `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_real_forall_child_and`,
  `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_real_exists_child_and`: nested triple and
  factorized child-event PGF recurrences.

## Source correspondence

- `arXiv:2406.00831v2`, Section 6.2: `gwEdgeWeightedMeasure_real_forall_child_monotone`,
  `gwEdgeWeightedMeasure_real_exists_child_monotone`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

section OneStepRecurrences

private lemma mem_forall_child_iff_iUnion {Ω : Type*} (E : Set Ω) :
    {z : ℕ × (ℕ → Ω) | ∀ k < z.1, z.2 k ∈ E} =
      ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ ((Finset.range m : Set ℕ).pi fun _ ↦ E) := by
  ext ⟨m, g⟩
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  exact ⟨fun h ↦ ⟨m, rfl, h⟩, fun ⟨m', hm, hg⟩ k hk ↦ hg k (hm ▸ hk)⟩

/-- Measurability of a universal one-step child event `{t | ∀ k < t.1 [], (t.2 [k], shiftSubtree
[k] t) ∈ E}` for any measurable `E`. -/
theorem measurableSet_forall_child {E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))}
    (hE : MeasurableSet E) :
    MeasurableSet {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∀ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} := by
  let Φ : (List ℕ → ℕ) × (List ℕ → ℤ) → ℕ × (ℕ → ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ))) :=
    fun t ↦ (t.1 [], fun k : ℕ ↦ (t.2 [k], shiftSubtree [k] t))
  have hΦ : Measurable Φ :=
    ((measurable_pi_apply []).comp measurable_fst).prodMk (measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply [k]).comp measurable_snd).prodMk (measurable_shiftSubtree [k]))
  change MeasurableSet (Φ ⁻¹' {z | ∀ k < z.1, z.2 k ∈ E})
  rw [mem_forall_child_iff_iUnion]
  exact (MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod
    (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hE)).preimage hΦ

/-- Measurability of an existential one-step child event `{t | ∃ k < t.1 [], (t.2 [k],
shiftSubtree [k] t) ∈ E}` for any measurable `E`. -/
theorem measurableSet_exists_child {E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))}
    (hE : MeasurableSet E) :
    MeasurableSet {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∃ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} := by
  have hcompl : {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∃ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} =
      {t | ∀ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ Eᶜ}ᶜ := by
    ext t; simp
  rw [hcompl]
  exact (measurableSet_forall_child hE.compl).compl

/-- Any universal one-step child event `{t | ∀ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E}`
is `RootWeightInvariant`. -/
theorem rootWeightInvariant_forall_child {E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))} :
    RootWeightInvariant {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∀ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} := fun t ↦ by
  simp only [Set.mem_ofPred_eq, eraseRootWeight_fst]
  refine forall₂_congr fun k _ ↦ ?_
  rw [eraseRootWeight_snd_of_ne_nil t (List.cons_ne_nil k []),
    shiftSubtree_eraseRootWeight_of_ne_nil (List.cons_ne_nil k [])]

/-- Any existential one-step child event `{t | ∃ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E}`
is `RootWeightInvariant`. -/
theorem rootWeightInvariant_exists_child {E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))} :
    RootWeightInvariant {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∃ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} := fun t ↦ by
  simp only [Set.mem_ofPred_eq, eraseRootWeight_fst]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [eraseRootWeight_snd_of_ne_nil t (List.cons_ne_nil k []),
    shiftSubtree_eraseRootWeight_of_ne_nil (List.cons_ne_nil k [])]

private def rootChildPairMap (t : (List ℕ → ℕ) × (List ℕ → ℤ)) :
    ℕ × (ℕ → ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ))) :=
  (t.1 [], fun k : ℕ ↦ (t.2 [k], eraseRootWeight (shiftSubtree [k] t)))

private lemma measurable_rootChildPairMap : Measurable rootChildPairMap :=
  ((measurable_pi_apply []).comp measurable_fst).prodMk (measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_apply [k]).comp measurable_snd).prodMk
      (measurable_eraseRootWeight.comp (measurable_shiftSubtree [k])))

private lemma measurableSet_forall_childPair
    {E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))} (hE : MeasurableSet E) :
    MeasurableSet {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∀ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ E} := by
  change MeasurableSet (rootChildPairMap ⁻¹' {z | ∀ k < z.1, z.2 k ∈ E})
  rw [mem_forall_child_iff_iUnion]
  exact (MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod
    (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hE)).preimage
    measurable_rootChildPairMap

/-- General one-step universal child-event probability identity: for any measurable event
`E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))`, the probability that every child `k < t.1 []`
satisfies `(t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ E` equals
`pgf id χ (((edgeWeightMeasure pm1 p0 p1).prod ((gwEdgeWeightedMeasure χ pm1 p0 p1).map
eraseRootWeight)).real E)`. -/
theorem gwEdgeWeightedMeasure_real_forall_childPair (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))} (hE : MeasurableSet E) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        {t | ∀ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ E} =
      TauCeti.Probability.pgf id χ
        (((edgeWeightMeasure pm1 p0 p1).prod
          ((gwEdgeWeightedMeasure χ pm1 p0 p1).map eraseRootWeight)).real E) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let P := gwEdgeWeightedMeasure χ pm1 p0 p1
  let P₀ := P.map eraseRootWeight
  let μp := (edgeWeightMeasure pm1 p0 p1).prod P₀
  let A : Set (ℕ × (ℕ → ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))) :=
    {z | ∀ k < z.1, z.2 k ∈ E}
  have hA_eq : A = ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ ((Finset.range m : Set ℕ).pi fun _ ↦ E) :=
    mem_forall_child_iff_iUnion E
  have hAm : MeasurableSet A := by
    rw [hA_eq]
    exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod
      (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hE)
  have hdisj : Pairwise fun m₁ m₂ : ℕ ↦
      Disjoint (({m₁} : Set ℕ) ×ˢ ((Finset.range m₁ : Set ℕ).pi fun _ ↦ E))
        (({m₂} : Set ℕ) ×ˢ ((Finset.range m₂ : Set ℕ).pi fun _ ↦ E)) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    rintro ⟨m, g⟩ ⟨hm₁, _⟩ ⟨hm₂, _⟩
    exact hne (Eq.trans (Set.mem_singleton_iff.mp hm₁).symm (Set.mem_singleton_iff.mp hm₂))
  have hpre : {t | ∀ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ E} =
      rootChildPairMap ⁻¹' A := by rfl
  have hp_abs : |μp.real E| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ E) (measure_ne_top μp _)).trans_eq probReal_univ
  rw [hpre, ← map_measureReal_apply measurable_rootChildPairMap hAm]
  change ((gwEdgeWeightedMeasure χ pm1 p0 p1).map rootChildPairMap).real A =
    TauCeti.Probability.pgf id χ (μp.real E)
  rw [show rootChildPairMap = (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦
      (t.1 [], fun k : ℕ ↦ (t.2 [k], eraseRootWeight (shiftSubtree [k] t)))) from rfl,
    gwEdgeWeightedMeasure_map_root_pair χ hpm1 hp0 hp1 hsum]
  change (χ.prod (Measure.infinitePi fun _ : ℕ ↦ μp)).real A =
    TauCeti.Probability.pgf id χ (μp.real E)
  rw [Measure.real, hA_eq, measure_iUnion hdisj (fun m ↦ (measurableSet_singleton m).prod
    (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hE))]
  simp_rw [Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ ↦ hE), Finset.prod_const,
    Finset.card_range]
  rw [ENNReal.tsum_toReal_eq (fun m ↦ ENNReal.mul_ne_top (measure_ne_top χ _)
    (ENNReal.pow_ne_top (measure_ne_top μp _)))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
  exact (TauCeti.Probability.pgf_eq_tsum χ hp_abs).symm

/-- General one-step existential child-event probability identity for
`eraseRootWeight (shiftSubtree [k] t)`. -/
theorem gwEdgeWeightedMeasure_real_exists_childPair (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))} (hE : MeasurableSet E) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        {t | ∃ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ E} =
      1 - TauCeti.Probability.pgf id χ
        (1 - ((edgeWeightMeasure pm1 p0 p1).prod
          ((gwEdgeWeightedMeasure χ pm1 p0 p1).map eraseRootWeight)).real E) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  have hcompl_set : {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∃ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ E} =
      {t | ∀ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ Eᶜ}ᶜ := by
    ext t; simp
  rw [hcompl_set, probReal_compl_eq_one_sub (measurableSet_forall_childPair hE.compl),
    gwEdgeWeightedMeasure_real_forall_childPair χ hpm1 hp0 hp1 hsum hE.compl,
    probReal_compl_eq_one_sub hE]

/-- Real probability under `(edgeWeightMeasure pm1 p0 p1).prod P₀` of a measurable event `E`
whose fibers at weights `-1`, `0`, and `1` are `E_neg`, `E_zero`, and `E_pos`. -/
theorem prod_edgeWeightMeasure_real_cases {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {E : Set (ℤ × Ω)} {E_neg E_zero E_pos : Set Ω}
    (hneg : MeasurableSet E_neg) (hzero : MeasurableSet E_zero) (hpos : MeasurableSet E_pos)
    (hf_neg : ∀ s, (-1, s) ∈ E ↔ s ∈ E_neg)
    (hf_zero : ∀ s, (0, s) ∈ E ↔ s ∈ E_zero)
    (hf_pos : ∀ s, (1, s) ∈ E ↔ s ∈ E_pos) :
    ((edgeWeightMeasure pm1 p0 p1).prod P₀).real E =
      pm1 * P₀.real E_neg + p0 * P₀.real E_zero + p1 * P₀.real E_pos := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  let ν := edgeWeightMeasure pm1 p0 p1
  let U : Set (ℤ × Ω) :=
    (({-1} : Set ℤ) ×ˢ E_neg) ∪ (({0} : Set ℤ) ×ˢ E_zero) ∪ (({1} : Set ℤ) ×ˢ E_pos)
  have hae_fst : ∀ᵐ p : ℤ × Ω ∂(ν.prod P₀), p.1 ∈ ({-1, 0, 1} : Set ℤ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_edgeWeightMeasure_mem_neg_one_zero_one pm1 p0 p1)
  have hcongr : E =ᵐ[ν.prod P₀] U := by
    filter_upwards [hae_fst] with ⟨w, s⟩ hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    simp only [U, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
    rcases hw with rfl | rfl | rfl
    · constructor
      · intro h; exact Or.inl (Or.inl ⟨rfl, (hf_neg s).mp h⟩)
      · rintro ((⟨_, h⟩ | ⟨h0, _⟩) | ⟨h1, _⟩)
        · exact (hf_neg s).mpr h
        · norm_num at h0
        · norm_num at h1
    · constructor
      · intro h; exact Or.inl (Or.inr ⟨rfl, (hf_zero s).mp h⟩)
      · rintro ((⟨h1, _⟩ | ⟨_, h⟩) | ⟨h1, _⟩)
        · norm_num at h1
        · exact (hf_zero s).mpr h
        · norm_num at h1
    · constructor
      · intro h; exact Or.inr ⟨rfl, (hf_pos s).mp h⟩
      · rintro ((⟨h1, _⟩ | ⟨h0, _⟩) | ⟨_, h⟩)
        · norm_num at h1
        · norm_num at h0
        · exact (hf_pos s).mpr h
  have hd1 : Disjoint (({-1} : Set ℤ) ×ˢ E_neg) (({0} : Set ℤ) ×ˢ E_zero) :=
    Set.disjoint_left.mpr fun ⟨w, _⟩ h1 h2 ↦ by
      simp only [Set.mem_prod, Set.mem_singleton_iff] at h1 h2; linarith [h1.1, h2.1]
  have hd2 : Disjoint ((({-1} : Set ℤ) ×ˢ E_neg) ∪ (({0} : Set ℤ) ×ˢ E_zero))
      (({1} : Set ℤ) ×ˢ E_pos) :=
    Set.disjoint_left.mpr fun ⟨w, _⟩ h1 h2 ↦ by
      simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      rcases h1 with h1 | h1 <;> linarith [h1.1, h2.1]
  have hm1 : MeasurableSet (({-1} : Set ℤ) ×ˢ E_neg) := (measurableSet_singleton _).prod hneg
  have hm0 : MeasurableSet (({0} : Set ℤ) ×ˢ E_zero) := (measurableSet_singleton _).prod hzero
  have hm1p : MeasurableSet (({1} : Set ℤ) ×ˢ E_pos) := (measurableSet_singleton _).prod hpos
  rw [measureReal_congr hcongr]
  change (ν.prod P₀).real U = _
  rw [show U = (({-1} : Set ℤ) ×ˢ E_neg) ∪ (({0} : Set ℤ) ×ˢ E_zero) ∪
      (({1} : Set ℤ) ×ˢ E_pos) from rfl,
    measureReal_union hd2 hm1p, measureReal_union hd1 hm0,
    measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod]
  simp [ν, edgeWeightMeasure_real_neg_one hpm1, edgeWeightMeasure_real_zero hp0,
    edgeWeightMeasure_real_pos_one hp1]

/-- One-step universal child-event probability identity for `(t.2 [k], shiftSubtree [k] t)`
when `E` is measurable and invariant under `eraseRootWeight` in its subtree coordinate. -/
theorem gwEdgeWeightedMeasure_real_forall_child (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))} (hE : MeasurableSet E)
    (hE_inv : ∀ w t, (w, t) ∈ E ↔ (w, eraseRootWeight t) ∈ E) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        {t | ∀ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} =
      TauCeti.Probability.pgf id χ
        (pm1 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real {s | (-1, s) ∈ E} +
          p0 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real {s | (0, s) ∈ E} +
          p1 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real {s | (1, s) ∈ E}) := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let P := gwEdgeWeightedMeasure χ pm1 p0 p1
  have hset : {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∀ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} =
      {t | ∀ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ E} := by
    ext t; exact forall₂_congr fun k _ ↦ hE_inv (t.2 [k]) (shiftSubtree [k] t)
  have hm_neg : MeasurableSet {s | ((-1 : ℤ), s) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hm_zero : MeasurableSet {s | ((0 : ℤ), s) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hm_pos : MeasurableSet {s | ((1 : ℤ), s) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hr_neg : RootWeightInvariant {s | ((-1 : ℤ), s) ∈ E} := fun t ↦ hE_inv (-1) t
  have hr_zero : RootWeightInvariant {s | ((0 : ℤ), s) ∈ E} := fun t ↦ hE_inv 0 t
  have hr_pos : RootWeightInvariant {s | ((1 : ℤ), s) ∈ E} := fun t ↦ hE_inv 1 t
  rw [hset, gwEdgeWeightedMeasure_real_forall_childPair χ hpm1 hp0 hp1 hsum hE,
    prod_edgeWeightMeasure_real_cases (P.map eraseRootWeight) hpm1 hp0 hp1 hsum
      hm_neg hm_zero hm_pos (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl),
    gwEdgeWeightedMeasure_map_eraseRootWeight_real χ hm_neg hr_neg,
    gwEdgeWeightedMeasure_map_eraseRootWeight_real χ hm_zero hr_zero,
    gwEdgeWeightedMeasure_map_eraseRootWeight_real χ hm_pos hr_pos]

/-- One-step existential child-event probability identity for `(t.2 [k], shiftSubtree [k] t)`
when `E` is measurable and invariant under `eraseRootWeight` in its subtree coordinate. -/
theorem gwEdgeWeightedMeasure_real_exists_child (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ)))} (hE : MeasurableSet E)
    (hE_inv : ∀ w t, (w, t) ∈ E ↔ (w, eraseRootWeight t) ∈ E) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        {t | ∃ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} =
      1 - TauCeti.Probability.pgf id χ
        (1 - pm1 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real {s | (-1, s) ∈ E} -
          p0 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real {s | (0, s) ∈ E} -
          p1 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real {s | (1, s) ∈ E}) := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let P := gwEdgeWeightedMeasure χ pm1 p0 p1
  have hset : {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∃ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} =
      {t | ∃ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ E} := by
    ext t; exact exists_congr fun k ↦ and_congr_right fun _ ↦ hE_inv (t.2 [k]) (shiftSubtree [k] t)
  have hm_neg : MeasurableSet {s | ((-1 : ℤ), s) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hm_zero : MeasurableSet {s | ((0 : ℤ), s) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hm_pos : MeasurableSet {s | ((1 : ℤ), s) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hr_neg : RootWeightInvariant {s | ((-1 : ℤ), s) ∈ E} := fun t ↦ hE_inv (-1) t
  have hr_zero : RootWeightInvariant {s | ((0 : ℤ), s) ∈ E} := fun t ↦ hE_inv 0 t
  have hr_pos : RootWeightInvariant {s | ((1 : ℤ), s) ∈ E} := fun t ↦ hE_inv 1 t
  rw [hset, gwEdgeWeightedMeasure_real_exists_childPair χ hpm1 hp0 hp1 hsum hE,
    prod_edgeWeightMeasure_real_cases (P.map eraseRootWeight) hpm1 hp0 hp1 hsum
      hm_neg hm_zero hm_pos (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl),
    gwEdgeWeightedMeasure_map_eraseRootWeight_real χ hm_neg hr_neg,
    gwEdgeWeightedMeasure_map_eraseRootWeight_real χ hm_zero hr_zero,
    gwEdgeWeightedMeasure_map_eraseRootWeight_real χ hm_pos hr_pos]
  congr 2; ring

/-- One-step child-event generating-function recurrence for universal conditions along a nested
triple `S₁ ⊆ S₂ ⊆ S₃` of measurable `RootWeightInvariant` subtree events:
`P{∀ k < t.1 [], (s_k ∈ S₁) ∨ (s_k ∈ S₂ ∧ w_k ∈ {-1, 0}) ∨ (s_k ∈ S₃ ∧ w_k = -1)} =
G_χ(p₁ P(S₁) + p₀ P(S₂) + p_{-1} P(S₃))`. -/
theorem gwEdgeWeightedMeasure_real_forall_child_monotone (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {S₁ S₂ S₃ : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (hm₁ : MeasurableSet S₁) (hm₂ : MeasurableSet S₂) (hm₃ : MeasurableSet S₃)
    (hr₁ : RootWeightInvariant S₁) (hr₂ : RootWeightInvariant S₂) (hr₃ : RootWeightInvariant S₃)
    (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        {t | ∀ k < t.1 [],
          shiftSubtree [k] t ∈ S₁ ∨
          (shiftSubtree [k] t ∈ S₂ ∧ t.2 [k] ∈ ({-1, 0} : Set ℤ)) ∨
          (shiftSubtree [k] t ∈ S₃ ∧ t.2 [k] = -1)} =
      TauCeti.Probability.pgf id χ
        (p1 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real S₁ +
          p0 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real S₂ +
          pm1 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real S₃) := by
  let E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ))) :=
    {p | p.2 ∈ S₁ ∨ (p.2 ∈ S₂ ∧ p.1 ∈ ({-1, 0} : Set ℤ)) ∨ (p.2 ∈ S₃ ∧ p.1 = -1)}
  have hEm : MeasurableSet E :=
    (hm₁.preimage measurable_snd).union
      (((hm₂.preimage measurable_snd).inter
          ((measurableSet_singleton (-1) |>.union (measurableSet_singleton 0)).preimage
            measurable_fst)).union
        ((hm₃.preimage measurable_snd).inter
          ((measurableSet_singleton (-1)).preimage measurable_fst)))
  have hE_inv : ∀ w t, (w, t) ∈ E ↔ (w, eraseRootWeight t) ∈ E := fun w t ↦ by
    simp only [E, Set.mem_ofPred_eq]
    exact or_congr (hr₁ t) (or_congr (and_congr_left fun _ ↦ hr₂ t)
      (and_congr_left fun _ ↦ hr₃ t))
  have hf_neg : {s | ((-1 : ℤ), s) ∈ E} = S₃ := by
    ext s
    simp only [E, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
      and_true]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h₂₃ (h₁₂ h1)) (fun h2 ↦ h2.elim (fun h2' ↦ h₂₃ h2') id),
      fun hs ↦ Or.inr (Or.inr hs)⟩
  have hf_zero : {s | ((0 : ℤ), s) ∈ E} = S₂ := by
    ext s
    simp only [E, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hs1 | ⟨hs2, _⟩ | ⟨_, h0⟩)
      · exact h₁₂ hs1
      · exact hs2
      · norm_num at h0
    · intro hs2
      exact Or.inr (Or.inl ⟨hs2, Or.inr trivial⟩)
  have hf_pos : {s | ((1 : ℤ), s) ∈ E} = S₁ := by
    ext s
    simp only [E, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hs1 | ⟨_, h1⟩ | ⟨_, h1⟩)
      · exact hs1
      · rcases h1 with h1 | h1 <;> norm_num at h1
      · norm_num at h1
    · exact Or.inl
  have hset : {t : (List ℕ → ℕ) × (List ℕ → ℤ) | ∀ k < t.1 [],
      shiftSubtree [k] t ∈ S₁ ∨
      (shiftSubtree [k] t ∈ S₂ ∧ t.2 [k] ∈ ({-1, 0} : Set ℤ)) ∨
      (shiftSubtree [k] t ∈ S₃ ∧ t.2 [k] = -1)} =
      {t | ∀ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} := by rfl
  rw [hset, gwEdgeWeightedMeasure_real_forall_child χ hpm1 hp0 hp1 hsum hEm hE_inv,
    hf_neg, hf_zero, hf_pos]
  congr 1; ring

/-- One-step child-event generating-function recurrence for existential conditions along a nested
triple `T₁ ⊆ T₂ ⊆ T₃` of measurable `RootWeightInvariant` subtree events:
`P{∃ k < t.1 [], (s_k ∈ T₁) ∨ (s_k ∈ T₂ ∧ w_k ∈ {0, 1}) ∨ (s_k ∈ T₃ ∧ w_k = 1)} =
1 - G_χ(1 - p₁ P(T₃) - p₀ P(T₂) - p_{-1} P(T₁))`. -/
theorem gwEdgeWeightedMeasure_real_exists_child_monotone (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {T₁ T₂ T₃ : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (hm₁ : MeasurableSet T₁) (hm₂ : MeasurableSet T₂) (hm₃ : MeasurableSet T₃)
    (hr₁ : RootWeightInvariant T₁) (hr₂ : RootWeightInvariant T₂) (hr₃ : RootWeightInvariant T₃)
    (h₁₂ : T₁ ⊆ T₂) (h₂₃ : T₂ ⊆ T₃) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        {t | ∃ k < t.1 [],
          shiftSubtree [k] t ∈ T₁ ∨
          (shiftSubtree [k] t ∈ T₂ ∧ t.2 [k] ∈ ({0, 1} : Set ℤ)) ∨
          (shiftSubtree [k] t ∈ T₃ ∧ t.2 [k] = 1)} =
      1 - TauCeti.Probability.pgf id χ
        (1 - p1 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real T₃ -
          p0 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real T₂ -
          pm1 * (gwEdgeWeightedMeasure χ pm1 p0 p1).real T₁) := by
  let E : Set (ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ))) :=
    {p | p.2 ∈ T₁ ∨ (p.2 ∈ T₂ ∧ p.1 ∈ ({0, 1} : Set ℤ)) ∨ (p.2 ∈ T₃ ∧ p.1 = 1)}
  have hEm : MeasurableSet E :=
    (hm₁.preimage measurable_snd).union
      (((hm₂.preimage measurable_snd).inter
          ((measurableSet_singleton 0 |>.union (measurableSet_singleton 1)).preimage
            measurable_fst)).union
        ((hm₃.preimage measurable_snd).inter
          ((measurableSet_singleton 1).preimage measurable_fst)))
  have hE_inv : ∀ w t, (w, t) ∈ E ↔ (w, eraseRootWeight t) ∈ E := fun w t ↦ by
    simp only [E, Set.mem_ofPred_eq]
    exact or_congr (hr₁ t) (or_congr (and_congr_left fun _ ↦ hr₂ t)
      (and_congr_left fun _ ↦ hr₃ t))
  have hf_neg : {s | ((-1 : ℤ), s) ∈ E} = T₁ := by
    ext s
    simp only [E, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hs1 | ⟨_, h1⟩ | ⟨_, h1⟩)
      · exact hs1
      · rcases h1 with h1 | h1 <;> norm_num at h1
      · norm_num at h1
    · exact Or.inl
  have hf_zero : {s | ((0 : ℤ), s) ∈ E} = T₂ := by
    ext s
    simp only [E, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hs1 | ⟨hs2, _⟩ | ⟨_, h0⟩)
      · exact h₁₂ hs1
      · exact hs2
      · norm_num at h0
    · intro hs2
      exact Or.inr (Or.inl ⟨hs2, Or.inl trivial⟩)
  have hf_pos : {s | ((1 : ℤ), s) ∈ E} = T₃ := by
    ext s
    simp only [E, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, or_true,
      and_true]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h₂₃ (h₁₂ h1)) (fun h2 ↦ h2.elim (fun h2' ↦ h₂₃ h2') id),
      fun hs ↦ Or.inr (Or.inr hs)⟩
  have hset : {t : (List ℕ → ℕ) × (List ℕ → ℤ) | ∃ k < t.1 [],
      shiftSubtree [k] t ∈ T₁ ∨
      (shiftSubtree [k] t ∈ T₂ ∧ t.2 [k] ∈ ({0, 1} : Set ℤ)) ∨
      (shiftSubtree [k] t ∈ T₃ ∧ t.2 [k] = 1)} =
      {t | ∃ k < t.1 [], (t.2 [k], shiftSubtree [k] t) ∈ E} := by rfl
  rw [hset, gwEdgeWeightedMeasure_real_exists_child χ hpm1 hp0 hp1 hsum hEm hE_inv,
    hf_neg, hf_zero, hf_pos]
  congr 2; ring

/-- One-step universal child-event probability for factorized conditions
`t.2 [k] ∈ A ∧ shiftSubtree [k] t ∈ S`. -/
theorem gwEdgeWeightedMeasure_real_forall_child_and (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (A : Set ℤ) {S : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (hSm : MeasurableSet S) (hSr : RootWeightInvariant S) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        {t | ∀ k < t.1 [], t.2 [k] ∈ A ∧ shiftSubtree [k] t ∈ S} =
      TauCeti.Probability.pgf id χ
        ((edgeWeightMeasure pm1 p0 p1).real A *
          (gwEdgeWeightedMeasure χ pm1 p0 p1).real S) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  have hset : {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∀ k < t.1 [], t.2 [k] ∈ A ∧ shiftSubtree [k] t ∈ S} =
      {t | ∀ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ A ×ˢ S} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_prod]
    exact forall₂_congr fun k _ ↦ and_congr_right fun _ ↦ hSr (shiftSubtree [k] t)
  rw [hset, gwEdgeWeightedMeasure_real_forall_childPair χ hpm1 hp0 hp1 hsum
      (.prod .of_discrete hSm),
    measureReal_prod_prod, gwEdgeWeightedMeasure_map_eraseRootWeight_real χ hSm hSr]

/-- One-step existential child-event probability for factorized conditions
`t.2 [k] ∈ A ∧ shiftSubtree [k] t ∈ S`. -/
theorem gwEdgeWeightedMeasure_real_exists_child_and (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (A : Set ℤ) {S : Set ((List ℕ → ℕ) × (List ℕ → ℤ))}
    (hSm : MeasurableSet S) (hSr : RootWeightInvariant S) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        {t | ∃ k < t.1 [], t.2 [k] ∈ A ∧ shiftSubtree [k] t ∈ S} =
      1 - TauCeti.Probability.pgf id χ
        (1 - (edgeWeightMeasure pm1 p0 p1).real A *
          (gwEdgeWeightedMeasure χ pm1 p0 p1).real S) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  have hset : {t : (List ℕ → ℕ) × (List ℕ → ℤ) |
      ∃ k < t.1 [], t.2 [k] ∈ A ∧ shiftSubtree [k] t ∈ S} =
      {t | ∃ k < t.1 [], (t.2 [k], eraseRootWeight (shiftSubtree [k] t)) ∈ A ×ˢ S} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_prod]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ hSr (shiftSubtree [k] t)
  rw [hset, gwEdgeWeightedMeasure_real_exists_childPair χ hpm1 hp0 hp1 hsum
      (.prod .of_discrete hSm),
    measureReal_prod_prod, gwEdgeWeightedMeasure_map_eraseRootWeight_real χ hSm hSr]

end OneStepRecurrences

/-! ### Benchmark verification witnesses -/

section Witnesses

/-- Benchmark check on the deterministic binary tree `χ = Measure.dirac 2` with uniform
edge-weight probabilities `(1/3, 1/3, 1/3)`: the probability that every child edge of the root
has weight `-1` equals `(1/3)^2 = 1/9`. -/
theorem gwEdgeWeightedMeasure_dirac_two_all_neg_one :
    (gwEdgeWeightedMeasure (Measure.dirac 2) (1 / 3) (1 / 3) (1 / 3)).real
        {t | ∀ k < t.1 [], t.2 [k] = -1} = 1 / 9 := by
  have hset : {t : (List ℕ → ℕ) × (List ℕ → ℤ) | ∀ k < t.1 [], t.2 [k] = -1} =
      {t | ∀ k < t.1 [], t.2 [k] ∈ ({-1} : Set ℤ) ∧ shiftSubtree [k] t ∈ Set.univ} := by
    ext t; simp
  have := isProbabilityMeasure_gwEdgeWeightedMeasure (Measure.dirac 2)
    (pm1 := 1 / 3) (p0 := 1 / 3) (p1 := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [hset, gwEdgeWeightedMeasure_real_forall_child_and (Measure.dirac 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) {-1} MeasurableSet.univ
    rootWeightInvariant_univ,
    edgeWeightMeasure_real_neg_one (by norm_num), probReal_univ, mul_one,
    TauCeti.Probability.pgf_def, integral_dirac, id_eq]
  norm_num

/-- Benchmark check of `gwEdgeWeightedMeasure_real_exists_child_monotone` on a deterministic
binary tree `χ = Measure.dirac 2` with weights `(1/4, 1/2, 1/4)` and `T₁ = ∅ ⊆ T₂ = {s | s.1 []
= 0} ⊆ T₃ = Set.univ`. -/
theorem gwEdgeWeightedMeasure_dirac_two_exists_monotone_witness :
    let T₁ : Set ((List ℕ → ℕ) × (List ℕ → ℤ)) := ∅
    let T₂ : Set ((List ℕ → ℕ) × (List ℕ → ℤ)) := {s | s.1 [] = 0}
    let T₃ : Set ((List ℕ → ℕ) × (List ℕ → ℤ)) := Set.univ
    (gwEdgeWeightedMeasure (Measure.dirac 2) (1 / 4) (1 / 2) (1 / 4)).real
        {t | ∃ k < t.1 [],
          shiftSubtree [k] t ∈ T₁ ∨
          (shiftSubtree [k] t ∈ T₂ ∧ t.2 [k] ∈ ({0, 1} : Set ℤ)) ∨
          (shiftSubtree [k] t ∈ T₃ ∧ t.2 [k] = 1)} = 7 / 16 := by
  intro T₁ T₂ T₃
  have := isProbabilityMeasure_gwEdgeWeightedMeasure (Measure.dirac 2)
    (pm1 := 1 / 4) (p0 := 1 / 2) (p1 := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hm₂ : MeasurableSet T₂ :=
    (measurableSet_singleton 0).preimage ((measurable_pi_apply []).comp measurable_fst)
  have hr₂ : RootWeightInvariant T₂ := fun _ ↦ by simp [T₂, eraseRootWeight_def]
  have hP₂ : (gwEdgeWeightedMeasure (Measure.dirac 2) (1 / 4) (1 / 2) (1 / 4)).real T₂ = 0 := by
    have hev := isProbabilityMeasure_edgeWeightMeasure (pm1 := 1 / 4) (p0 := 1 / 2) (p1 := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hmap : (gwEdgeWeightedMeasure (Measure.dirac 2) (1 / 4) (1 / 2) (1 / 4)).map
        (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦ t.1 []) = Measure.dirac 2 := by
      have hcomp : (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦ t.1 []) =
          Prod.fst ∘ rootChildPairMap := by rfl
      rw [hcomp, ← Measure.map_map measurable_fst measurable_rootChildPairMap,
        show rootChildPairMap = (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦
          (t.1 [], fun k : ℕ ↦ (t.2 [k], eraseRootWeight (shiftSubtree [k] t)))) from rfl,
        gwEdgeWeightedMeasure_map_root_pair (Measure.dirac 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        Measure.map_fst_prod, measure_univ, one_smul]
    have hm_root : Measurable (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦ t.1 []) :=
      (measurable_pi_apply []).comp measurable_fst
    rw [show T₂ = (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦ t.1 []) ⁻¹' ({0} : Set ℕ) from rfl,
      ← map_measureReal_apply hm_root (measurableSet_singleton (0 : ℕ)), hmap]
    simp [Measure.real]
  rw [gwEdgeWeightedMeasure_real_exists_child_monotone (Measure.dirac 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    MeasurableSet.empty hm₂ MeasurableSet.univ
    rootWeightInvariant_empty hr₂ rootWeightInvariant_univ
    (Set.empty_subset _) (Set.subset_univ _),
    measureReal_empty, hP₂, probReal_univ, TauCeti.Probability.pgf_def, integral_dirac, id_eq]
  norm_num

end Witnesses

end Papers.arxiv_2406_00831
