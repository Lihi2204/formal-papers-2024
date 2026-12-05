module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Stability via resampling: statistical problems beyond the real line",
   arXiv:2405.09511v2, https://arxiv.org/abs/2405.09511v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09511.Defs
public import PaperLib.Statistics.Resampling.Bootstrap

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Bootstrap and Subbagging Resampling Schemes

This module formalizes the two canonical resampling schemes analyzed in Section 3.1 of Soloff,
Barber, and Willett (`arXiv:2405.09511`):

1. **Bootstrapping (`bootstrapResampling`)**: sampling `m` indices uniformly with replacement from
   `Fin n`, yielding `p_{𝒬_n} = 1 - (1 - 1 / n) ^ m`.
2. **Subbagging (`subbaggingResampling`)**: sampling `m` distinct indices uniformly without
   replacement from `Fin n`, yielding `p_{𝒬_n} = m / n`.
3. **Resampling family verification**: proofs of probability normalization, permutation symmetry,
   exact inclusion probabilities, nonpositive pairwise inclusion covariance, and leave-one-out
   conditioning compatibility for both schemes.

All results are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09511

section Helpers

private lemma uniformOn_real_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S E : Set α) (hS : S.Finite) :
    (uniformOn S).real E =
      (((hS.inter_of_left E).toFinset.card : ℕ) : ℝ) / ((hS.toFinset.card : ℕ) : ℝ) := by
  rw [measureReal_def, show uniformOn S = cond Measure.count S from rfl,
    cond_apply hS.measurableSet Measure.count E, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Measure.count_apply_finite' (hS.inter_of_left E) (hS.inter_of_left E).measurableSet,
    Measure.count_apply_finite' hS hS.measurableSet, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    mul_comm, ← div_eq_mul_inv]

private lemma map_uniformOn_of_bijOn {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {e : α → α} (he : Measurable e) {S : Set α}
    (hS : S.Finite) (hbij : Set.BijOn e S S) :
    (uniformOn S).map e = uniformOn S := by
  classical
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply he (measurableSet_singleton y),
    show uniformOn S = cond Measure.count S from rfl,
    cond_apply hS.measurableSet Measure.count (e ⁻¹' {y}),
    cond_apply hS.measurableSet Measure.count {y}]
  have hcard_pre : (S ∩ (e ⁻¹' {y})).ncard = (S ∩ {y}).ncard := by
    refine Set.ncard_congr (fun x _ ↦ e x) ?_ (fun _ _ hx₁ hx₂ h12 ↦ hbij.injOn hx₁.1 hx₂.1 h12) ?_
    · rintro x ⟨hxS, hxy⟩
      exact ⟨hbij.mapsTo hxS, hxy⟩
    · rintro z ⟨hzS, rfl⟩
      obtain ⟨x, hxS, rfl⟩ := hbij.surjOn hzS
      exact ⟨x, ⟨hxS, rfl⟩, rfl⟩
  rw [Measure.count_apply_finite' (hS.inter_of_left _) (hS.inter_of_left _).measurableSet,
    Measure.count_apply_finite' (hS.inter_of_left _) (hS.inter_of_left _).measurableSet,
    ← Set.ncard_eq_toFinset_card (S ∩ (e ⁻¹' {y})) (hS.inter_of_left _),
    ← Set.ncard_eq_toFinset_card (S ∩ {y}) (hS.inter_of_left _), hcard_pre]

/-- Convert an index tuple `k : Fin m → Fin n` into a resampling `Bag n`. -/
def tupleToBag {m n : ℕ} (k : Fin m → Fin n) : Bag n :=
  ⟨List.ofFn k⟩

@[simp]
lemma length_tupleToBag {m n : ℕ} (k : Fin m → Fin n) :
    (tupleToBag k).length = m := by
  simp [tupleToBag, Bag.length_def]

@[simp]
lemma mem_tupleToBag_iff {m n : ℕ} (k : Fin m → Fin n) (i : Fin n) :
    i ∈ tupleToBag k ↔ ∃ t : Fin m, k t = i := by
  simp [tupleToBag, Bag.mem_mk, List.mem_ofFn]

lemma mem_tupleToBag_iff_one_le_resampleCount {m n : ℕ} (k : Fin m → Fin n) (i : Fin n) :
    i ∈ tupleToBag k ↔ 1 ≤ ProbabilityTheory.resampleCount k i := by
  rw [mem_tupleToBag_iff, ProbabilityTheory.resampleCount_def, Nat.one_le_iff_ne_zero,
    Finset.card_ne_zero, Finset.filter_nonempty_iff]
  simp

lemma bagMap_tupleToBag {m n l : ℕ} (f : Fin n → Fin l) (k : Fin m → Fin n) :
    (tupleToBag k).map f = tupleToBag (f ∘ k) := by
  ext : 1
  simp [tupleToBag, Bag.map_def, List.map_ofFn]

lemma tupleToBag_injective {m n : ℕ} : Function.Injective (@tupleToBag m n) := by
  intro k₁ k₂ h
  exact List.ofFn_injective (congrArg Bag.entries h)

private lemma tupleToBag_of_entries {m n : ℕ} (r₀ : Bag n) (hlen : r₀.length = m) :
    tupleToBag
        (fun t : Fin m ↦ r₀.entries.get (t.cast (by simpa [Bag.length_def] using hlen.symm))) =
      r₀ := by
  ext : 1
  refine List.ext_getElem
    (by simpa [tupleToBag, Bag.length_def] using hlen.symm) fun j hj₁ hj₂ ↦ ?_
  simp only [tupleToBag, List.getElem_ofFn, List.get_eq_getElem]
  rfl

end Helpers

/-! ### 1. Bootstrapping (Sampling With Replacement) -/

section Bootstrap

/-- Bootstrap resampling distribution `𝒬_n` drawing `m` indices uniformly with replacement from
`Fin n`. -/
noncomputable def bootstrapResampling (m n : ℕ) : Measure (Bag n) :=
  (uniformOn (Set.univ : Set (Fin m → Fin n))).map tupleToBag

/-- For positive sample size `n + 1`, `bootstrapResampling m (n + 1)` is a probability measure. -/
instance isProbabilityMeasure_bootstrapResampling (m n : ℕ) :
    IsProbabilityMeasure (bootstrapResampling m (n + 1)) := by
  rw [bootstrapResampling]
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m → Fin (n + 1)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- `bootstrapResampling m (n + 1)` is invariant under permutations of `Fin (n + 1)`. -/
theorem bootstrapResampling_symm (m n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (bootstrapResampling m (n + 1)).map (Bag.map σ) = bootstrapResampling m (n + 1) := by
  let e : (Fin m → Fin (n + 1)) ≃ (Fin m → Fin (n + 1)) :=
    Equiv.piCongrRight fun _ : Fin m ↦ σ
  have hbij : Set.BijOn e Set.univ Set.univ :=
    ⟨fun _ _ ↦ Set.mem_univ _, e.injective.injOn, fun y _ ↦ ⟨e.symm y, Set.mem_univ _, by simp⟩⟩
  rw [bootstrapResampling,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hcomp : Bag.map σ ∘ tupleToBag = tupleToBag ∘ e := by
    funext k
    exact bagMap_tupleToBag σ k
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_uniformOn_of_bijOn (measurable_of_countable _) Set.finite_univ hbij]

/-- Coordinatewise inclusion probability under `bootstrapResampling m (n + 1)` equals
`1 - (1 - 1 / (n + 1)) ^ m`. -/
theorem bootstrapResampling_real_mem (m n : ℕ) (i : Fin (n + 1)) :
    (bootstrapResampling m (n + 1)).real {r : Bag (n + 1) | i ∈ r} =
      1 - (1 - ((n + 1 : ℕ) : ℝ)⁻¹) ^ m := by
  have hpre :
      tupleToBag ⁻¹' {r : Bag (n + 1) | i ∈ r} =
        {k : Fin m → Fin (n + 1) | 1 ≤ ProbabilityTheory.resampleCount k i} := by
    ext k
    exact mem_tupleToBag_iff_one_le_resampleCount k i
  rw [bootstrapResampling,
    map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete, hpre,
    ProbabilityTheory.measureReal_one_le_resampleCount_uniformOn]
  simp

/-- Expected inclusion fraction `p_{𝒬_{n+1}} = 1 - (1 - 1 / (n + 1)) ^ m` for bootstrap
resampling. -/
theorem inclusionProb_bootstrapResampling (m n : ℕ) :
    inclusionProb (bootstrapResampling m (n + 1)) =
      1 - (1 - ((n + 1 : ℕ) : ℝ)⁻¹) ^ m := by
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [inclusionProb_def]
  simp_rw [bootstrapResampling_real_mem, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn_ne]

/-- For sample size `n + 2 ≥ 2`, bootstrap resampling satisfies `p_{𝒬_{n+2}} < 1`. -/
theorem inclusionProb_bootstrapResampling_lt_one (m n : ℕ) :
    inclusionProb (bootstrapResampling m (n + 2)) < 1 := by
  rw [inclusionProb_bootstrapResampling]
  have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hlt : ((n + 2 : ℕ) : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast (by omega : 1 < n + 2)
  have hpow : 0 < (1 - ((n + 2 : ℕ) : ℝ)⁻¹) ^ m := pow_pos (sub_pos.mpr hlt) m
  linarith

/-- Nonpositive pairwise inclusion covariance for `bootstrapResampling m (n + 1)`. -/
theorem bootstrapResampling_nonpos_cov (m n : ℕ) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (bootstrapResampling m (n + 1)).real
        ({r : Bag (n + 1) | i ∈ r} ∩ {r : Bag (n + 1) | j ∈ r}) ≤
      inclusionProb (bootstrapResampling m (n + 1)) ^ 2 := by
  let μ : Measure (Fin m → Fin (n + 1)) := uniformOn Set.univ
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let A : Set (Fin m → Fin (n + 1)) := {k | i ∈ tupleToBag k}
  let B : Set (Fin m → Fin (n + 1)) := {k | j ∈ tupleToBag k}
  have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
  have hB_meas : MeasurableSet B := MeasurableSet.of_discrete
  have hpre : tupleToBag ⁻¹' ({r : Bag (n + 1) | i ∈ r} ∩ {r : Bag (n + 1) | j ∈ r}) = A ∩ B :=
    rfl
  rw [inclusionProb_bootstrapResampling, bootstrapResampling,
    map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete, hpre]
  have hA_real : μ.real A = 1 - (1 - ((n + 1 : ℕ) : ℝ)⁻¹) ^ m := by
    have hmem := bootstrapResampling_real_mem m n i
    rw [bootstrapResampling,
      map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete] at hmem
    exact hmem
  have hB_real : μ.real B = 1 - (1 - ((n + 1 : ℕ) : ℝ)⁻¹) ^ m := by
    have hmem := bootstrapResampling_real_mem m n j
    rw [bootstrapResampling,
      map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete] at hmem
    exact hmem
  have hAB_compl : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := Set.compl_union A B
  let F_ab : Finset (Fin m → Fin (n + 1)) :=
    Fintype.piFinset fun _ : Fin m ↦ (Finset.univ.erase i).erase j
  have hAcBc_set : Aᶜ ∩ Bᶜ = (F_ab : Set (Fin m → Fin (n + 1))) := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, A, B, F_ab, Set.mem_ofPred_eq,
      mem_tupleToBag_iff, not_exists, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · intro h t
      exact ⟨(h.2 t), (h.1 t)⟩
    · intro h
      exact ⟨fun t ↦ (h t).2, fun t ↦ (h t).1⟩
  have hcard_erase : ((Finset.univ.erase i).erase j : Finset (Fin (n + 1))).card = n - 1 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hn_ge_one : 1 ≤ n := by
    have hcard_ge_two : 2 ≤ Fintype.card (Fin (n + 1)) :=
      Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    simp at hcard_ge_two
    omega
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hAcBc_real : μ.real (Aᶜ ∩ Bᶜ) = (1 - 2 * ((n + 1 : ℕ) : ℝ)⁻¹) ^ m := by
    rw [hAcBc_set]
    exact (uniformOn_real_of_finite Set.univ (F_ab : Set (Fin m → Fin (n + 1)))
      Set.finite_univ).trans (by
    have hcard_inter :
        ((Set.finite_univ.inter_of_left (F_ab : Set (Fin m → Fin (n + 1)))).toFinset.card : ℝ) =
          (((n - 1 : ℕ) : ℝ) ^ m) := by
      have hfin : (Set.finite_univ.inter_of_left (F_ab : Set (Fin m → Fin (n + 1)))).toFinset =
          F_ab := by
        ext k; simp
      rw [hfin]
      simp [F_ab, hcard_erase]
    have hcard_univ :
        ((Set.finite_univ : (Set.univ : Set (Fin m → Fin (n + 1))).Finite).toFinset.card : ℝ) =
          (((n + 1 : ℕ) : ℝ) ^ m) := by
      have hfin : (Set.finite_univ : (Set.univ : Set (Fin m → Fin (n + 1))).Finite).toFinset =
          Finset.univ := by ext k; simp
      rw [hfin]
      simp
    rw [hcard_inter, hcard_univ, ← div_pow]
    congr 1
    have hsub : ((n - 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - 2 := by
      have : (n - 1) + 2 = n + 1 := by omega
      have hcast : (((n - 1) + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := congrArg Nat.cast this
      have hn1_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      push_cast at hcast
      linarith
    rw [hsub]
    field_simp [hn_ne])
  have h_ie : μ.real (A ∩ B) = μ.real A + μ.real B - (1 - μ.real (Aᶜ ∩ Bᶜ)) := by
    have h1 : μ.real (A ∪ B) + μ.real (A ∩ B) = μ.real A + μ.real B := by
      rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_union_add_inter A hB_meas]
    have h2 : μ.real (A ∪ B) = 1 - μ.real (Aᶜ ∩ Bᶜ) := by
      have hc := probReal_compl_eq_one_sub (μ := μ) (hA_meas.union hB_meas)
      rw [hAB_compl] at hc
      linarith
    linarith
  rw [h_ie, hA_real, hB_real, hAcBc_real]
  set p₀ : ℝ := 1 - ((n + 1 : ℕ) : ℝ)⁻¹
  have hbase_nonneg : 0 ≤ 1 - 2 * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hle : 2 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
    rw [sub_nonneg, mul_inv_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))]
    linarith
  have hbase_le : 1 - 2 * ((n + 1 : ℕ) : ℝ)⁻¹ ≤ p₀ ^ 2 := by
    dsimp [p₀]
    nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ)⁻¹)]
  have hpow_le : (1 - 2 * ((n + 1 : ℕ) : ℝ)⁻¹) ^ m ≤ (p₀ ^ 2) ^ m :=
    pow_le_pow_left₀ hbase_nonneg hbase_le m
  have hp₀_sq : (p₀ ^ 2) ^ m = (p₀ ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  linarith

/-- Leave-one-out conditioning compatibility for `bootstrapResampling`. -/
theorem bootstrapResampling_loo_compat (m n : ℕ) (S : Set (Bag (n + 1))) :
    (bootstrapResampling m (n + 2)).real
        ((Bag.map Fin.castSucc '' S) ∩ {r : Bag (n + 2) | Fin.last (n + 1) ∉ r}) =
      (1 - inclusionProb (bootstrapResampling m (n + 2))) *
        (bootstrapResampling m (n + 1)).real S := by
  classical
  let μ₂ : Measure (Fin m → Fin (n + 2)) := uniformOn Set.univ
  let μ₁ : Measure (Fin m → Fin (n + 1)) := uniformOn Set.univ
  let E₂ : Set (Fin m → Fin (n + 2)) :=
    tupleToBag ⁻¹' ((Bag.map Fin.castSucc '' S) ∩ {r : Bag (n + 2) | Fin.last (n + 1) ∉ r})
  let E₁ : Set (Fin m → Fin (n + 1)) := tupleToBag ⁻¹' S
  let φ : (Fin m → Fin (n + 1)) → (Fin m → Fin (n + 2)) := fun k₀ ↦ Fin.castSucc ∘ k₀
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    funext fun t ↦ Fin.castSucc_injective (n + 1) (congrFun hab t)
  have hE₂_eq : E₂ = φ '' E₁ := by
    ext k
    simp only [E₂, E₁, φ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq,
      mem_tupleToBag_iff, not_exists]
    constructor
    · rintro ⟨⟨r₀, hr₀S, hr₀eq⟩, _⟩
      have hlen : r₀.length = m := by
        have := congrArg Bag.length hr₀eq
        simpa using this
      let k₀ : Fin m → Fin (n + 1) :=
        fun t ↦ r₀.entries.get (t.cast (by simpa [Bag.length_def] using hlen.symm))
      have hbag_k₀ : tupleToBag k₀ = r₀ := tupleToBag_of_entries r₀ hlen
      refine ⟨k₀, ?_, ?_⟩
      · rwa [hbag_k₀]
      · have hmap_eq : tupleToBag (Fin.castSucc ∘ k₀) = tupleToBag k := by
          rw [← bagMap_tupleToBag, hbag_k₀, hr₀eq]
        exact tupleToBag_injective hmap_eq
    · rintro ⟨k₀, hk₀S, rfl⟩
      refine ⟨⟨tupleToBag k₀, hk₀S, bagMap_tupleToBag Fin.castSucc k₀⟩, fun t ht ↦ ?_⟩
      exact Fin.castSucc_ne_last (k₀ t) ht
  have hcard_E₂ :
      (Set.finite_univ.inter_of_left E₂).toFinset.card =
        (Set.finite_univ.inter_of_left E₁).toFinset.card := by
    have hfin_eq :
        (Set.finite_univ.inter_of_left E₂).toFinset =
          (Set.finite_univ.inter_of_left E₁).toFinset.image φ := by
      ext k
      simp [hE₂_eq, E₁]
    rw [hfin_eq, Finset.card_image_of_injective _ hφ_inj]
  have hn₂_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos _).ne'
  have hn₁_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos _).ne'
  rw [bootstrapResampling, bootstrapResampling,
    map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  change μ₂.real E₂ = (1 - inclusionProb (bootstrapResampling m (n + 2))) * μ₁.real E₁
  rw [uniformOn_real_of_finite Set.univ E₂ Set.finite_univ,
    uniformOn_real_of_finite Set.univ E₁ Set.finite_univ,
    hcard_E₂, inclusionProb_bootstrapResampling]
  have huniv₂ :
      ((Set.finite_univ : (Set.univ : Set (Fin m → Fin (n + 2))).Finite).toFinset.card : ℝ) =
        ((n + 2 : ℕ) : ℝ) ^ m := by
    have hfin : (Set.finite_univ : (Set.univ : Set (Fin m → Fin (n + 2))).Finite).toFinset =
        Finset.univ := by ext k; simp
    rw [hfin]; simp
  have huniv₁ :
      ((Set.finite_univ : (Set.univ : Set (Fin m → Fin (n + 1))).Finite).toFinset.card : ℝ) =
        ((n + 1 : ℕ) : ℝ) ^ m := by
    have hfin : (Set.finite_univ : (Set.univ : Set (Fin m → Fin (n + 1))).Finite).toFinset =
        Finset.univ := by ext k; simp
    rw [hfin]; simp
  rw [huniv₂, huniv₁]
  have hratio : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) = 1 - ((n + 2 : ℕ) : ℝ)⁻¹ := by
    field_simp [hn₂_ne]
    push_cast
    ring
  rw [sub_sub_cancel, ← hratio, div_pow]
  field_simp [hn₁_ne, hn₂_ne]

end Bootstrap

/-! ### 2. Subbagging (Sampling Without Replacement) -/

section Subbagging

/-- Subbagging resampling distribution `𝒬_n` drawing `m` distinct indices uniformly without
replacement from `Fin n`. -/
noncomputable def subbaggingResampling (m n : ℕ) : Measure (Bag n) :=
  (uniformOn {k : Fin m → Fin n | Function.Injective k}).map tupleToBag

/-- For `m ≤ n + 1`, `subbaggingResampling m (n + 1)` is a probability measure. -/
theorem isProbabilityMeasure_subbaggingResampling {m n : ℕ} (hm : m ≤ n + 1) :
    IsProbabilityMeasure (subbaggingResampling m (n + 1)) := by
  rw [subbaggingResampling]
  have hne : {k : Fin m → Fin (n + 1) | Function.Injective k}.Nonempty :=
    ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  let _ : IsProbabilityMeasure (uniformOn {k : Fin m → Fin (n + 1) | Function.Injective k}) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) hne
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- `subbaggingResampling m (n + 1)` is invariant under permutations of `Fin (n + 1)`. -/
theorem subbaggingResampling_symm (m n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (subbaggingResampling m (n + 1)).map (Bag.map σ) = subbaggingResampling m (n + 1) := by
  let S_inj : Set (Fin m → Fin (n + 1)) := {k | Function.Injective k}
  let e : (Fin m → Fin (n + 1)) ≃ (Fin m → Fin (n + 1)) :=
    Equiv.piCongrRight fun _ : Fin m ↦ σ
  have hbij : Set.BijOn e S_inj S_inj := by
    refine ⟨fun k hk ↦ σ.injective.comp hk, e.injective.injOn, fun k hk ↦ ?_⟩
    refine ⟨σ.symm ∘ k, σ.symm.injective.comp hk, ?_⟩
    ext t
    simp [e]
  rw [subbaggingResampling,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hcomp : Bag.map σ ∘ tupleToBag = tupleToBag ∘ e := by
    funext k
    exact bagMap_tupleToBag σ k
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_uniformOn_of_bijOn (measurable_of_countable _) (Set.toFinite S_inj) hbij]

private lemma subbaggingResampling_real_mem_eq_of_symm (m n : ℕ) (i j : Fin (n + 1)) :
    (subbaggingResampling m (n + 1)).real {r : Bag (n + 1) | i ∈ r} =
      (subbaggingResampling m (n + 1)).real {r : Bag (n + 1) | j ∈ r} := by
  let σ := Equiv.swap i j
  have hpre : (Bag.map σ) ⁻¹' {r : Bag (n + 1) | j ∈ r} = {r : Bag (n + 1) | i ∈ r} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bag.mem_map]
    constructor
    · rintro ⟨k, hk, hσ⟩
      have hk_eq : k = i := σ.injective (by simpa [σ] using hσ)
      rwa [← hk_eq]
    · intro hi
      exact ⟨i, hi, by simp [σ]⟩
  calc (subbaggingResampling m (n + 1)).real {r : Bag (n + 1) | i ∈ r}
      = (subbaggingResampling m (n + 1)).real ((Bag.map σ) ⁻¹' {r : Bag (n + 1) | j ∈ r}) := by
        rw [hpre]
    _ = ((subbaggingResampling m (n + 1)).map (Bag.map σ)).real {r : Bag (n + 1) | j ∈ r} := by
        rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    _ = (subbaggingResampling m (n + 1)).real {r : Bag (n + 1) | j ∈ r} := by
        rw [subbaggingResampling_symm]

/-- Coordinatewise inclusion probability under `subbaggingResampling m (n + 1)` (`m ≤ n + 1`)
equals `m / (n + 1)`. -/
theorem subbaggingResampling_real_mem {m n : ℕ} (hm : m ≤ n + 1) (i : Fin (n + 1)) :
    (subbaggingResampling m (n + 1)).real {r : Bag (n + 1) | i ∈ r} =
      (m : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  let _ := isProbabilityMeasure_subbaggingResampling hm
  let I : Set (Fin m → Fin (n + 1)) := {k | Function.Injective k}
  let μ : Measure (Fin m → Fin (n + 1)) := uniformOn I
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  have hsum :
      ∑ l : Fin (n + 1), (subbaggingResampling m (n + 1)).real {r : Bag (n + 1) | l ∈ r} =
        (m : ℝ) := by
    have hterm : ∀ l : Fin (n + 1),
        (subbaggingResampling m (n + 1)).real {r : Bag (n + 1) | l ∈ r} =
          ∫ k, ({k : Fin m → Fin (n + 1) | l ∈ tupleToBag k}.indicator (fun _ ↦ (1 : ℝ)) k) ∂μ := by
      intro l
      rw [subbaggingResampling,
        map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,
        integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    simp_rw [hterm]
    rw [← integral_finsetSum Finset.univ (fun l _ ↦
      (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete)]
    have hae :
        ∀ᵐ k ∂μ,
          ∑ l : Fin (n + 1),
              {k : Fin m → Fin (n + 1) | l ∈ tupleToBag k}.indicator (fun _ ↦ (1 : ℝ)) k =
            (m : ℝ) := by
      rw [ae_iff]
      have hsub :
          {k : Fin m → Fin (n + 1) |
              ¬(∑ l : Fin (n + 1),
                  {k : Fin m → Fin (n + 1) | l ∈ tupleToBag k}.indicator (fun _ ↦ (1 : ℝ)) k =
                (m : ℝ))} ⊆ Iᶜ := by
        intro k hk hkinj
        simp only [Set.mem_ofPred_eq] at hk
        apply hk
        have hcard_eq :
            (Finset.univ.filter fun l : Fin (n + 1) ↦ l ∈ tupleToBag k).card = m := by
          have hset_eq :
              (Finset.univ.filter fun l : Fin (n + 1) ↦ l ∈ tupleToBag k) =
                Finset.univ.image k := by
            ext l; simp
          rw [hset_eq, Finset.card_image_of_injective _ hkinj, Finset.card_univ, Fintype.card_fin]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole, Nat.cast_inj]
        exact hcard_eq
      refine measure_mono_null hsub ?_
      rw [show μ = cond Measure.count I from rfl,
        cond_apply (Set.toFinite I).measurableSet Measure.count _,
        Set.inter_compl_self, measure_empty, mul_zero]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hconst : ∀ l : Fin (n + 1),
      (subbaggingResampling m (n + 1)).real {r : Bag (n + 1) | l ∈ r} =
        (subbaggingResampling m (n + 1)).real {r : Bag (n + 1) | i ∈ r} :=
    fun l ↦ subbaggingResampling_real_mem_eq_of_symm m n l i
  rw [Finset.sum_congr rfl (fun l _ ↦ hconst l), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [eq_div_iff hn_ne, mul_comm]
  exact hsum

/-- Expected inclusion fraction `p_{𝒬_{n+1}} = m / (n + 1)` for subbagging (`m ≤ n + 1`). -/
theorem inclusionProb_subbaggingResampling {m n : ℕ} (hm : m ≤ n + 1) :
    inclusionProb (subbaggingResampling m (n + 1)) = (m : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [inclusionProb_def]
  simp_rw [subbaggingResampling_real_mem hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn_ne]

/-- For `m < n + 1`, subbagging satisfies `p_{𝒬_{n+1}} < 1`. -/
theorem inclusionProb_subbaggingResampling_lt_one {m n : ℕ} (hm : m < n + 1) :
    inclusionProb (subbaggingResampling m (n + 1)) < 1 := by
  rw [inclusionProb_subbaggingResampling hm.le,
    div_lt_one (Nat.cast_pos.mpr (Nat.succ_pos n))]
  exact_mod_cast hm

private lemma subbaggingResampling_pair_mem_eq_of_symm (m n : ℕ)
    {i₁ j₁ i₂ j₂ : Fin (n + 1)} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    (subbaggingResampling m (n + 1)).real
        ({r : Bag (n + 1) | i₁ ∈ r} ∩ {r : Bag (n + 1) | j₁ ∈ r}) =
      (subbaggingResampling m (n + 1)).real
        ({r : Bag (n + 1) | i₂ ∈ r} ∩ {r : Bag (n + 1) | j₂ ∈ r}) := by
  let e₁ : Fin 2 ↪ Fin (n + 1) :=
    ⟨![i₁, j₁], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all⟩
  let e₂ : Fin 2 ↪ Fin (n + 1) :=
    ⟨![i₂, j₂], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e₁ e₂ e₁.injective e₂.injective
  have hσi : σ i₁ = i₂ := hσ 0
  have hσj : σ j₁ = j₂ := hσ 1
  have hpre :
      (Bag.map σ) ⁻¹' ({r : Bag (n + 1) | i₂ ∈ r} ∩ {r : Bag (n + 1) | j₂ ∈ r}) =
        {r : Bag (n + 1) | i₁ ∈ r} ∩ {r : Bag (n + 1) | j₁ ∈ r} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Bag.mem_map]
    constructor
    · rintro ⟨⟨a, ha, hσa⟩, ⟨b, hb, hσb⟩⟩
      refine ⟨?_, ?_⟩
      · have : a = i₁ := σ.injective (hσa.trans hσi.symm)
        rwa [← this]
      · have : b = j₁ := σ.injective (hσb.trans hσj.symm)
        rwa [← this]
    · rintro ⟨hi, hj⟩
      exact ⟨⟨i₁, hi, hσi⟩, ⟨j₁, hj, hσj⟩⟩
  calc (subbaggingResampling m (n + 1)).real
          ({r : Bag (n + 1) | i₁ ∈ r} ∩ {r : Bag (n + 1) | j₁ ∈ r})
      = (subbaggingResampling m (n + 1)).real
          ((Bag.map σ) ⁻¹' ({r : Bag (n + 1) | i₂ ∈ r} ∩ {r : Bag (n + 1) | j₂ ∈ r})) := by
        rw [hpre]
    _ = ((subbaggingResampling m (n + 1)).map (Bag.map σ)).real
          ({r : Bag (n + 1) | i₂ ∈ r} ∩ {r : Bag (n + 1) | j₂ ∈ r}) := by
        rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    _ = (subbaggingResampling m (n + 1)).real
          ({r : Bag (n + 1) | i₂ ∈ r} ∩ {r : Bag (n + 1) | j₂ ∈ r}) := by
        rw [subbaggingResampling_symm]

/-- Nonpositive pairwise inclusion covariance for `subbaggingResampling m (n + 1)` (`m ≤ n + 1`). -/
theorem subbaggingResampling_nonpos_cov {m n : ℕ} (hm : m ≤ n + 1) (i j : Fin (n + 1))
    (hij : i ≠ j) :
    (subbaggingResampling m (n + 1)).real
        ({r : Bag (n + 1) | i ∈ r} ∩ {r : Bag (n + 1) | j ∈ r}) ≤
      inclusionProb (subbaggingResampling m (n + 1)) ^ 2 := by
  let _ := isProbabilityMeasure_subbaggingResampling hm
  let I : Set (Fin m → Fin (n + 1)) := {k | Function.Injective k}
  let μ : Measure (Fin m → Fin (n + 1)) := uniformOn I
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  let q₁₂ : ℝ :=
    (subbaggingResampling m (n + 1)).real
      ({r : Bag (n + 1) | i ∈ r} ∩ {r : Bag (n + 1) | j ∈ r})
  have hsum :
      ∑ a : Fin (n + 1), ∑ b ∈ Finset.univ.erase a,
          (subbaggingResampling m (n + 1)).real
            ({r : Bag (n + 1) | a ∈ r} ∩ {r : Bag (n + 1) | b ∈ r}) =
        (m : ℝ) * ((m : ℝ) - 1) := by
    have hterm : ∀ (a b : Fin (n + 1)),
        (subbaggingResampling m (n + 1)).real
            ({r : Bag (n + 1) | a ∈ r} ∩ {r : Bag (n + 1) | b ∈ r}) =
          ∫ k, ({k : Fin m → Fin (n + 1) | a ∈ tupleToBag k ∧ b ∈ tupleToBag k}.indicator
            (fun _ ↦ (1 : ℝ)) k) ∂μ := by
      intro a b
      rw [subbaggingResampling,
        map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,
        integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    simp_rw [hterm]
    have hinner_int : ∀ a : Fin (n + 1),
        (∑ b ∈ Finset.univ.erase a,
            ∫ k, ({k : Fin m → Fin (n + 1) | a ∈ tupleToBag k ∧ b ∈ tupleToBag k}.indicator
              (fun _ ↦ (1 : ℝ)) k) ∂μ) =
          ∫ k, (∑ b ∈ Finset.univ.erase a,
              {k : Fin m → Fin (n + 1) | a ∈ tupleToBag k ∧ b ∈ tupleToBag k}.indicator
                (fun _ ↦ (1 : ℝ)) k) ∂μ := fun a ↦
      (integral_finsetSum _ fun b _ ↦
        (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete).symm
    simp_rw [hinner_int]
    rw [← integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦
        (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete]
    have hae :
        ∀ᵐ k ∂μ,
          ∑ a : Fin (n + 1), ∑ b ∈ Finset.univ.erase a,
              {k : Fin m → Fin (n + 1) | a ∈ tupleToBag k ∧ b ∈ tupleToBag k}.indicator
                (fun _ ↦ (1 : ℝ)) k =
            (m : ℝ) * ((m : ℝ) - 1) := by
      rw [ae_iff]
      have hsub :
          {k : Fin m → Fin (n + 1) |
              ¬(∑ a : Fin (n + 1), ∑ b ∈ Finset.univ.erase a,
                  {k : Fin m → Fin (n + 1) | a ∈ tupleToBag k ∧ b ∈ tupleToBag k}.indicator
                    (fun _ ↦ (1 : ℝ)) k =
                (m : ℝ) * ((m : ℝ) - 1))} ⊆ Iᶜ := by
        intro k hk hk_inj
        simp only [Set.mem_ofPred_eq] at hk
        apply hk
        let S_k : Finset (Fin (n + 1)) := Finset.univ.image k
        have hcard_Sk : S_k.card = m := by
          rw [Finset.card_image_of_injective _ hk_inj, Finset.card_univ, Fintype.card_fin]
        have hinner : ∀ a : Fin (n + 1),
            (∑ b ∈ Finset.univ.erase a,
                {k : Fin m → Fin (n + 1) | a ∈ tupleToBag k ∧ b ∈ tupleToBag k}.indicator
                  (fun _ ↦ (1 : ℝ)) k) =
              if a ∈ S_k then ((m - 1 : ℕ) : ℝ) else 0 := by
          intro a
          by_cases ha : a ∈ S_k
          · have ha_bag : a ∈ tupleToBag k := by simpa [S_k] using ha
            have hcard_b :
                ((Finset.univ.erase a).filter fun b ↦ b ∈ tupleToBag k).card = m - 1 := by
              have hset_b :
                  ((Finset.univ.erase a).filter fun b ↦ b ∈ tupleToBag k) = S_k.erase a := by
                ext b
                simp [S_k]
              rw [hset_b, Finset.card_erase_of_mem ha, hcard_Sk]
            simp only [ha, ↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq, ha_bag, true_and,
              Finset.sum_boole, Nat.cast_inj]
            exact hcard_b
          · have ha_not_ex : ¬∃ t : Fin m, k t = a := by simpa [S_k] using ha
            simp [ha, ha_not_ex]
        simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard_Sk,
          nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp
        · have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hm_pos
          rw [hm_sub]
      refine measure_mono_null hsub ?_
      rw [show μ = cond Measure.count I from rfl,
        cond_apply (Set.toFinite I).measurableSet Measure.count _,
        Set.inter_compl_self, measure_empty, mul_zero]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hconst :
      ∑ a : Fin (n + 1), ∑ b ∈ Finset.univ.erase a,
          (subbaggingResampling m (n + 1)).real
            ({r : Bag (n + 1) | a ∈ r} ∩ {r : Bag (n + 1) | b ∈ r}) =
        ((n + 1 : ℕ) : ℝ) * (n : ℝ) * q₁₂ := by
    have hinner : ∀ a : Fin (n + 1),
        (∑ b ∈ Finset.univ.erase a,
            (subbaggingResampling m (n + 1)).real
              ({r : Bag (n + 1) | a ∈ r} ∩ {r : Bag (n + 1) | b ∈ r})) =
          (n : ℝ) * q₁₂ := by
      intro a
      rw [Finset.sum_congr rfl fun b hb ↦
        subbaggingResampling_pair_mem_eq_of_symm m n (Finset.ne_of_mem_erase hb).symm hij]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hq_eq : ((n + 1 : ℕ) : ℝ) * (n : ℝ) * q₁₂ = (m : ℝ) * ((m : ℝ) - 1) :=
    hconst.symm.trans hsum
  have hn_ge_one : 1 ≤ n := by
    have hcard_ge_two : 2 ≤ Fintype.card (Fin (n + 1)) :=
      Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    simp at hcard_ge_two
    omega
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [inclusionProb_subbaggingResampling hm, div_pow]
  change q₁₂ ≤ (m : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2
  have hq₁₂_val : q₁₂ = (m : ℝ) * ((m : ℝ) - 1) / (((n + 1 : ℕ) : ℝ) * (n : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hn1_pos.ne' hn_pos.ne')]
    linarith
  rw [hq₁₂_val, div_le_div_iff₀ (mul_pos hn1_pos hn_pos) (sq_pos_of_pos hn1_pos)]
  have hm_le : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hm
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn1_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hdiff_nonneg :
      0 ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) * (((n + 1 : ℕ) : ℝ) - (m : ℝ))) :=
    mul_nonneg hn1_pos.le (mul_nonneg hm_nonneg (sub_nonneg.mpr hm_le))
  have h_alg :
      (m : ℝ) * ((m : ℝ) - 1) * ((n + 1 : ℕ) : ℝ) ^ 2 -
        (m : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) * (n : ℝ)) =
      -(((n + 1 : ℕ) : ℝ) * ((m : ℝ) * (((n + 1 : ℕ) : ℝ) - (m : ℝ)))) := by
    rw [hn1_eq]
    ring
  linarith

/-- Leave-one-out conditioning compatibility for `subbaggingResampling` (`m ≤ n + 1`). -/
theorem subbaggingResampling_loo_compat {m n : ℕ} (hm : m ≤ n + 1) (S : Set (Bag (n + 1))) :
    (subbaggingResampling m (n + 2)).real
        ((Bag.map Fin.castSucc '' S) ∩ {r : Bag (n + 2) | Fin.last (n + 1) ∉ r}) =
      (1 - inclusionProb (subbaggingResampling m (n + 2))) *
        (subbaggingResampling m (n + 1)).real S := by
  classical
  let I₂ : Set (Fin m → Fin (n + 2)) := {k | Function.Injective k}
  let I₁ : Set (Fin m → Fin (n + 1)) := {k | Function.Injective k}
  let E₂ : Set (Fin m → Fin (n + 2)) :=
    tupleToBag ⁻¹' ((Bag.map Fin.castSucc '' S) ∩ {r : Bag (n + 2) | Fin.last (n + 1) ∉ r})
  let E₁ : Set (Fin m → Fin (n + 1)) := tupleToBag ⁻¹' S
  let φ : (Fin m → Fin (n + 1)) → (Fin m → Fin (n + 2)) := fun k₀ ↦ Fin.castSucc ∘ k₀
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    funext fun t ↦ Fin.castSucc_injective (n + 1) (congrFun hab t)
  have hE₂_eq : E₂ = φ '' E₁ := by
    ext k
    simp only [E₂, E₁, φ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq,
      mem_tupleToBag_iff, not_exists]
    constructor
    · rintro ⟨⟨r₀, hr₀S, hr₀eq⟩, _⟩
      have hlen : r₀.length = m := by
        have := congrArg Bag.length hr₀eq
        simpa using this
      let k₀ : Fin m → Fin (n + 1) :=
        fun t ↦ r₀.entries.get (t.cast (by simpa [Bag.length_def] using hlen.symm))
      have hbag_k₀ : tupleToBag k₀ = r₀ := tupleToBag_of_entries r₀ hlen
      refine ⟨k₀, ?_, ?_⟩
      · rwa [hbag_k₀]
      · have hmap_eq : tupleToBag (Fin.castSucc ∘ k₀) = tupleToBag k := by
          rw [← bagMap_tupleToBag, hbag_k₀, hr₀eq]
        exact tupleToBag_injective hmap_eq
    · rintro ⟨k₀, hk₀S, rfl⟩
      refine ⟨⟨tupleToBag k₀, hk₀S, bagMap_tupleToBag Fin.castSucc k₀⟩, fun t ht ↦ ?_⟩
      exact Fin.castSucc_ne_last (k₀ t) ht
  have hI₂E₂_eq : I₂ ∩ E₂ = φ '' (I₁ ∩ E₁) := by
    ext k
    simp only [Set.mem_inter_iff, hE₂_eq, Set.mem_image]
    constructor
    · rintro ⟨hk_inj, k₀, hk₀E₁, rfl⟩
      refine ⟨k₀, ⟨fun a b hab ↦ hk_inj (congrArg Fin.castSucc hab), hk₀E₁⟩, rfl⟩
    · rintro ⟨k₀, ⟨hk₀_inj, hk₀E₁⟩, rfl⟩
      exact ⟨(Fin.castSucc_injective (n + 1)).comp hk₀_inj, k₀, hk₀E₁, rfl⟩
  have hcard_inter :
      ((Set.toFinite I₂).inter_of_left E₂).toFinset.card =
        ((Set.toFinite I₁).inter_of_left E₁).toFinset.card := by
    have hfin_eq :
        ((Set.toFinite I₂).inter_of_left E₂).toFinset =
          ((Set.toFinite I₁).inter_of_left E₁).toFinset.image φ := by
      ext k
      simp [hI₂E₂_eq, E₁]
    rw [hfin_eq, Finset.card_image_of_injective _ hφ_inj]
  have hcard_I₁ : (Set.toFinite I₁).toFinset.card = (n + 1).descFactorial m := by
    have hfin_eq :
        (Set.toFinite I₁).toFinset =
          Finset.univ.image (fun e : Fin m ↪ Fin (n + 1) ↦ (e : Fin m → Fin (n + 1))) := by
      ext k
      simp only [Set.Finite.mem_toFinset, I₁, Set.mem_ofPred_eq, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨e, he⟩ ↦ he ▸ e.injective⟩
    rw [hfin_eq, Finset.card_image_of_injective _ DFunLike.coe_injective, Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hcard_I₂ : (Set.toFinite I₂).toFinset.card = (n + 2).descFactorial m := by
    have hfin_eq :
        (Set.toFinite I₂).toFinset =
          Finset.univ.image (fun e : Fin m ↪ Fin (n + 2) ↦ (e : Fin m → Fin (n + 2))) := by
      ext k
      simp only [Set.Finite.mem_toFinset, I₂, Set.mem_ofPred_eq, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨e, he⟩ ↦ he ▸ e.injective⟩
    rw [hfin_eq, Finset.card_image_of_injective _ DFunLike.coe_injective, Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hdesc_rel : (n + 2).descFactorial m * (n + 2 - m) = (n + 2) * (n + 1).descFactorial m := by
    have hsub : n + 2 - m = (n + 1 - m) + 1 := by omega
    have hfac_n : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have hfac_m : (n + 2 - m).factorial = (n + 2 - m) * (n + 1 - m).factorial := by
      rw [hsub]
      exact Nat.factorial_succ (n + 1 - m)
    have hdvd₁ : (n + 1 - m).factorial ∣ (n + 1).factorial :=
      Nat.factorial_dvd_factorial (Nat.sub_le (n + 1) m)
    have hdvd₂ : (n + 2 - m).factorial ∣ (n + 2).factorial :=
      Nat.factorial_dvd_factorial (Nat.sub_le (n + 2) m)
    rw [Nat.descFactorial_eq_div (by omega : m ≤ n + 2), Nat.descFactorial_eq_div hm]
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n + 1 - m))
    calc (n + 2).factorial / (n + 2 - m).factorial * (n + 2 - m) * (n + 1 - m).factorial
        = (n + 2).factorial / (n + 2 - m).factorial * ((n + 2 - m) * (n + 1 - m).factorial) := by
          ring
      _ = (n + 2).factorial / (n + 2 - m).factorial * (n + 2 - m).factorial := by rw [← hfac_m]
      _ = (n + 2).factorial := Nat.div_mul_cancel hdvd₂
      _ = (n + 2) * (n + 1).factorial := hfac_n
      _ = (n + 2) * ((n + 1).factorial / (n + 1 - m).factorial * (n + 1 - m).factorial) := by
          rw [Nat.div_mul_cancel hdvd₁]
      _ = (n + 2) * ((n + 1).factorial / (n + 1 - m).factorial) * (n + 1 - m).factorial := by
          ring
  rw [subbaggingResampling, subbaggingResampling,
    map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  change (uniformOn I₂).real E₂ =
    (1 - inclusionProb (subbaggingResampling m (n + 2))) * (uniformOn I₁).real E₁
  rw [uniformOn_real_of_finite I₂ E₂ (Set.toFinite I₂),
    uniformOn_real_of_finite I₁ E₁ (Set.toFinite I₁),
    hcard_inter, hcard_I₂, hcard_I₁, inclusionProb_subbaggingResampling (by omega : m ≤ n + 2)]
  have hn₂_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hI₁_ne : (((n + 1).descFactorial m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hm).ne'
  have hI₂_ne : (((n + 2).descFactorial m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega : m ≤ n + 2)).ne'
  have hsub_cast : ((n + 2 - m : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) - (m : ℝ) :=
    Nat.cast_sub (by omega : m ≤ n + 2)
  have hdesc_real :
      (((n + 2).descFactorial m : ℕ) : ℝ) * ((n + 2 - m : ℕ) : ℝ) =
        ((n + 2 : ℕ) : ℝ) * (((n + 1).descFactorial m : ℕ) : ℝ) := by
    exact_mod_cast hdesc_rel
  rw [hsub_cast] at hdesc_real
  field_simp [hn₂_pos.ne', hI₁_ne, hI₂_ne]
  nlinarith

/-- For every `m < n + 2` (in particular, all `1 ≤ m ≤ n + 1`), subbagging at sample sizes
`n + 2` and `n + 1` satisfies `IsValidResamplingPair`. -/
theorem isValidResamplingPair_subbagging {m n : ℕ} (hm : m < n + 2) :
    IsValidResamplingPair (subbaggingResampling m (n + 2)) (subbaggingResampling m (n + 1)) where
  isProb_full := isProbabilityMeasure_subbaggingResampling (by omega : m ≤ n + 2)
  isProb_loo := isProbabilityMeasure_subbaggingResampling (by omega : m ≤ n + 1)
  symm σ := subbaggingResampling_symm m (n + 1) σ
  inclusionProb_lt_one := inclusionProb_subbaggingResampling_lt_one hm
  nonpos_cov i j hij := subbaggingResampling_nonpos_cov (by omega : m ≤ n + 2) i j hij
  loo_compat S := subbaggingResampling_loo_compat (by omega : m ≤ n + 1) S

/-- For every `m : ℕ` (including all `m ≥ 1`), bootstrap resampling at sample sizes `n + 2`
and `n + 1` satisfies `IsValidResamplingPair`. -/
theorem isValidResamplingPair_bootstrap (m n : ℕ) :
    IsValidResamplingPair (bootstrapResampling m (n + 2)) (bootstrapResampling m (n + 1)) where
  isProb_full := isProbabilityMeasure_bootstrapResampling m (n + 1)
  isProb_loo := isProbabilityMeasure_bootstrapResampling m n
  symm σ := bootstrapResampling_symm m (n + 1) σ
  inclusionProb_lt_one := inclusionProb_bootstrapResampling_lt_one m n
  nonpos_cov i j hij := bootstrapResampling_nonpos_cov m (n + 1) i j hij
  loo_compat S := bootstrapResampling_loo_compat m n S

end Subbagging

end Papers.arxiv_2405_09511
