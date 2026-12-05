module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, Oleg Verbitsky, Maksim
   Zhukovskii, "New Bounds for the Optimal Density of Covering Single-Insertion Codes via the
   Turán Density", arXiv:2409.06425 (v3), https://arxiv.org/abs/2409.06425, DOI:
   https://doi.org/10.1109/tit.2025.3557393. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06425.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Analytic Reformulation and Limit Identity `s(k, r) = s([0, 1], k, r)`

This module establishes the discrete uniform measure model on `Fin n` and proves Theorem 6
(`s(k, r) = s([0, 1], k, r)`) from `arXiv:2409.06425v3` (`cover-arxiv-3.tex`):

1. **Discrete uniform probability measure**: `uniformFinMeasure n`,
   `isProbabilityMeasure_uniformFinMeasure`, `measureReal_pi_uniformFinMeasure`, and
   `analyticCoveringDensity_uniformFinMeasure` (`s([n], k, r) = S(n, k, r) / n^r`).
2. **Coordinate-projection measure preservation**: `measurePreserving_comp_inj` showing that
   pulling back `μ^n` along `y ↦ y ∘ ρ` for any injective map `ρ : Fin r → Fin n` preserves
   product probability measure.
3. **Analytic-discrete equivalence (Theorem 6)**:
   `analyticCoveringDensity_unitInterval_le_coveringDensity`,
   `coveringDensity_le_analyticCoveringDensity_unitInterval`, and
   `coveringDensity_eq_analyticCoveringDensity`.

## Main declarations

- `Papers.arxiv_2409_06425.uniformFinMeasure`
- `Papers.arxiv_2409_06425.analyticCoveringDensity_uniformFinMeasure`
- `Papers.arxiv_2409_06425.measurePreserving_comp_inj`
- `Papers.arxiv_2409_06425.analyticCoveringDensity_unitInterval_le_coveringDensity`
- `Papers.arxiv_2409_06425.coveringDensity_le_analyticCoveringDensity_unitInterval`
- `Papers.arxiv_2409_06425.coveringDensity_eq_analyticCoveringDensity`

## Source correspondence

- Section 3 (lines 283–285): `uniformFinMeasure`, `analyticCoveringDensity_uniformFinMeasure`.
- Theorem 6 (Section 3, lines 296–346):
  `analyticCoveringDensity_unitInterval_le_coveringDensity`,
  `coveringDensity_le_analyticCoveringDensity_unitInterval`,
  `coveringDensity_eq_analyticCoveringDensity`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2409_06425

/-! ### 1. Uniform probability measure on `Fin n` and `s([n], k, r) = S(n, k, r) / n^r` -/

/-- The uniform probability measure on `Fin n` (zero when `n = 0`). -/
noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  ((n : ℝ≥0∞)⁻¹) • Measure.count

theorem uniformFinMeasure_def (n : ℕ) :
    uniformFinMeasure n = ((n : ℝ≥0∞)⁻¹) • Measure.count := rfl

@[simp, grind =]
theorem uniformFinMeasure_apply (n : ℕ) (s : Set (Fin n)) :
    uniformFinMeasure n s = ((n : ℝ≥0∞)⁻¹) * Measure.count s := rfl

instance instIsFiniteMeasureUniformFinMeasure (n : ℕ) :
    IsFiniteMeasure (uniformFinMeasure n) where
  measure_univ_lt_top := by
    by_cases hn : n = 0
    · subst hn; simp [uniformFinMeasure_def]
    · have hne : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      have hc : (Measure.count (Set.univ : Set (Fin n))) = (n : ℝ≥0∞) := by
        rw [Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
        simp
      rw [uniformFinMeasure_apply, hc]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity)) hne.lt_top

theorem isProbabilityMeasure_uniformFinMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformFinMeasure n) where
  measure_univ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [uniformFinMeasure_apply, Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    simpa [Nat.cast_id] using ENNReal.inv_mul_cancel hn0 hntop

/-- Every subset `C ⊆ (Fin n)^r` has product uniform measure `|C| / n^r` for `1 ≤ n`. -/
theorem measureReal_pi_uniformFinMeasure {n r : ℕ} (hn : 1 ≤ n) (C : Finset (Fin r → Fin n)) :
    (Measure.pi fun _ : Fin r ↦ uniformFinMeasure n).real (C : Set (Fin r → Fin n)) =
      (C.card : ℝ) / (n : ℝ) ^ r := by
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  have hsingle : ∀ x : Fin r → Fin n,
      (Measure.pi fun _ : Fin r ↦ uniformFinMeasure n) ({x} : Set (Fin r → Fin n)) =
        ((n : ℝ≥0∞) ^ r)⁻¹ := by
    intro x
    have hpi : ({x} : Set (Fin r → Fin n)) = Set.univ.pi fun i ↦ ({x i} : Set (Fin n)) := by
      ext y; simp [funext_iff]
    rw [hpi, Measure.pi_pi]
    have hconst : ∀ i : Fin r, uniformFinMeasure n ({x i} : Set (Fin n)) = (n : ℝ≥0∞)⁻¹ :=
      fun i ↦ by rw [uniformFinMeasure_apply, Measure.count_singleton, mul_one]
    simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  have hC_eq : (C : Set (Fin r → Fin n)) = ⋃ x ∈ C, ({x} : Set (Fin r → Fin n)) := by
    ext x; simp
  have hC_meas : (Measure.pi fun _ : Fin r ↦ uniformFinMeasure n) (C : Set (Fin r → Fin n)) =
      (C.card : ℝ≥0∞) * ((n : ℝ≥0∞) ^ r)⁻¹ := by
    rw [hC_eq, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    simp only [hsingle, Finset.sum_const, nsmul_eq_mul]
  rw [measureReal_def, hC_meas, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Discrete analytic density identity `s([n], k, r) = S(n, k, r) / n^r` for `1 ≤ n` and `r ≤ k`. -/
theorem analyticCoveringDensity_uniformFinMeasure {n k r : ℕ} (hn : 1 ≤ n) (hrk : r ≤ k) :
    analyticCoveringDensity (uniformFinMeasure n) k r =
      (minCoveringCard n k r : ℝ) / (n : ℝ) ^ r := by
  classical
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  apply le_antisymm
  · obtain ⟨C, hC, hcard⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := n) hrk
    calc analyticCoveringDensity (uniformFinMeasure n) k r
        ≤ (Measure.pi fun _ : Fin r ↦ uniformFinMeasure n).real (C : Set (Fin r → Fin n)) :=
          analyticCoveringDensity_le_measureReal _ (C.measurableSet.nullMeasurableSet) hC
      _ = (minCoveringCard n k r : ℝ) / (n : ℝ) ^ r := by
          rw [measureReal_pi_uniformFinMeasure hn C, hcard]
  · refine le_csInf ?_ ?_
    · obtain ⟨C, hC, _⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := n) hrk
      exact ⟨_, (C : Set _), C.measurableSet.nullMeasurableSet, hC, rfl⟩
    · rintro m ⟨C, _, hC, rfl⟩
      let Cf : Finset (Fin r → Fin n) := C.toFinset
      have hCf_eq : (Cf : Set (Fin r → Fin n)) = C := Set.coe_toFinset C
      have hCf_cov : IsCoveringCode k r (Cf : Set (Fin r → Fin n)) := hCf_eq ▸ hC
      have hcard_le : minCoveringCard n k r ≤ Cf.card := minCoveringCard_le_card hCf_cov
      rw [← hCf_eq, measureReal_pi_uniformFinMeasure hn Cf]
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hpow_pos.le

/-! ### 2. Coordinate-projection measure preservation -/

/-- Pulling back a product probability measure `μ^n` along `y ↦ y ∘ ρ` for any injective map
`ρ : Fin r → Fin n` is measure-preserving onto `μ^r`. -/
theorem measurePreserving_comp_inj {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r n : ℕ} {ρ : Fin r → Fin n}
    (hρ : Function.Injective ρ) :
    MeasurePreserving (fun y : Fin n → X ↦ y ∘ ρ)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin r ↦ μ) where
  measurable := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ρ i)
  map_eq := by
    classical
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    let f : Fin n → Set X := fun j ↦ if hj : j ∈ Set.range ρ then t hj.choose else Set.univ
    have hpre : (fun y : Fin n → X ↦ y ∘ ρ) ⁻¹' (Set.univ.pi t) = Set.univ.pi f := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply,
        f]
      constructor
      · intro hy j
        split_ifs with hj
        · convert hy hj.choose using 2
          exact hj.choose_spec.symm
        · exact Set.mem_univ _
      · intro hy i
        have hi : ρ i ∈ Set.range ρ := ⟨i, rfl⟩
        have hspec : hi.choose = i := hρ hi.choose_spec
        have hyi := hy (ρ i)
        simp only [hi, ↓reduceDIte, hspec] at hyi
        exact hyi
    have hmeas : Measurable (fun y : Fin n → X ↦ y ∘ ρ) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ρ i)
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht), hpre, Measure.pi_pi]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        (Finset.univ : Finset (Fin r)).image ρ ∪
          ((Finset.univ : Finset (Fin n)) \ (Finset.univ : Finset (Fin r)).image ρ) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
    have hdisj : Disjoint ((Finset.univ : Finset (Fin r)).image ρ)
        ((Finset.univ : Finset (Fin n)) \ (Finset.univ : Finset (Fin r)).image ρ) :=
      disjoint_sdiff_self_right
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_image (fun i _ j _ h ↦ hρ h)]
    have hrest : ∏ j ∈ (Finset.univ : Finset (Fin n)) \ (Finset.univ : Finset (Fin r)).image ρ,
        μ (f j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hnot : ¬ j ∈ Set.range ρ := by
        rintro ⟨i, rfl⟩
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image_of_mem ρ (Finset.mem_univ i))
      dsimp only [f]
      simp only [hnot, ↓reduceDIte, measure_univ]
    have himg : ∏ i : Fin r, μ (f (ρ i)) = ∏ i : Fin r, μ (t i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : ρ i ∈ Set.range ρ := ⟨i, rfl⟩
      have hspec : hi.choose = i := hρ hi.choose_spec
      dsimp only [f]
      simp only [hi, ↓reduceDIte, hspec]
    rw [hrest, mul_one, himg]

/-! ### 3. Partition map `[0, 1] → Fin n` and `s(k, r) = s([0, 1], k, r)` (Theorem 6) -/

private noncomputable def intervalPartitionMap {n : ℕ} (hn : 1 ≤ n)
    (x : Set.Icc (0 : ℝ) 1) : Fin n :=
  if h : (x : ℝ) = 1 then ⟨n - 1, by omega⟩
  else ⟨Nat.floor ((n : ℝ) * (x : ℝ)),
    Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) x.2.1) |>.mpr (by
      have hx_lt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 h
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc (n : ℝ) * (x : ℝ) < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hx_lt hn_pos
        _ = (n : ℝ) := mul_one _)⟩

private lemma intervalPartitionMap_preimage_singleton {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    Subtype.val '' ((intervalPartitionMap hn) ⁻¹' ({i} : Set (Fin n))) =
      if i.val + 1 = n then Set.Icc ((i.val : ℝ) / (n : ℝ)) 1
      else Set.Ico ((i.val : ℝ) / (n : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  ext t
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists]
  split_ifs with hi
  · constructor
    · rintro ⟨x, hx, hmap, rfl⟩
      rw [Set.mem_Icc]
      refine ⟨?_, hx.2⟩
      by_cases hx1 : (x : ℝ) = 1
      · rw [hx1, div_le_one hn_pos]
        exact_mod_cast i.isLt.le
      · simp only [intervalPartitionMap, hx1, ↓reduceDIte, Fin.ext_iff] at hmap
        have hfl : (i.val : ℝ) ≤ (n : ℝ) * (x : ℝ) := by
          rw [← hmap]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx.1)
        exact (div_le_iff₀ hn_pos).mpr (by linarith)
    · rintro ⟨ht_lo, ht_hi⟩
      have ht0 : 0 ≤ t := le_trans (by positivity) ht_lo
      refine ⟨t, ⟨ht0, ht_hi⟩, ?_, rfl⟩
      by_cases ht1 : t = 1
      · simp only [intervalPartitionMap, ht1, ↓reduceDIte, Fin.ext_iff]
        omega
      · simp only [intervalPartitionMap, ht1, ↓reduceDIte, Fin.ext_iff]
        have hle : (i.val : ℝ) ≤ (n : ℝ) * t := by
          linarith [(div_le_iff₀ hn_pos).mp ht_lo]
        have hlt : (n : ℝ) * t < (i.val : ℝ) + 1 := by
          have : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hi
          rw [this]
          exact mul_lt_of_lt_one_right hn_pos (lt_of_le_of_ne ht_hi ht1)
        exact (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) ht0)).mpr ⟨hle, hlt⟩
  · constructor
    · rintro ⟨x, hx, hmap, rfl⟩
      by_cases hx1 : (x : ℝ) = 1
      · simp only [intervalPartitionMap, hx1, ↓reduceDIte, Fin.ext_iff] at hmap
        exact absurd (by omega : i.val + 1 = n) hi
      · simp only [intervalPartitionMap, hx1, ↓reduceDIte, Fin.ext_iff] at hmap
        have hfl := (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) hx.1)).mp hmap
        rw [Set.mem_Ico]
        exact ⟨(div_le_iff₀ hn_pos).mpr (by linarith [hfl.1]),
          (lt_div_iff₀ hn_pos).mpr (by linarith [hfl.2])⟩
    · rintro ⟨ht_lo, ht_hi⟩
      have ht0 : 0 ≤ t := le_trans (by positivity) ht_lo
      have ht1_lt : t < 1 := lt_of_lt_of_le ht_hi <|
        (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
      refine ⟨t, ⟨ht0, ht1_lt.le⟩, ?_, rfl⟩
      simp only [intervalPartitionMap, ht1_lt.ne, ↓reduceDIte, Fin.ext_iff]
      exact (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) ht0)).mpr
        ⟨by linarith [(div_le_iff₀ hn_pos).mp ht_lo],
         by linarith [(lt_div_iff₀ hn_pos).mp ht_hi]⟩

private lemma measurable_intervalPartitionMap {n : ℕ} (hn : 1 ≤ n) :
    Measurable (intervalPartitionMap hn) := by
  refine measurable_to_countable fun y ↦ ?_
  have himg := intervalPartitionMap_preimage_singleton hn (intervalPartitionMap hn y)
  have hm_sub :
      MeasurableSet
        (Subtype.val '' ((intervalPartitionMap hn) ⁻¹'
          ({intervalPartitionMap hn y} : Set (Fin n)))) := by
    rw [himg]
    split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Ico
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mp hm_sub

private lemma measurePreserving_intervalPartitionMap {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (intervalPartitionMap hn) unitIntervalMeasure (uniformFinMeasure n) where
  measurable := measurable_intervalPartitionMap hn
  map_eq := by
    classical
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    ext s _
    rw [Measure.map_apply (measurable_intervalPartitionMap hn) (MeasurableSet.of_discrete)]
    have hpre : (intervalPartitionMap hn) ⁻¹' s =
        ⋃ i ∈ s.toFinset, (intervalPartitionMap hn) ⁻¹' ({i} : Set (Fin n)) := by
      ext x; simp
    have hpre_val : ∀ i : Fin n,
        unitIntervalMeasure ((intervalPartitionMap hn) ⁻¹' ({i} : Set (Fin n))) =
          (n : ℝ≥0∞)⁻¹ := by
      intro i
      rw [unitIntervalMeasure_apply, intervalPartitionMap_preimage_singleton hn i]
      split_ifs with hi
      · rw [Real.volume_Icc]
        have hdiff : (1 : ℝ) - (i.val : ℝ) / (n : ℝ) = ((n : ℝ))⁻¹ := by
          have : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hi
          field_simp [hn_pos.ne']; linarith
        rw [hdiff, ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
      · rw [Real.volume_Ico]
        have hdiff : (((i.val : ℝ) + 1) / (n : ℝ)) - ((i.val : ℝ) / (n : ℝ)) = ((n : ℝ))⁻¹ := by
          field_simp [hn_pos.ne']; ring
        rw [hdiff, ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
    have hdisj : (s.toFinset : Set (Fin n)).PairwiseDisjoint
        (fun i ↦ (intervalPartitionMap hn) ⁻¹' ({i} : Set (Fin n))) :=
      fun i _ j _ hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
        hij ((Set.mem_singleton_iff.mp hxi).symm.trans (Set.mem_singleton_iff.mp hxj))
    rw [hpre, measure_biUnion_finset hdisj (fun i _ ↦
      (measurable_intervalPartitionMap hn) (measurableSet_singleton i))]
    have hs_eq : (s.toFinset.card : ℝ≥0∞) = Measure.count s := by
      conv_rhs => rw [← s.coe_toFinset, Measure.count_apply_finset s.toFinset]
    simp only [hpre_val, Finset.sum_const, nsmul_eq_mul, uniformFinMeasure_apply, hs_eq, mul_comm]

private lemma measurePreserving_comp_intervalPartitionMap {n r : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (fun x : Fin r → Set.Icc (0 : ℝ) 1 ↦ intervalPartitionMap hn ∘ x)
      (Measure.pi fun _ : Fin r ↦ unitIntervalMeasure)
      (Measure.pi fun _ : Fin r ↦ uniformFinMeasure n) := by
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  exact measurePreserving_pi (fun _ ↦ unitIntervalMeasure) (fun _ ↦ uniformFinMeasure n)
    fun _ ↦ measurePreserving_intervalPartitionMap hn

/-- Pullback of a discrete code `C ⊆ (Fin n)^r` under `intervalPartitionMap hn` yields a measurable
covering code in `[0, 1]^r` of measure `|C| / n^r`, and symmetric if `C` is symmetric. -/
theorem exists_unitInterval_code_of_finset {n k r : ℕ} (hn : 1 ≤ n)
    (C : Finset (Fin r → Fin n)) (hC : IsCoveringCode k r (C : Set (Fin r → Fin n))) :
    ∃ D : Set (Fin r → Set.Icc (0 : ℝ) 1),
      MeasurableSet D ∧
      IsCoveringCode k r D ∧
      (IsSymmetric (C : Set (Fin r → Fin n)) → IsSymmetric D) ∧
      (Measure.pi fun _ : Fin r ↦ unitIntervalMeasure).real D = (C.card : ℝ) / (n : ℝ) ^ r := by
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  let f := intervalPartitionMap hn
  let D : Set (Fin r → Set.Icc (0 : ℝ) 1) := (fun x ↦ f ∘ x) ⁻¹' (C : Set (Fin r → Fin n))
  refine ⟨D, ?_, isCoveringCode_preimage_comp hC f, fun hsym ↦ isSymmetric_preimage_comp hsym f, ?_⟩
  · exact C.measurableSet.preimage
      (measurePreserving_comp_intervalPartitionMap (r := r) hn).measurable
  · rw [measureReal_def, (measurePreserving_comp_intervalPartitionMap (r := r) hn).measure_preimage
      C.measurableSet.nullMeasurableSet, ← measureReal_def, measureReal_pi_uniformFinMeasure hn C]

/-- `s([0, 1], k, r) ≤ s(k, r)` whenever `r ≤ k`. -/
theorem analyticCoveringDensity_unitInterval_le_coveringDensity {k r : ℕ}
    (hrk : r ≤ k) :
    analyticCoveringDensity unitIntervalMeasure k r ≤ coveringDensity k r := by
  refine le_csInf ⟨_, 1, le_rfl, rfl⟩ ?_
  rintro d ⟨n, hn, rfl⟩
  obtain ⟨C, hC, hCcard⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := n) hrk
  obtain ⟨D, hDmeas, hDcov, _, hDμ⟩ := exists_unitInterval_code_of_finset hn C hC
  exact (analyticCoveringDensity_le_measureReal unitIntervalMeasure hDmeas.nullMeasurableSet
    hDcov).trans_eq (by rw [hDμ, hCcard])

private noncomputable def inducedFinCode {n r : ℕ} (C : Set (Fin r → Set.Icc (0 : ℝ) 1))
    (y : Fin n → Set.Icc (0 : ℝ) 1) : Finset (Fin r → Fin n) := by
  classical
  exact Finset.univ.filter fun ρ : Fin r → Fin n ↦ y ∘ ρ ∈ C

private lemma isCoveringCode_inducedFinCode {n k r : ℕ}
    {C : Set (Fin r → Set.Icc (0 : ℝ) 1)} (hC : IsCoveringCode k r C)
    (y : Fin n → Set.Icc (0 : ℝ) 1) :
    IsCoveringCode k r ((inducedFinCode C y : Finset (Fin r → Fin n)) : Set (Fin r → Fin n)) := by
  classical
  rw [isCoveringCode_iff] at hC ⊢
  intro κ
  obtain ⟨x, hxC, ι, hι⟩ := hC (y ∘ κ)
  refine ⟨κ ∘ ι, ?_, ι, rfl⟩
  rw [Finset.mem_coe, inducedFinCode, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← Function.comp_assoc, hι]
  exact hxC

private lemma card_inducedFinCode_eq_sum {n r : ℕ} (C : Set (Fin r → Set.Icc (0 : ℝ) 1))
    (y : Fin n → Set.Icc (0 : ℝ) 1) :
    ((inducedFinCode C y).card : ℝ≥0∞) =
      ∑ ρ : Fin r → Fin n,
        Set.indicator ((fun z : Fin n → Set.Icc (0 : ℝ) 1 ↦ z ∘ ρ) ⁻¹' C)
          (fun _ ↦ (1 : ℝ≥0∞)) y := by
  classical
  rw [inducedFinCode, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases h : y ∘ ρ ∈ C
  · simp [h]
  · simp [h]

private lemma card_filter_injective_fin (r n : ℕ) :
    (Finset.univ.filter fun ρ : Fin r → Fin n ↦ Function.Injective ρ).card = n.descFactorial r := by
  classical
  calc (Finset.univ.filter fun ρ : Fin r → Fin n ↦ Function.Injective ρ).card
      = Fintype.card (Fin r ↪ Fin n) := by
          refine Finset.card_bij (fun ρ hρ ↦ ⟨ρ, (Finset.mem_filter.mp hρ).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ funext fun i ↦ congrArg (fun f : Fin r ↪ Fin n ↦ f i) h)
            (fun f _ ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩, by ext; rfl⟩)
    _ = n.descFactorial r := by
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma lintegral_card_inducedFinCode_le {n r : ℕ}
    {C : Set (Fin r → Set.Icc (0 : ℝ) 1)} (hCmeas : MeasurableSet C) :
    ∫⁻ y : Fin n → Set.Icc (0 : ℝ) 1, ((inducedFinCode C y).card : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin n ↦ unitIntervalMeasure) ≤
      (n.descFactorial r : ℝ≥0∞) *
          (Measure.pi fun _ : Fin r ↦ unitIntervalMeasure) C +
        ((n ^ r - n.descFactorial r : ℕ) : ℝ≥0∞) := by
  classical
  let μn : Measure (Fin n → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ : Fin n ↦ unitIntervalMeasure
  let μr : Measure (Fin r → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ : Fin r ↦ unitIntervalMeasure
  let A : (Fin r → Fin n) → Set (Fin n → Set.Icc (0 : ℝ) 1) :=
    fun ρ ↦ (fun z : Fin n → Set.Icc (0 : ℝ) 1 ↦ z ∘ ρ) ⁻¹' C
  have hmeas_comp : ∀ ρ : Fin r → Fin n,
      Measurable (fun z : Fin n → Set.Icc (0 : ℝ) 1 ↦ z ∘ ρ) :=
    fun ρ ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ρ i)
  have hset_meas : ∀ ρ : Fin r → Fin n, MeasurableSet (A ρ) :=
    fun ρ ↦ hCmeas.preimage (hmeas_comp ρ)
  have hind_meas : ∀ ρ : Fin r → Fin n,
      Measurable (Set.indicator (A ρ) (fun _ : Fin n → Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ≥0∞))) :=
    fun ρ ↦ measurable_const.indicator (hset_meas ρ)
  have hsum :
      ∫⁻ y : Fin n → Set.Icc (0 : ℝ) 1, ((inducedFinCode C y).card : ℝ≥0∞) ∂μn =
        ∑ ρ : Fin r → Fin n, μn (A ρ) := by
    simp_rw [card_inducedFinCode_eq_sum]
    rw [lintegral_finsetSum Finset.univ fun ρ _ ↦ hind_meas ρ]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    exact lintegral_indicator_one (hset_meas ρ)
  let I : Finset (Fin r → Fin n) := Finset.univ.filter Function.Injective
  let NI : Finset (Fin r → Fin n) := Finset.univ.filter fun ρ ↦ ¬ Function.Injective ρ
  have hpart :
      ∑ ρ : Fin r → Fin n, μn (A ρ) = ∑ ρ ∈ I, μn (A ρ) + ∑ ρ ∈ NI, μn (A ρ) := by
    simpa only [I, NI] using
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r → Fin n)))
        (p := Function.Injective) (f := fun ρ ↦ μn (A ρ))).symm
  have hI_val : ∑ ρ ∈ I, μn (A ρ) = (n.descFactorial r : ℝ≥0∞) * μr C := by
    have hconst : ∀ ρ ∈ I, μn (A ρ) = μr C := fun ρ hρ ↦
      (measurePreserving_comp_inj unitIntervalMeasure (Finset.mem_filter.mp hρ).2).measure_preimage
        hCmeas.nullMeasurableSet
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_filter_injective_fin]
  have hNI_le : ∑ ρ ∈ NI, μn (A ρ) ≤ ((n ^ r - n.descFactorial r : ℕ) : ℝ≥0∞) := by
    have hle1 : ∀ ρ ∈ NI, μn (A ρ) ≤ 1 := fun ρ _ ↦ prob_le_one
    have hNI_card : NI.card = n ^ r - n.descFactorial r := by
      have hsum_card := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin r → Fin n))) (p := Function.Injective)
      have hcard_univ : (Finset.univ : Finset (Fin r → Fin n)).card = n ^ r := by
        simp [Fintype.card_pi, Fintype.card_fin]
      have hIcard : I.card = n.descFactorial r := card_filter_injective_fin r n
      change I.card + NI.card = (Finset.univ : Finset (Fin r → Fin n)).card at hsum_card
      omega
    calc ∑ ρ ∈ NI, μn (A ρ)
        ≤ ∑ _ρ ∈ NI, (1 : ℝ≥0∞) := Finset.sum_le_sum hle1
      _ = (NI.card : ℝ≥0∞) := by simp
      _ = ((n ^ r - n.descFactorial r : ℕ) : ℝ≥0∞) := by rw [hNI_card]
  rw [hsum, hpart, hI_val]
  exact add_le_add_right hNI_le ((n.descFactorial r : ℝ≥0∞) * μr C)

/-- For every `n ≥ 1`, `r`, `k`, and measurable covering code `C ⊆ [0, 1]^r`,
`S(n, k, r) ≤ n.descFactorial r * λ^r(C) + (n^r - n.descFactorial r)`. -/
theorem minCoveringCard_le_descFactorial_mul_measureReal {n k r : ℕ}
    {C : Set (Fin r → Set.Icc (0 : ℝ) 1)} (hCmeas : MeasurableSet C) (hC : IsCoveringCode k r C) :
    (minCoveringCard n k r : ℝ) ≤
      (n.descFactorial r : ℝ) * (Measure.pi fun _ : Fin r ↦ unitIntervalMeasure).real C +
        ((n ^ r - n.descFactorial r : ℕ) : ℝ) := by
  let μn : Measure (Fin n → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ : Fin n ↦ unitIntervalMeasure
  let μr : Measure (Fin r → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ : Fin r ↦ unitIntervalMeasure
  have hS_le_y : ∀ y : Fin n → Set.Icc (0 : ℝ) 1,
      (minCoveringCard n k r : ℝ≥0∞) ≤ ((inducedFinCode C y).card : ℝ≥0∞) :=
    fun y ↦ Nat.cast_le.mpr (minCoveringCard_le_card (isCoveringCode_inducedFinCode hC y))
  have hS_le_int : (minCoveringCard n k r : ℝ≥0∞) ≤
      ∫⁻ y : Fin n → Set.Icc (0 : ℝ) 1, ((inducedFinCode C y).card : ℝ≥0∞) ∂μn := by
    calc (minCoveringCard n k r : ℝ≥0∞)
        = ∫⁻ _y : Fin n → Set.Icc (0 : ℝ) 1, (minCoveringCard n k r : ℝ≥0∞) ∂μn := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ y : Fin n → Set.Icc (0 : ℝ) 1, ((inducedFinCode C y).card : ℝ≥0∞) ∂μn :=
            lintegral_mono hS_le_y
  have hle_enn : (minCoveringCard n k r : ℝ≥0∞) ≤
      (n.descFactorial r : ℝ≥0∞) * μr C + ((n ^ r - n.descFactorial r : ℕ) : ℝ≥0∞) :=
    hS_le_int.trans (lintegral_card_inducedFinCode_le hCmeas)
  have hne_top :
      (n.descFactorial r : ℝ≥0∞) * μr C + ((n ^ r - n.descFactorial r : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _),
        ENNReal.natCast_ne_top _⟩
  have htoReal := ENNReal.toReal_mono hne_top hle_enn
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
      (ENNReal.natCast_ne_top _),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at htoReal
  simpa only [measureReal_def] using htoReal

private lemma cast_descFactorial_eq_prod (r n : ℕ) (h : r ≤ n) :
    (n.descFactorial r : ℝ) = ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ)) := by
  induction r with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
        Nat.cast_sub (by omega), mul_comm]

private lemma tendsto_prod_range_one_sub_div (r : ℕ) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub
        (tendsto_const_nhds (x := (k : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hsub
      simpa [Finset.prod_range_succ] using ih.mul hsub

private lemma tendsto_descFactorial_div_pow (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial r : ℝ) / (n : ℝ) ^ r) atTop (𝓝 1) := by
  refine (tendsto_prod_range_one_sub_div r).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max r 1)] with n hn
  have hrn : r ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ))
      = ∏ i ∈ Finset.range r, (((n : ℝ) - (i : ℝ)) / (n : ℝ)) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [sub_div, div_self hn0]
    _ = (∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ))) /
          (∏ _i ∈ Finset.range r, (n : ℝ)) := Finset.prod_div_distrib _ _
    _ = (n.descFactorial r : ℝ) / (n : ℝ) ^ r := by
          rw [cast_descFactorial_eq_prod r n hrn, Finset.prod_const, Finset.card_range]

/-- `s(k, r) ≤ s([0, 1], k, r)` whenever `0 < r < k`. -/
theorem coveringDensity_le_analyticCoveringDensity_unitInterval {k r : ℕ}
    (hr : 0 < r) (hrk : r < k) :
    coveringDensity k r ≤ analyticCoveringDensity unitIntervalMeasure k r := by
  rw [analyticCoveringDensity_eq_sInf_measurableSet]
  refine le_csInf ⟨_, Set.univ, MeasurableSet.univ, isCoveringCode_univ hrk.le, rfl⟩ ?_
  rintro _ ⟨C, hCmeas, hCcov, rfl⟩
  let μr : Measure (Fin r → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ : Fin r ↦ unitIntervalMeasure
  have hdesc := tendsto_descFactorial_div_pow r
  have hsub : Tendsto (fun n : ℕ ↦ ((n ^ r - n.descFactorial r : ℕ) : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hdesc
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpow_ne : (n : ℝ) ^ r ≠ 0 := by positivity
    have hle : n.descFactorial r ≤ n ^ r := Nat.descFactorial_le_pow n r
    rw [Nat.cast_sub hle, Nat.cast_pow, sub_div, div_self hpow_ne]
  have hRHS :
      Tendsto (fun n : ℕ ↦
          ((n.descFactorial r : ℝ) * μr.real C + ((n ^ r - n.descFactorial r : ℕ) : ℝ)) /
            (n : ℝ) ^ r)
        atTop (𝓝 (μr.real C)) := by
    have h := (hdesc.mul (tendsto_const_nhds (x := μr.real C))).add hsub
    rw [one_mul, add_zero] at h
    refine h.congr' <| Filter.Eventually.of_forall fun n ↦ ?_
    ring
  have hLHS := tendsto_minCoveringCard_div_pow hr hrk
  refine le_of_tendsto_of_tendsto hLHS hRHS ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  exact div_le_div_of_nonneg_right
    (minCoveringCard_le_descFactorial_mul_measureReal hCmeas hCcov) hpow_pos.le

/-- Analytic-discrete limit equivalence: for all positive integers `r < k`,
`s(k, r) = s([0, 1], k, r)`. -/
theorem coveringDensity_eq_analyticCoveringDensity {k r : ℕ} (hr : 0 < r) (hrk : r < k) :
    coveringDensity k r = analyticCoveringDensity unitIntervalMeasure k r :=
  le_antisymm
    (coveringDensity_le_analyticCoveringDensity_unitInterval hr hrk)
    (analyticCoveringDensity_unitInterval_le_coveringDensity hrk.le)

end Papers.arxiv_2409_06425
