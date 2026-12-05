module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Ross, "Egyptian fractions on
   groups", arXiv:2410.24165, https://arxiv.org/abs/2410.24165. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Papers.arxiv_2410_24165.Defs
public import Papers.arxiv_2410_24165.OrderedResults
public import Papers.arxiv_2410_24165.TopologicalResults

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Real Applications: Classical and Weighted Egyptian Fractions

This module formalizes the real-line examples and corollaries from Section 2 of David A. Ross,
"Egyptian fractions on groups" (`arXiv:2410.24165`).

## Main declarations

- `classicalUnitFractions`, `classicalEgyptianFractions`: classical unit fractions
  `{1 / m | m ∈ ℕ, 0 < m}` and `n`-term classical Egyptian fractions in `ℝ`.
- `isLocallyCofiniteAtZero_classicalUnitFractions`: classical unit fractions `{1 / m | m > 0}`
  are locally cofinite at `0` in `ℝ`.
- `isNowhereDense_of_isClosed_of_countable`: closed countable subsets of `ℝ` are nowhere
  dense.
- `isNowhereDense_classicalEgyptianFractions`: `n`-term classical Egyptian fractions are
  nowhere dense in `ℝ`.
- `classicalEgyptianFractions_finite_reps_and_no_strictMono`: specialization of finite
  representations and absence of strictly increasing sequences to classical Egyptian fractions
  in `ℝ`.
- `weightedEgyptianSet`: weighted real Egyptian generators `{a / b | a ∈ A, b ∈ B}`.
- `weightedEgyptianSet_sdiff_Ioo_eq`, `isLocallyCofiniteAtZero_weightedEgyptianSet`:
  under `B` closed and discrete in `ℝ`, `weightedEgyptianSet A B` is locally cofinite at
  `0` (see `README.md#formalization-notes` for why mere discreteness of `B ⊆ (0, ∞)` is
  insufficient).
- `isNowhereDense_weightedEgyptianFractions`: `n`-term weighted real Egyptian numbers are
  nowhere dense in `ℝ` when each `B_k` is closed and discrete in `ℝ`.
- `isNowhereDense_weightedEgyptianSet_of_discrete`: unconditional 1-term remark showing a
  single weighted generator set is nowhere dense under mere discreteness of `B`.

## Source correspondence

- `main.tex` (`arXiv:2410.24165`), Section 2:
  - Example 1 (`main.tex:119-120`): `classicalUnitFractions`,
    `isLocallyCofiniteAtZero_classicalUnitFractions`.
  - Example 2 (`main.tex:122-124`): `weightedEgyptianSet`,
    `weightedEgyptianSet_sdiff_Ioo_eq`, `isLocallyCofiniteAtZero_weightedEgyptianSet`.
  - Corollary 1 (`main.tex:135-136, 146-147`): `isNowhereDense_classicalEgyptianFractions`,
    `classicalEgyptianFractions_finite_reps_and_no_strictMono`.
  - Corollary 2 (`main.tex:142-143, 146-147`): `isNowhereDense_weightedEgyptianFractions`.

## Formalization Notes

- Example 2 (`main.tex:122-124`) and Corollary 2 (`main.tex:142-143`): repaired by requiring
  each `B_i` to be closed and discrete in `ℝ` (equivalently `∀ M, (B_i ∩ Set.Iic M).Finite`)
  and `b ≤ a / ε` in the complement decomposition (see `README.md#formalization-notes` and
  `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2410_24165

open Set Topology

section RealHelpers

/-- Any closed countable subset of `ℝ` is nowhere dense in `ℝ`. -/
theorem isNowhereDense_of_isClosed_of_countable {s : Set ℝ}
    (hs_cl : IsClosed s) (hs_cnt : s.Countable) : IsNowhereDense s := by
  by_contra hnot
  obtain ⟨x, hx_int⟩ := Set.nonempty_iff_ne_empty.mpr hnot
  rw [hs_cl.closure_eq] at hx_int
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hsub : Set.Ioo (x - ε) (x + ε) ⊆ s := by
    intro y hy
    have hmem : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    exact interior_subset (hball hmem)
  have hcnt : (Set.Ioo (x - ε) (x + ε)).Countable := hs_cnt.mono hsub
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by linarith)] at hcnt
  exact absurd hcnt (not_le.mpr Cardinal.aleph0_lt_continuum)

end RealHelpers

section ClassicalEgyptianFractions

/-- The set of classical unit fractions `{1 / m | m ∈ ℕ, 0 < m}` in `ℝ`. -/
def classicalUnitFractions : Set ℝ :=
  {x : ℝ | ∃ m : ℕ, 0 < m ∧ x = (m : ℝ)⁻¹}

/-- Definitional equality for `classicalUnitFractions`. -/
theorem classicalUnitFractions_def :
    classicalUnitFractions = {x : ℝ | ∃ m : ℕ, 0 < m ∧ x = (m : ℝ)⁻¹} := by
  rfl

/-- Characterization of membership in `classicalUnitFractions`. -/
@[simp]
lemma mem_classicalUnitFractions_iff {x : ℝ} :
    x ∈ classicalUnitFractions ↔ ∃ m : ℕ, 0 < m ∧ x = (m : ℝ)⁻¹ := by
  rfl

/-- `classicalUnitFractions` is countable. -/
theorem classicalUnitFractions_countable : classicalUnitFractions.Countable := by
  have himg : classicalUnitFractions ⊆ Set.range (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
    rintro x ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  exact (Set.countable_range _).mono himg

/-- The set `{1 / m | m ∈ ℕ, 0 < m}` of classical unit fractions is locally cofinite at `0`
in `ℝ`. -/
theorem isLocallyCofiniteAtZero_classicalUnitFractions :
    IsLocallyCofiniteAtZero classicalUnitFractions := by
  rw [isLocallyCofiniteAtZero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, hm0⟩
    have hm_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
    linarith
  · intro u hu h0u
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu 0 h0u
    let N : ℕ := Nat.floor ε⁻¹ + 1
    have hsub : classicalUnitFractions \ u ⊆
        (fun m : ℕ ↦ (m : ℝ)⁻¹) '' ↑(Finset.range N) := by
      rintro x ⟨⟨m, hm_pos, rfl⟩, hxu⟩
      have hnot_ball : (m : ℝ)⁻¹ ∉ Metric.ball (0 : ℝ) ε := fun hb ↦ hxu (hball hb)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity), not_lt]
        at hnot_ball
      have hm_le : (m : ℝ) ≤ ε⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hε]
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        calc (m : ℝ) * ε ≤ (m : ℝ) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hnot_ball hm0.le
          _ = 1 := mul_inv_cancel₀ hm0.ne'
      have hm_lt : m < N := by
        have hfl : m ≤ Nat.floor ε⁻¹ := Nat.le_floor hm_le
        omega
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hm_lt), rfl⟩
    exact ((Finset.finite_toSet _).image _).subset hsub

/-- The set of `n`-term classical Egyptian fractions in `ℝ`. -/
def classicalEgyptianFractions (n : ℕ) : Set ℝ :=
  egyptianSum (fun _ : Fin n ↦ classicalUnitFractions)

/-- Definitional equality for `classicalEgyptianFractions`. -/
theorem classicalEgyptianFractions_def (n : ℕ) :
    classicalEgyptianFractions n = egyptianSum (fun _ : Fin n ↦ classicalUnitFractions) := by
  rfl

/-- For every `n : ℕ`, the set of `n`-term classical Egyptian fractions is nowhere dense in
`ℝ`. -/
theorem isNowhereDense_classicalEgyptianFractions (n : ℕ) :
    IsNowhereDense (classicalEgyptianFractions n) := by
  rw [classicalEgyptianFractions_def]
  cases n with
  | zero =>
    rw [egyptianSum_zero]
    exact isNowhereDense_of_isClosed_of_countable isClosed_singleton (Set.countable_singleton 0)
  | succ m =>
    have hcpct : IsCompact (egyptianPrimeSum (fun _ : Fin (m + 1) ↦ classicalUnitFractions)) :=
      thmCPCT fun _ ↦ isLocallyCofiniteAtZero_classicalUnitFractions
    have hcnt : (egyptianPrimeSum (fun _ : Fin (m + 1) ↦ classicalUnitFractions)).Countable :=
      countable_egyptianPrimeSum fun _ ↦ classicalUnitFractions_countable
    have hnwd : IsNowhereDense (egyptianPrimeSum
        (fun _ : Fin (m + 1) ↦ classicalUnitFractions)) :=
      isNowhereDense_of_isClosed_of_countable hcpct.isClosed hcnt
    exact hnwd.mono (egyptianSum_subset_egyptianPrimeSum _)

/-- Classical Egyptian fractions on `ℝ` satisfy `classicalUnitFractions ⊆ positiveCone ℝ` and
the order-topology compatibility on `ℝ`, so every `x : ℝ` has finitely many `n`-term
representations and `classicalEgyptianFractions n` contains no strictly increasing sequence. -/
theorem classicalEgyptianFractions_finite_reps_and_no_strictMono (n : ℕ) :
    let T : Fin n → Set ℝ := fun _ ↦ classicalUnitFractions
    OrderRespectsTopology ℝ ∧
      (∀ k, IsLocallyCofiniteAtZero (T k)) ∧
      (∀ k, T k ⊆ positiveCone ℝ) ∧
      (∀ x : ℝ, (egyptianReps T x).Finite) ∧
      ¬ ∃ f : ℕ → ℝ, (∀ m, f m ∈ classicalEgyptianFractions n) ∧ StrictMono f := by
  intro T
  have hord : OrderRespectsTopology ℝ := (orderRespectsTopology_iff ℝ).mpr fun _ ↦ isOpen_Iio
  have hlcf : ∀ k, IsLocallyCofiniteAtZero (T k) :=
    fun _ ↦ isLocallyCofiniteAtZero_classicalUnitFractions
  have hpos : ∀ k, T k ⊆ positiveCone ℝ := by
    rintro _ x ⟨m, hm, rfl⟩
    rw [mem_positiveCone_iff]
    exact inv_pos.mpr (Nat.cast_pos.mpr hm)
  refine ⟨hord, hlcf, hpos, fun x ↦ thmFinite hlcf hpos x, ?_⟩
  rw [classicalEgyptianFractions_def]
  exact corNoStrictlyIncreasing hord hlcf hpos

end ClassicalEgyptianFractions

section WeightedEgyptianFractions

/-- The generator set `{a / b | a ∈ A, b ∈ B}` of weighted real Egyptian numbers. -/
def weightedEgyptianSet (A B : Set ℝ) : Set ℝ :=
  {x : ℝ | ∃ a ∈ A, ∃ b ∈ B, x = a / b}

/-- Definitional equality for `weightedEgyptianSet`. -/
theorem weightedEgyptianSet_def (A B : Set ℝ) :
    weightedEgyptianSet A B = {x : ℝ | ∃ a ∈ A, ∃ b ∈ B, x = a / b} := by
  rfl

/-- Characterization of membership in `weightedEgyptianSet`. -/
@[simp]
lemma mem_weightedEgyptianSet_iff {A B : Set ℝ} {x : ℝ} :
    x ∈ weightedEgyptianSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a / b := by
  rfl

/-- Every element of `weightedEgyptianSet A B` is positive when `A, B ⊆ (0, ∞)`. -/
lemma weightedEgyptianSet_subset_pos {A B : Set ℝ}
    (hA : A ⊆ Set.Ioi 0) (hB : B ⊆ Set.Ioi 0) :
    weightedEgyptianSet A B ⊆ Set.Ioi 0 := by
  rintro x ⟨a, ha, b, hb, rfl⟩
  exact div_pos (hA ha) (hB hb)

/-- Exact complement formula (with `b ≤ a / ε`) for `weightedEgyptianSet A B \ (0, ε)` and
`weightedEgyptianSet A B \ (-ε, ε)` when `A, B ⊆ (0, ∞)` and `ε > 0`. -/
theorem weightedEgyptianSet_sdiff_Ioo_eq {A B : Set ℝ}
    (hA : A ⊆ Set.Ioi 0) (hB : B ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    weightedEgyptianSet A B \ Set.Ioo (-ε) ε =
      ⋃ a ∈ A, (fun b : ℝ ↦ a / b) '' {b ∈ B | b ≤ a / ε} := by
  ext x
  simp only [mem_sdiff, mem_weightedEgyptianSet_iff, mem_Ioo, not_and, not_lt, mem_iUnion,
    mem_image, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hnot⟩
    have hap : 0 < a := hA ha
    have hbp : 0 < b := hB hb
    have hpos : 0 < a / b := div_pos hap hbp
    have hge : ε ≤ a / b := hnot (by linarith)
    refine ⟨a, ha, b, ⟨hb, ?_⟩, rfl⟩
    rw [le_div_iff₀ hbp] at hge
    rw [le_div_iff₀ hε]
    linarith
  · rintro ⟨a, ha, b, ⟨hb, hle⟩, rfl⟩
    have hbp : 0 < b := hB hb
    have hge : ε ≤ a / b := by
      rw [le_div_iff₀ hbp]
      rw [le_div_iff₀ hε] at hle
      linarith
    exact ⟨⟨a, ha, b, hb, rfl⟩, fun _ ↦ hge⟩

/-- Countability of `weightedEgyptianSet A B` when `A` is countable and `B` is discrete in
`ℝ`. -/
theorem countable_weightedEgyptianSet {A B : Set ℝ} (hA : A.Countable)
    (hB_disc : DiscreteTopology B) : (weightedEgyptianSet A B).Countable := by
  have : DiscreteTopology B := hB_disc
  have hB_cnt : B.Countable :=
    countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
  have hprod : (A ×ˢ B).Countable := hA.prod hB_cnt
  have himg : weightedEgyptianSet A B ⊆ (fun p : ℝ × ℝ ↦ p.1 / p.2) '' (A ×ˢ B) := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  exact (hprod.image _).mono himg

/-- Any closed discrete subset `B ⊆ ℝ` has finite intersection with every bounded interval
`(-∞, M]` once bounded below (e.g. `B ⊆ (0, ∞)`). -/
lemma finite_inter_Iic_of_isClosed_discrete {B : Set ℝ} (hB_pos : B ⊆ Set.Ioi 0)
    (hB_cl : IsClosed B) (hB_disc : DiscreteTopology B) (M : ℝ) :
    (B ∩ Set.Iic M).Finite := by
  have hsub : B ∩ Set.Iic M = B ∩ Set.Icc 0 M := by
    ext b
    exact ⟨fun ⟨hb, hbM⟩ ↦ ⟨hb, (hB_pos hb).le, hbM⟩, fun ⟨hb, _, hbM⟩ ↦ ⟨hb, hbM⟩⟩
  rw [hsub]
  have hcpct : IsCompact (B ∩ Set.Icc 0 M) := isCompact_Icc.inter_left hB_cl
  have hdisc : IsDiscrete (B ∩ Set.Icc 0 M) :=
    (isDiscrete_iff_discreteTopology.mpr hB_disc).mono Set.inter_subset_left
  exact hcpct.finite hdisc

/-- If `A ⊆ (0, ∞)` is finite and `B ⊆ (0, ∞)` is closed and discrete in `ℝ`, then
`weightedEgyptianSet A B` is locally cofinite at `0`. -/
theorem isLocallyCofiniteAtZero_weightedEgyptianSet {A B : Set ℝ}
    (hA_fin : A.Finite) (hA_pos : A ⊆ Set.Ioi 0) (hB_pos : B ⊆ Set.Ioi 0)
    (hB_cl : IsClosed B) (hB_disc : DiscreteTopology B) :
    IsLocallyCofiniteAtZero (weightedEgyptianSet A B) := by
  rw [isLocallyCofiniteAtZero_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    exact (lt_irrefl 0) (weightedEgyptianSet_subset_pos hA_pos hB_pos h0)
  · intro u hu h0u
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu 0 h0u
    have hIoo_sub : Set.Ioo (-ε) ε ⊆ u := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact hx
    have hdiff_sub : weightedEgyptianSet A B \ u ⊆
        weightedEgyptianSet A B \ Set.Ioo (-ε) ε :=
      sdiff_subset_sdiff_right hIoo_sub
    rw [weightedEgyptianSet_sdiff_Ioo_eq hA_pos hB_pos hε] at hdiff_sub
    refine Finite.subset ?_ hdiff_sub
    refine hA_fin.biUnion fun a _ ↦ ?_
    exact (finite_inter_Iic_of_isClosed_discrete hB_pos hB_cl hB_disc (a / ε)).image _

/-- If `A_k ⊆ (0, ∞)` are finite and `B_k ⊆ (0, ∞)` are closed and discrete in `ℝ`, then the
`n`-term weighted Egyptian set `E_n` is nowhere dense in `ℝ`. -/
theorem isNowhereDense_weightedEgyptianFractions {n : ℕ} {A B : Fin n → Set ℝ}
    (hA_fin : ∀ k, (A k).Finite) (hA_pos : ∀ k, A k ⊆ Set.Ioi 0)
    (hB_pos : ∀ k, B k ⊆ Set.Ioi 0) (hB_cl : ∀ k, IsClosed (B k))
    (hB_disc : ∀ k, DiscreteTopology (B k)) :
    IsNowhereDense (egyptianSum (fun k ↦ weightedEgyptianSet (A k) (B k))) := by
  cases n with
  | zero =>
    rw [egyptianSum_zero]
    exact isNowhereDense_of_isClosed_of_countable isClosed_singleton (Set.countable_singleton 0)
  | succ m =>
    have hT_lcf : ∀ k, IsLocallyCofiniteAtZero (weightedEgyptianSet (A k) (B k)) :=
      fun k ↦ isLocallyCofiniteAtZero_weightedEgyptianSet (hA_fin k) (hA_pos k) (hB_pos k)
        (hB_cl k) (hB_disc k)
    have hcpct : IsCompact
        (egyptianPrimeSum (fun k ↦ weightedEgyptianSet (A k) (B k))) :=
      thmCPCT hT_lcf
    have hcnt : (egyptianPrimeSum (fun k ↦ weightedEgyptianSet (A k) (B k))).Countable :=
      countable_egyptianPrimeSum fun k ↦
        countable_weightedEgyptianSet (hA_fin k).countable (hB_disc k)
    have hnwd : IsNowhereDense
        (egyptianPrimeSum (fun k ↦ weightedEgyptianSet (A k) (B k))) :=
      isNowhereDense_of_isClosed_of_countable hcpct.isClosed hcnt
    exact hnwd.mono (egyptianSum_subset_egyptianPrimeSum _)

/-- Unconditional 1-term remark: a single weighted set `weightedEgyptianSet A B` with `A`
finite, `A, B ⊆ (0, ∞)`, and `DiscreteTopology B` is still nowhere dense in `ℝ` (without
requiring `IsClosed B`). -/
theorem isNowhereDense_weightedEgyptianSet_of_discrete {A B : Set ℝ}
    (hA_fin : A.Finite) (hA_pos : A ⊆ Set.Ioi 0) (hB_pos : B ⊆ Set.Ioi 0)
    (hB_disc : DiscreteTopology B) :
    IsNowhereDense (weightedEgyptianSet A B) := by
  have himg_eq : weightedEgyptianSet A B = ⋃ a ∈ A, (fun b : ℝ ↦ a / b) '' B := by
    ext x
    simp only [mem_weightedEgyptianSet_iff, mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  rw [himg_eq]
  have hdiscr_nwd : ∀ S : Set ℝ, DiscreteTopology S → IsNowhereDense S := by
    intro S hS_disc
    rw [isNowhereDense_iff_forall_notMem_nhds]
    intro x hx hnhds
    have hnhds_sub : ({⟨x, hx⟩} : Set S) ∈ 𝓝 (⟨x, hx⟩ : S) :=
      discreteTopology_iff_singleton_mem_nhds.mp hS_disc ⟨x, hx⟩
    rw [nhds_subtype, Filter.mem_comap] at hnhds_sub
    obtain ⟨t, ht_nhds, ht_sub⟩ := hnhds_sub
    obtain ⟨u, hu_t, hu_open, hxu⟩ := mem_nhds_iff.mp ht_nhds
    have hx_int : x ∈ interior (closure S) := mem_interior_iff_mem_nhds.mpr hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hu_open.inter isOpen_interior) x ⟨hxu, hx_int⟩
    let y : ℝ := x + ε / 2
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [y]
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have hy_mem : y ∈ u ∩ interior (closure S) := hball hy_ball
    have hy_cl : y ∈ closure S := interior_subset hy_mem.2
    have hy_ne : y ≠ x := by dsimp [y]; linarith
    have hy_open : IsOpen (u \ {x}) := hu_open.sdiff isClosed_singleton
    obtain ⟨z, hz_mem, hzS⟩ := mem_closure_iff.mp hy_cl (u \ {x}) hy_open ⟨hy_mem.1, hy_ne⟩
    have hz_eq : (⟨z, hzS⟩ : S) = ⟨x, hx⟩ :=
      Set.mem_singleton_iff.mp (ht_sub (hu_t hz_mem.1))
    exact hz_mem.2 (congrArg Subtype.val hz_eq)
  have himg_fin : (⋃ a ∈ A, (fun b : ℝ ↦ a / b) '' B) =
      ⋃ a ∈ hA_fin.toFinset, (fun b : ℝ ↦ a / b) '' B := by
    ext z
    simp [hA_fin.mem_toFinset]
  rw [himg_fin]
  refine IsNowhereDense.biUnion fun a ha ↦ ?_
  have haA : a ∈ A := hA_fin.mem_toFinset.mp ha
  refine hdiscr_nwd ((fun b : ℝ ↦ a / b) '' B) (discreteTopology_iff_singleton_mem_nhds.mpr ?_)
  rintro ⟨x, b, hb, rfl⟩
  have hnhds_b : ({⟨b, hb⟩} : Set B) ∈ 𝓝 (⟨b, hb⟩ : B) :=
    discreteTopology_iff_singleton_mem_nhds.mp hB_disc ⟨b, hb⟩
  rw [nhds_subtype, Filter.mem_comap] at hnhds_b
  obtain ⟨t, ht_nhds, ht_sub⟩ := hnhds_b
  have hax_pos : 0 < a / b := div_pos (hA_pos haA) (hB_pos hb)
  have hcont : ContinuousAt (fun y : ℝ ↦ a / y) (a / b) :=
    continuousAt_const.div continuousAt_id hax_pos.ne'
  have ht_pre : (fun y : ℝ ↦ a / y) ⁻¹' t ∈ 𝓝 (a / b) := by
    apply hcont.preimage_mem_nhds
    have hab_eq : a / (a / b) = b := by field_simp [(hA_pos haA).ne', (hB_pos hb).ne']
    rw [hab_eq]
    exact ht_nhds
  rw [nhds_subtype, Filter.mem_comap]
  refine ⟨(fun y : ℝ ↦ a / y) ⁻¹' t, ht_pre, ?_⟩
  rintro ⟨y, b', hb', rfl⟩ hy
  have hb'_eq : (⟨b', hb'⟩ : B) = ⟨b, hb⟩ := Set.mem_singleton_iff.mp <| ht_sub <| by
    have hab'_eq : a / (a / b') = b' := by field_simp [(hA_pos haA).ne', (hB_pos hb').ne']
    change a / (a / b') ∈ t at hy
    rwa [hab'_eq] at hy
  exact Set.mem_singleton_iff.mpr (Subtype.ext (congrArg (fun p : B ↦ a / (p : ℝ)) hb'_eq))

end WeightedEgyptianFractions

end Papers.arxiv_2410_24165
