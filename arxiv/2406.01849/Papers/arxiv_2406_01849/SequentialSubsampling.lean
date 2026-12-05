module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_01849.Conditioning

import TauCeti.Probability.ConditionalProbability

/-!
# Sequential Hitting-Time Subsampling and Mutual Independence

This module formalizes the sequential hitting-time subsampling construction for an i.i.d. sequence
`Z : ℕ → Ω → α` visiting a measurable set `S : Set α` of nonzero probability (`arXiv:2406.01849`).
Almost surely the recursive hitting indices `hittingIndex Z S` are strictly increasing, and the
subsampled sequence `hittingSubsample Z S` is mutually independent with common marginal law
`(P.map (Z 0))[|S]`, with bivariate specialization to `S = A ×ˢ B`.

## Main declarations

* `hittingIndex`, `hittingIndex_zero`, `hittingIndex_succ`, `hittingSubsample`,
  `hittingSubsample_def`, `hittingSubsample_apply`.
* `measurable_hittingIndex`, `measurable_hittingSubsample`, `ae_infinite_mem_of_iid`,
  `ae_strictMono_hittingIndex_and_mem`, `measure_iInter_hittingSubsample_eq`,
  `hittingSubsample_measure_preimage`, `map_hittingSubsample_eq_cond`, `iIndepFun_hittingSubsample`.
* `hittingSubsample_rectEvent_measure_preimage`, `map_hittingSubsample_rectEvent_eq_cond`,
  `iIndepFun_hittingSubsample_rectEvent`.

## Source correspondence

* `arXiv:2406.01849`: Section 5 (sequential hitting-time subsampling).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

/-! ### 1. Recursive Hitting Indices and Subsampled Observations -/

section SequentialSubsamplingDefs

variable {Ω α : Type*}

/-- Recursive hitting index `N_k(ω)` of the `(k + 1)`-th visit of `n ↦ Z n ω` to `S`. -/
def hittingIndex (Z : ℕ → Ω → α) (S : Set α) : ℕ → Ω → ℕ
  | 0, ω => sInf {n : ℕ | Z n ω ∈ S}
  | k + 1, ω => sInf {n : ℕ | hittingIndex Z S k ω < n ∧ Z n ω ∈ S}

/-- Initial hitting index `hittingIndex Z S 0 ω` as `sInf {n : ℕ | Z n ω ∈ S}`. -/
@[simp, grind =] theorem hittingIndex_zero (Z : ℕ → Ω → α) (S : Set α) (ω : Ω) :
    hittingIndex Z S 0 ω = sInf {n : ℕ | Z n ω ∈ S} := by rfl

/-- Recursive step `hittingIndex Z S (k + 1) ω` as the least visit index strictly above step `k`. -/
@[simp, grind =] theorem hittingIndex_succ (Z : ℕ → Ω → α) (S : Set α) (k : ℕ) (ω : Ω) :
    hittingIndex Z S (k + 1) ω = sInf {n : ℕ | hittingIndex Z S k ω < n ∧ Z n ω ∈ S} := by rfl

/-- Sequentially subsampled observation `Z (hittingIndex Z S k ω) ω` at the `k`-th visit to `S`. -/
def hittingSubsample (Z : ℕ → Ω → α) (S : Set α) (k : ℕ) (ω : Ω) : α :=
  Z (hittingIndex Z S k ω) ω

/-- Definitional unfolding of `hittingSubsample`. -/
theorem hittingSubsample_def (Z : ℕ → Ω → α) (S : Set α) (k : ℕ) :
    hittingSubsample Z S k = fun ω ↦ Z (hittingIndex Z S k ω) ω := by rfl

/-- Pointwise evaluation of `hittingSubsample Z S k ω`. -/
@[simp, grind =] theorem hittingSubsample_apply (Z : ℕ → Ω → α) (S : Set α) (k : ℕ) (ω : Ω) :
    hittingSubsample Z S k ω = Z (hittingIndex Z S k ω) ω := by rfl

private lemma hittingIndex_comp_path (Z : ℕ → Ω → α) (S : Set α) (k : ℕ) (ω : Ω) :
    hittingIndex Z S k ω = hittingIndex (fun r (z : ℕ → α) ↦ z r) S k (fun r ↦ Z r ω) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [hittingIndex_succ, ih]

private lemma strictMono_hittingIndex_and_mem_of_infinite {Z : ℕ → Ω → α} {S : Set α} {ω : Ω}
    (hinf : {n : ℕ | Z n ω ∈ S}.Infinite) :
    StrictMono (fun k ↦ hittingIndex Z S k ω) ∧ ∀ k, hittingSubsample Z S k ω ∈ S := by
  have hstep : ∀ k, hittingSubsample Z S k ω ∈ S ∧
      (∀ k', k = k' + 1 → hittingIndex Z S k' ω < hittingIndex Z S k ω) := fun k ↦ by
    induction k with
    | zero =>
      exact ⟨by rw [hittingSubsample_apply, hittingIndex_zero]; exact Nat.sInf_mem hinf.nonempty,
        fun _ hk ↦ by omega⟩
    | succ k _ =>
      obtain ⟨m, hm_mem, hm_gt⟩ := hinf.exists_gt (hittingIndex Z S k ω)
      have hsInf := Nat.sInf_mem (s := {n : ℕ | hittingIndex Z S k ω < n ∧ Z n ω ∈ S})
        ⟨m, hm_gt, hm_mem⟩
      refine ⟨by rw [hittingSubsample_apply, hittingIndex_succ]; exact hsInf.2, fun k' hk' ↦ ?_⟩
      obtain rfl : k' = k := by omega
      rw [hittingIndex_succ]; exact hsInf.1
  exact ⟨strictMono_nat_of_lt_succ fun k ↦ (hstep (k + 1)).2 k rfl, fun k ↦ (hstep k).1⟩

private lemma hittingIndex_succ_eq_add_shift {Z : ℕ → Ω → α} {S : Set α} {ω : Ω} {n₀ : ℕ}
    (hinf : {r : ℕ | Z (n₀ + 1 + r) ω ∈ S}.Infinite) (h0 : hittingIndex Z S 0 ω = n₀) (k : ℕ) :
    hittingIndex Z S (k + 1) ω =
      n₀ + 1 + hittingIndex (fun r ω' ↦ Z (n₀ + 1 + r) ω') S k ω := by
  set Z' : ℕ → Ω → α := fun r ω' ↦ Z (n₀ + 1 + r) ω'
  induction k with
  | zero =>
    rw [hittingIndex_succ, h0, hittingIndex_zero]
    have h0_mem : Z' (sInf {r : ℕ | Z' r ω ∈ S}) ω ∈ S := Nat.sInf_mem hinf.nonempty
    refine le_antisymm (Nat.sInf_le ⟨by omega, h0_mem⟩) ?_
    obtain ⟨hlt, hmem⟩ := Nat.sInf_mem (s := {n : ℕ | n₀ < n ∧ Z n ω ∈ S})
      ⟨n₀ + 1 + sInf {r : ℕ | Z' r ω ∈ S}, by omega, h0_mem⟩
    have hle : sInf {r : ℕ | Z' r ω ∈ S} ≤ sInf {n : ℕ | n₀ < n ∧ Z n ω ∈ S} - (n₀ + 1) := by
      apply Nat.sInf_le; change Z (n₀ + 1 + (_ - (n₀ + 1))) ω ∈ S
      rwa [Nat.add_sub_of_le (by omega)]
    omega
  | succ k ih =>
    rw [hittingIndex_succ, ih, hittingIndex_succ]
    obtain ⟨r₁, hr₁_mem, hr₁_gt⟩ := hinf.exists_gt (hittingIndex Z' S k ω)
    obtain ⟨_, hmem'⟩ := Nat.sInf_mem (s := {r : ℕ | hittingIndex Z' S k ω < r ∧ Z' r ω ∈ S})
      ⟨r₁, hr₁_gt, hr₁_mem⟩
    set r₀ := sInf {r : ℕ | hittingIndex Z' S k ω < r ∧ Z' r ω ∈ S}
    refine le_antisymm (Nat.sInf_le ⟨by omega, hmem'⟩) ?_
    obtain ⟨hlt, hmem⟩ := Nat.sInf_mem
      (s := {n : ℕ | n₀ + 1 + hittingIndex Z' S k ω < n ∧ Z n ω ∈ S}) ⟨n₀ + 1 + r₀, by omega, hmem'⟩
    have hle : r₀ ≤ sInf {n : ℕ | n₀ + 1 + hittingIndex Z' S k ω < n ∧ Z n ω ∈ S} - (n₀ + 1) := by
      refine Nat.sInf_le ⟨by omega, ?_⟩; change Z (n₀ + 1 + (_ - (n₀ + 1))) ω ∈ S
      rwa [Nat.add_sub_of_le (by omega)]
    omega

private lemma hittingIndex_zero_piece_eq {Z : ℕ → Ω → α} {S : Set α} {m : ℕ}
    {D : Fin (m + 1) → Set α} (n₀ : ℕ) :
    let Z' : ℕ → Ω → α := fun r ω ↦ Z (n₀ + 1 + r) ω
    let Ω_inf : Set Ω := {ω | {n : ℕ | Z n ω ∈ S}.Infinite}
    let Ω'_inf : Set Ω := {ω | {r : ℕ | Z' r ω ∈ S}.Infinite}
    Ω_inf ∩ hittingIndex Z S 0 ⁻¹' {n₀} ∩ (⋂ j : Fin (m + 1), hittingSubsample Z S j ⁻¹' D j) =
      ((⋂ i : Fin n₀, Z i ⁻¹' Sᶜ) ∩ Z n₀ ⁻¹' (S ∩ D 0)) ∩
        (Ω'_inf ∩ ⋂ j : Fin m, hittingSubsample Z' S j ⁻¹' D j.succ) := by
  intro Z' Ω_inf Ω'_inf
  have hΩ'_eq : Ω_inf = Ω'_inf := by
    ext ω; simp only [Ω_inf, Ω'_inf, Z', mem_ofPred_eq]
    refine ⟨fun hinf hfin ↦ ?_, fun hinf hfin ↦
      hinf (hfin.preimage (f := fun r ↦ n₀ + 1 + r) fun _ _ _ _ h ↦ add_left_cancel h)⟩
    classical
    obtain ⟨n, hnS, hnB⟩ := hinf.exists_gt (n₀ + 1 + (hfin.toFinset.sup id + 1))
    have hr : Z (n₀ + 1 + (n - (n₀ + 1))) ω ∈ S := by rwa [Nat.add_sub_of_le (by omega)]
    have hle := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hr)
    dsimp only [id] at hle; omega
  ext ω
  simp only [hΩ'_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter, mem_compl_iff,
    hittingSubsample_apply]
  constructor
  · rintro ⟨⟨hinf', hhit0⟩, hall⟩
    have hmemS0 : Z n₀ ω ∈ S := hhit0 ▸ Nat.sInf_mem (hΩ'_eq ▸ hinf').nonempty
    have hnotS : ∀ i : Fin n₀, Z i ω ∉ S := fun i hi ↦ by
      have hle : hittingIndex Z S 0 ω ≤ i := Nat.sInf_le hi; omega
    refine ⟨⟨hnotS, hmemS0, by simpa [hhit0] using hall 0⟩, hinf', fun j ↦ ?_⟩
    have hj := hall j.succ
    rwa [Fin.val_succ, hittingIndex_succ_eq_add_shift hinf' hhit0 j] at hj
  · rintro ⟨⟨hnotS, hmemS0, hmemD0⟩, hinf', hB⟩
    have hhit0 : hittingIndex Z S 0 ω = n₀ := by
      rw [hittingIndex_zero]; refine le_antisymm (Nat.sInf_le hmemS0) ?_
      by_contra hlt
      exact hnotS ⟨_, not_le.mp hlt⟩ (Nat.sInf_mem (s := {n : ℕ | Z n ω ∈ S}) ⟨n₀, hmemS0⟩)
    refine ⟨⟨hinf', hhit0⟩, Fin.cases (by simpa [hhit0] using hmemD0) fun j' ↦ ?_⟩
    rw [Fin.val_succ, hittingIndex_succ_eq_add_shift hinf' hhit0 j']; exact hB j'

end SequentialSubsamplingDefs

/-! ### 2. Subsample Conditional Law, Mutual Independence, and Bivariate Rectangles -/

section SequentialSubsamplingLaw

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

private lemma measurable_sInf_nat {A : Ω → Set ℕ} (hA : ∀ n : ℕ, MeasurableSet {ω | n ∈ A ω}) :
    Measurable (fun ω ↦ sInf (A ω)) := by
  refine measurable_to_countable' fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · have heq : (fun ω ↦ sInf (A ω)) ⁻¹' {0} = {ω | 0 ∈ A ω} ∪ ⋂ n : ℕ, {ω | n ∈ A ω}ᶜ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, Nat.sInf_eq_zero,
        Set.eq_empty_iff_forall_notMem, mem_union, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    rw [heq]; exact (hA 0).union (MeasurableSet.iInter fun n ↦ (hA n).compl)
  · have heq : (fun ω ↦ sInf (A ω)) ⁻¹' {m} =
        {ω | m ∈ A ω} ∩ ⋂ i ∈ Finset.range m, {ω | i ∈ A ω}ᶜ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq,
        Finset.mem_range, mem_iInter, mem_compl_iff]
      refine ⟨fun hs ↦ ?_, fun ⟨hmA, hlt⟩ ↦ le_antisymm (Nat.sInf_le hmA) ?_⟩
      · have hne : (A ω).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at hs
          exact hm hs.symm
        refine ⟨by rw [← hs]; exact Nat.sInf_mem hne, fun i hi hmem_i ↦ ?_⟩
        have hle : m ≤ i := by rw [← hs]; exact Nat.sInf_le hmem_i
        omega
      · by_contra hlt_sInf; exact hlt (sInf (A ω)) (not_le.mp hlt_sInf) (Nat.sInf_mem ⟨m, hmA⟩)
    rw [heq]; exact (hA m).inter (Finset.measurableSet_biInter _ fun i _ ↦ (hA i).compl)

/-- Every hitting index `hittingIndex Z S k` is measurable when each `Z n` and `S` are. -/
theorem measurable_hittingIndex {Z : ℕ → Ω → α} (hZ_meas : ∀ n, Measurable (Z n))
    {S : Set α} (hS : MeasurableSet S) (k : ℕ) : Measurable (hittingIndex Z S k) := by
  induction k with
  | zero => rw [funext (hittingIndex_zero Z S)]; exact measurable_sInf_nat fun n ↦ hZ_meas n hS
  | succ k ih =>
    rw [funext (hittingIndex_succ Z S k)]
    exact measurable_sInf_nat fun n ↦ (ih (measurableSet_Iio (a := n))).inter (hZ_meas n hS)

/-- Every subsample `hittingSubsample Z S k` is measurable when each `Z n` and `S` are. -/
theorem measurable_hittingSubsample {Z : ℕ → Ω → α} (hZ_meas : ∀ n, Measurable (Z n))
    {S : Set α} (hS : MeasurableSet S) (k : ℕ) : Measurable (hittingSubsample Z S k) := by
  intro D hD
  have heq : hittingSubsample Z S k ⁻¹' D = ⋃ n : ℕ, hittingIndex Z S k ⁻¹' {n} ∩ Z n ⁻¹' D := by
    ext ω; simp only [mem_preimage, hittingSubsample_apply, mem_iUnion, mem_inter_iff,
      mem_singleton_iff]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hn, h⟩ ↦ hn ▸ h⟩
  rw [heq]; exact MeasurableSet.iUnion fun n ↦
    (measurable_hittingIndex hZ_meas hS k (measurableSet_singleton n)).inter (hZ_meas n hD)

private lemma measurableSet_infinite_mem {Z : ℕ → Ω → α} (hZ_meas : ∀ n, Measurable (Z n))
    {S : Set α} (hS : MeasurableSet S) : MeasurableSet {ω | {n : ℕ | Z n ω ∈ S}.Infinite} := by
  have heq : {ω | {n : ℕ | Z n ω ∈ S}.Infinite} = ⋂ m : ℕ, ⋃ j : ℕ, Z (m + j) ⁻¹' S := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage]
    refine ⟨fun hinf m ↦ ?_, fun hall hfin ↦ ?_⟩
    · obtain ⟨n, hnS, hnm⟩ := hinf.exists_gt m
      exact ⟨n - m, by rwa [Nat.add_sub_of_le hnm.le]⟩
    · classical
      obtain ⟨j, hj⟩ := hall (hfin.toFinset.sup id + 1)
      have hle := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hj)
      dsimp only [id] at hle; omega
  rw [heq]; exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun j ↦ hZ_meas (m + j) hS

private lemma measure_inter_eq_of_compl_null {P : Measure Ω} {A B : Set Ω} (hA : P Aᶜ = 0) :
    P (A ∩ B) = P B := by
  have hdiff : P (B \ A) = 0 := measure_mono_null (fun _ h ↦ h.2) hA
  refine le_antisymm (measure_mono inter_subset_right) ?_
  calc P B = P (A ∩ B ∪ B \ A) := by rw [inter_comm, inter_union_sdiff]
    _ ≤ P (A ∩ B) + P (B \ A) := measure_union_le _ _
    _ = P (A ∩ B) := by rw [hdiff, add_zero]

/-- For an i.i.d. sequence `Z` and measurable `S` with `P (Z 0 ⁻¹' S) ≠ 0`, almost every
trajectory visits `S` infinitely often. -/
theorem ae_infinite_mem_of_iid {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → α}
    (hZ_meas : ∀ n, Measurable (Z n)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P) {S : Set α} (hS : MeasurableSet S)
    (hpos : P (Z 0 ⁻¹' S) ≠ 0) : ∀ᵐ ω ∂P, {n : ℕ | Z n ω ∈ S}.Infinite := by
  rw [ae_iff]
  have hcompl : {ω | ¬ {n : ℕ | Z n ω ∈ S}.Infinite} ⊆ ⋃ m : ℕ, ⋂ j : ℕ, Z (m + j) ⁻¹' Sᶜ := by
    intro ω hfin; rw [mem_ofPred_eq, Set.not_infinite] at hfin; classical
    set B : ℕ := hfin.toFinset.sup id + 1
    refine mem_iUnion.mpr ⟨B, mem_iInter.mpr fun j (hmem : Z (B + j) ω ∈ S) ↦ ?_⟩
    have hle := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
    dsimp only [id] at hle; omega
  refine measure_mono_null hcompl (measure_iUnion_null_iff.mpr fun m ↦ ?_)
  set q : ℝ≥0∞ := P (Z 0 ⁻¹' Sᶜ)
  have hq_lt_one : q < 1 := by
    have hsum : P (Z 0 ⁻¹' S) + q = 1 := by
      dsimp only [q]; rw [show Z 0 ⁻¹' Sᶜ = (Z 0 ⁻¹' S)ᶜ from rfl,
        measure_add_measure_compl (hZ_meas 0 hS), measure_univ]
    refine lt_of_le_of_ne prob_le_one fun hq1 ↦ hpos ?_
    rw [hq1] at hsum; exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by rw [hsum, zero_add])
  have hbound : ∀ M : ℕ, P (⋂ j : ℕ, Z (m + j) ⁻¹' Sᶜ) ≤ q ^ M := fun M ↦ by
    let F : Finset ℕ := (Finset.range M).image (m + ·)
    have hsub : (⋂ j : ℕ, Z (m + j) ⁻¹' Sᶜ) ⊆ ⋂ i ∈ F, Z i ⁻¹' Sᶜ := fun ω hω ↦ by
      simp only [F, Finset.mem_image, Finset.mem_range, mem_iInter, forall_exists_index, and_imp]
      rintro i j _ rfl; exact mem_iInter.mp hω j
    calc P (⋂ j : ℕ, Z (m + j) ⁻¹' Sᶜ) ≤ P (⋂ i ∈ F, Z i ⁻¹' Sᶜ) := measure_mono hsub
      _ = ∏ i ∈ F, P (Z i ⁻¹' Sᶜ) := hZ_indep.measure_inter_preimage_eq_mul F fun _ _ ↦ hS.compl
      _ = ∏ j ∈ Finset.range M, P (Z (m + j) ⁻¹' Sᶜ) :=
          Finset.prod_image fun _ _ _ _ h ↦ add_left_cancel h
      _ = ∏ _j ∈ Finset.range M, q :=
          Finset.prod_congr rfl fun j _ ↦ (hZ_ident (m + j)).measure_mem_eq hS.compl
      _ = q ^ M := by simp
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt_one)
    hbound) bot_le

/-- For an i.i.d. sequence `Z` and measurable `S` with `P (Z 0 ⁻¹' S) ≠ 0`, almost surely
`k ↦ hittingIndex Z S k ω` is strictly increasing and every `hittingSubsample Z S k ω ∈ S`. -/
theorem ae_strictMono_hittingIndex_and_mem {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} (hZ_meas : ∀ n, Measurable (Z n)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P) {S : Set α} (hS : MeasurableSet S)
    (hpos : P (Z 0 ⁻¹' S) ≠ 0) :
    ∀ᵐ ω ∂P, StrictMono (fun k ↦ hittingIndex Z S k ω) ∧ ∀ k, hittingSubsample Z S k ω ∈ S := by
  filter_upwards [ae_infinite_mem_of_iid hZ_meas hZ_indep hZ_ident hS hpos] with ω hinf
  exact strictMono_hittingIndex_and_mem_of_infinite hinf

/-- **Finite cylinder factorization for sequential hitting-time subsampling**: the joint
probability that the first `m` subsamples land in measurable `D 0, …, D (m - 1)` equals the
product of the conditional probabilities `(P[|Z 0 ⁻¹' S]) (Z 0 ⁻¹' D j)`. -/
theorem measure_iInter_hittingSubsample_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} (hZ_meas : ∀ n, Measurable (Z n)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P) {S : Set α} (hS : MeasurableSet S)
    (hpos : P (Z 0 ⁻¹' S) ≠ 0) (m : ℕ) {D : Fin m → Set α} (hD : ∀ j, MeasurableSet (D j)) :
    P (⋂ j : Fin m, hittingSubsample Z S j ⁻¹' D j) =
      ∏ j : Fin m, (P[|Z 0 ⁻¹' S]) (Z 0 ⁻¹' D j) := by
  induction m generalizing Z with
  | zero => simp
  | succ m ih =>
    set E : Set Ω := ⋂ j : Fin (m + 1), hittingSubsample Z S j ⁻¹' D j
    set Ω_inf : Set Ω := {ω | {n : ℕ | Z n ω ∈ S}.Infinite}
    have hΩ_inf_null : P Ω_infᶜ = 0 :=
      ae_iff.mp (ae_infinite_mem_of_iid hZ_meas hZ_indep hZ_ident hS hpos)
    let piece : ℕ → Set Ω := fun n₀ ↦ Ω_inf ∩ hittingIndex Z S 0 ⁻¹' {n₀} ∩ E
    have hpiece_meas : ∀ n₀, MeasurableSet (piece n₀) := fun n₀ ↦
      ((measurableSet_infinite_mem hZ_meas hS).inter
        (measurable_hittingIndex hZ_meas hS 0 (measurableSet_singleton n₀))).inter
        (MeasurableSet.iInter fun j ↦ measurable_hittingSubsample hZ_meas hS j (hD j))
    have hpiece_disj : Pairwise fun n₁ n₂ ↦ Disjoint (piece n₁) (piece n₂) := fun _ _ hn ↦
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦
        hn ((mem_singleton_iff.mp h₁.1.2).symm.trans (mem_singleton_iff.mp h₂.1.2))
    have hpart : Ω_inf ∩ E = ⋃ n₀ : ℕ, piece n₀ := by
      ext ω; simp only [piece, mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hittingIndex Z S 0 ω, ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    set p : ℝ≥0∞ := P (Z 0 ⁻¹' S)
    set q : ℝ≥0∞ := P (Z 0 ⁻¹' Sᶜ)
    have hq_eq : q = 1 - p := by
      have hpq : p + q = 1 := by
        dsimp only [p, q]; rw [show Z 0 ⁻¹' Sᶜ = (Z 0 ⁻¹' S)ᶜ from rfl,
          measure_add_measure_compl (hZ_meas 0 hS), measure_univ]
      rw [← hpq, ENNReal.add_sub_cancel_left (measure_ne_top P _)]
    have hpiece_prob : ∀ n₀ : ℕ, P (piece n₀) = q ^ n₀ * (P (Z 0 ⁻¹' (S ∩ D 0)) *
        ∏ j : Fin m, (P[|Z 0 ⁻¹' S]) (Z 0 ⁻¹' D j.succ)) := fun n₀ ↦ by
      let Z' : ℕ → Ω → α := fun r ω ↦ Z (n₀ + 1 + r) ω
      have hZ'_meas : ∀ r, Measurable (Z' r) := fun r ↦ hZ_meas (n₀ + 1 + r)
      have hZ'_indep : iIndepFun Z' P :=
        hZ_indep.precomp (g := fun r ↦ n₀ + 1 + r) fun _ _ h ↦ add_left_cancel h
      have hZ'_ident : ∀ r, IdentDistrib (Z' r) (Z' 0) P P :=
        fun r ↦ (hZ_ident (n₀ + 1 + r)).trans (hZ_ident (n₀ + 1 + 0)).symm
      have hZ'_pos : P (Z' 0 ⁻¹' S) ≠ 0 := by rwa [(hZ_ident (n₀ + 1 + 0)).measure_mem_eq hS]
      set A₀ : Set Ω := (⋂ i : Fin n₀, Z i ⁻¹' Sᶜ) ∩ Z n₀ ⁻¹' (S ∩ D 0)
      set B₀ : Set Ω := ⋂ j : Fin m, hittingSubsample Z' S j ⁻¹' D j.succ
      have hΩ'_null : P {ω | {r : ℕ | Z' r ω ∈ S}.Infinite}ᶜ = 0 :=
        ae_iff.mp (ae_infinite_mem_of_iid hZ'_meas hZ'_indep hZ'_ident hS hZ'_pos)
      have hAB_prob : P (piece n₀) = P (A₀ ∩ B₀) := by
        rw [show piece n₀ = A₀ ∩ ({ω | {r : ℕ | Z' r ω ∈ S}.Infinite} ∩ B₀) from
          hittingIndex_zero_piece_eq n₀, Set.inter_left_comm A₀ _ B₀]
        exact measure_inter_eq_of_compl_null hΩ'_null
      have hind_blocks :
          IndepFun (fun ω (i : Fin (n₀ + 1)) ↦ Z i ω) (fun ω (r : ℕ) ↦ Z' r ω) P :=
        (hZ_indep.indepFun_set (Set.Iio (n₀ + 1)) (Set.Ici (n₀ + 1))
          (Set.disjoint_left.mpr fun _ hk₁ hk₂ ↦ (not_le_of_gt (mem_Iio.mp hk₁)) (mem_Ici.mp hk₂))
          hZ_meas).comp
          (φ := fun f (i : Fin (n₀ + 1)) ↦ f ⟨i.val, i.isLt⟩)
          (ψ := fun f (r : ℕ) ↦ f ⟨n₀ + 1 + r, mem_Ici.mpr (Nat.le_add_right _ _)⟩)
          (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
          (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      let U₁ : Set (Fin (n₀ + 1) → α) :=
        (⋂ i : Fin n₀, (fun u : Fin (n₀ + 1) → α ↦ u i.castSucc) ⁻¹' Sᶜ) ∩
          (fun u : Fin (n₀ + 1) → α ↦ u (Fin.last n₀)) ⁻¹' (S ∩ D 0)
      let U₂ : Set (ℕ → α) := ⋂ j : Fin m, hittingSubsample (fun r z ↦ z r) S j ⁻¹' D j.succ
      have hfact_AB : P (A₀ ∩ B₀) = P A₀ * P B₀ := by
        have hA₀_pre : A₀ = (fun ω (i : Fin (n₀ + 1)) ↦ Z i ω) ⁻¹' U₁ := by
          ext ω; simp [A₀, U₁, Fin.val_castSucc]
        have hB₀_pre : B₀ = (fun ω (r : ℕ) ↦ Z' r ω) ⁻¹' U₂ := by
          ext ω; simp only [B₀, U₂, mem_iInter, mem_preimage, hittingSubsample_apply]
          exact forall_congr' fun j ↦ by rw [hittingIndex_comp_path Z' S j ω]
        rw [hA₀_pre, hB₀_pre]
        exact hind_blocks.measure_inter_preimage_eq_mul U₁ U₂
          ((MeasurableSet.iInter fun _ ↦ measurable_pi_apply _ hS.compl).inter
            (measurable_pi_apply _ (hS.inter (hD 0))))
          (MeasurableSet.iInter fun j ↦
            measurable_hittingSubsample (fun r ↦ measurable_pi_apply r) hS j (hD j.succ))
      have hPA₀ : P A₀ = q ^ n₀ * P (Z 0 ⁻¹' (S ∩ D 0)) := by
        let sets : ℕ → Set α := fun i ↦ if i < n₀ then Sᶜ else S ∩ D 0
        have hA₀_fin : A₀ = ⋂ i ∈ Finset.range (n₀ + 1), Z i ⁻¹' sets i := by
          ext ω; simp only [A₀, sets, mem_inter_iff, mem_iInter, mem_preimage, Finset.mem_range]
          refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun hall ↦
            ⟨fun i ↦ by simpa [sets, i.isLt] using hall i (by omega),
              by simpa [sets] using hall n₀ (by omega)⟩⟩
          split_ifs with hlt
          · exact h1 ⟨i, hlt⟩
          · obtain rfl : i = n₀ := by omega
            exact h2
        rw [hA₀_fin, hZ_indep.measure_inter_preimage_eq_mul (Finset.range (n₀ + 1))
          (fun i _ ↦ by dsimp [sets]; split_ifs; exacts [hS.compl, hS.inter (hD 0)]),
          Finset.prod_range_succ]
        have hinit : ∏ i ∈ Finset.range n₀, P (Z i ⁻¹' sets i) = q ^ n₀ := by
          rw [Finset.prod_congr rfl fun i hi ↦ by
            simp only [sets, Finset.mem_range.mp hi, ↓reduceIte]
            exact (hZ_ident i).measure_mem_eq hS.compl, Finset.prod_const, Finset.card_range]
        rw [hinit]; simp only [sets, lt_irrefl, ↓reduceIte]
        rw [(hZ_ident n₀).measure_mem_eq (hS.inter (hD 0))]
      have hPB₀ : P B₀ = ∏ j : Fin m, (P[|Z 0 ⁻¹' S]) (Z 0 ⁻¹' D j.succ) := by
        rw [ih hZ'_meas hZ'_indep hZ'_ident hZ'_pos (fun j ↦ hD j.succ)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [cond_apply (hZ'_meas 0 hS), cond_apply (hZ_meas 0 hS), ← preimage_inter,
          ← preimage_inter, (hZ_ident (n₀ + 1 + 0)).measure_mem_eq hS,
          (hZ_ident (n₀ + 1 + 0)).measure_mem_eq (hS.inter (hD j.succ))]
      rw [hAB_prob, hfact_AB, hPA₀, hPB₀, mul_assoc]
    rw [← measure_inter_eq_of_compl_null hΩ_inf_null, hpart, measure_iUnion hpiece_disj hpiece_meas]
    simp_rw [hpiece_prob]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, hq_eq,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, ← mul_assoc,
      show p⁻¹ * P (Z 0 ⁻¹' (S ∩ D 0)) = (P[|Z 0 ⁻¹' S]) (Z 0 ⁻¹' D 0) by
        rw [cond_apply (hZ_meas 0 hS), preimage_inter], Fin.prod_univ_succ]

/-- Every sequential hitting-time subsample `hittingSubsample Z S k` has preimage probabilities
matching the conditional law of `Z 0` given `Z 0 ⁻¹' S`. -/
theorem hittingSubsample_measure_preimage {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} (hZ_meas : ∀ n, Measurable (Z n)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P) {S : Set α} (hS : MeasurableSet S)
    (hpos : P (Z 0 ⁻¹' S) ≠ 0) (k : ℕ) {D : Set α} (hD : MeasurableSet D) :
    P (hittingSubsample Z S k ⁻¹' D) = (P[|Z 0 ⁻¹' S]) (Z 0 ⁻¹' D) := by
  let D' : Fin (k + 1) → Set α := fun j ↦ if (j : ℕ) = k then D else Set.univ
  have hD' : ∀ j, MeasurableSet (D' j) := fun j ↦ by
    dsimp [D']; split_ifs <;> [exact hD; exact MeasurableSet.univ]
  have hlhs :
      hittingSubsample Z S k ⁻¹' D = ⋂ j : Fin (k + 1), hittingSubsample Z S j ⁻¹' D' j := by
    ext ω; simp only [D', mem_iInter, mem_preimage]
    exact ⟨fun hω j ↦ by split_ifs with hjk <;> [rwa [hjk]; exact mem_univ _],
      fun hall ↦ by simpa [Fin.val_last] using hall (Fin.last k)⟩
  have _ : IsProbabilityMeasure (P[|Z 0 ⁻¹' S]) := cond_isProbabilityMeasure hpos
  rw [hlhs, measure_iInter_hittingSubsample_eq hZ_meas hZ_indep hZ_ident hS hpos (k + 1) hD',
    Finset.prod_eq_single (Fin.last k)]
  · simp [D']
  · intro j _ hj; simp [D', show (j : ℕ) ≠ k from fun h ↦ hj (Fin.ext h)]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Pushforward formulation: `P.map (hittingSubsample Z S k) = (P.map (Z 0))[|S]`. -/
theorem map_hittingSubsample_eq_cond {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} (hZ_meas : ∀ n, Measurable (Z n)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P) {S : Set α} (hS : MeasurableSet S)
    (hpos : P (Z 0 ⁻¹' S) ≠ 0) (k : ℕ) :
    P.map (hittingSubsample Z S k) = (P.map (Z 0))[|S] := by
  ext D hD
  rw [Measure.map_apply (measurable_hittingSubsample hZ_meas hS k) hD,
    hittingSubsample_measure_preimage hZ_meas hZ_indep hZ_ident hS hpos k hD,
    cond_apply (hZ_meas 0 hS), cond_apply hS, Measure.map_apply (hZ_meas 0) hS,
    Measure.map_apply (hZ_meas 0) (hS.inter hD), preimage_inter]

/-- **Mutual independence of sequential hitting-time subsamples** for an i.i.d. sequence `Z`. -/
theorem iIndepFun_hittingSubsample {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} (hZ_meas : ∀ n, Measurable (Z n)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P) {S : Set α} (hS : MeasurableSet S)
    (hpos : P (Z 0 ⁻¹' S) ≠ 0) : iIndepFun (hittingSubsample Z S) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro F sets hsets
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · set m := F.max' hF + 1
    let D : Fin m → Set α := fun j ↦ if (j : ℕ) ∈ F then sets j else Set.univ
    have hD : ∀ j : Fin m, MeasurableSet (D j) := fun j ↦ by
      dsimp [D]; split_ifs with hj <;> [exact hsets j hj; exact MeasurableSet.univ]
    have hlhs : (⋂ k ∈ F, hittingSubsample Z S k ⁻¹' sets k) =
        ⋂ j : Fin m, hittingSubsample Z S j ⁻¹' D j := by
      ext ω; simp only [D, mem_iInter, mem_preimage]
      exact ⟨fun hall j ↦ by split_ifs with hj <;> [exact hall j hj; exact mem_univ _],
        fun hall k hk ↦ by simpa [hk] using hall ⟨k, Nat.lt_succ_of_le (F.le_max' k hk)⟩⟩
    have _ : IsProbabilityMeasure (P[|Z 0 ⁻¹' S]) := cond_isProbabilityMeasure hpos
    have hsub : F ⊆ (Finset.univ : Finset (Fin m)).map ⟨Fin.val, Fin.val_injective⟩ := fun k hk ↦
      Finset.mem_map.mpr ⟨⟨k, Nat.lt_succ_of_le (F.le_max' k hk)⟩, Finset.mem_univ _, rfl⟩
    rw [hlhs, measure_iInter_hittingSubsample_eq hZ_meas hZ_indep hZ_ident hS hpos m hD,
      show ∏ j : Fin m, (P[|Z 0 ⁻¹' S]) (Z 0 ⁻¹' D j) =
        ∏ k ∈ (Finset.univ : Finset (Fin m)).map ⟨Fin.val, Fin.val_injective⟩,
          (P[|Z 0 ⁻¹' S]) (Z 0 ⁻¹' (if k ∈ F then sets k else Set.univ)) by
        rw [Finset.prod_map]; rfl, ← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [hk, ↓reduceIte]
      exact
        (hittingSubsample_measure_preimage hZ_meas hZ_indep hZ_ident hS hpos k (hsets k hk)).symm
    · intro k _ hkF; simp [hkF]

/-- **Bivariate rectangle hitting-time subsample law (preimage form)** for i.i.d. pairs `(X n, Y n)`
at `A ×ˢ B` when `P (rectEvent (X 0) (Y 0) A B) ≠ 0`. -/
theorem hittingSubsample_rectEvent_measure_preimage {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n)) (hY_meas : ∀ n, Measurable (Y n))
    (hXY_indep : iIndepFun (fun n ω ↦ (X n ω, Y n ω)) P)
    (hXY_ident : ∀ n, IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hpos : P (rectEvent (X 0) (Y 0) A B) ≠ 0) (k : ℕ) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    P (hittingSubsample (fun n ω ↦ (X n ω, Y n ω)) (A ×ˢ B) k ⁻¹' D) =
      (P[|rectEvent (X 0) (Y 0) A B]) ((fun ω ↦ (X 0 ω, Y 0 ω)) ⁻¹' D) := by
  rw [rectEvent_eq_preimage_prod] at hpos ⊢
  exact hittingSubsample_measure_preimage (fun n ↦ (hX_meas n).prodMk (hY_meas n)) hXY_indep
    hXY_ident (hA.prod hB) hpos k hD

/-- **Bivariate rectangle hitting-time subsample law (pushforward form)** at `A ×ˢ B`. -/
theorem map_hittingSubsample_rectEvent_eq_cond {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n)) (hY_meas : ∀ n, Measurable (Y n))
    (hXY_indep : iIndepFun (fun n ω ↦ (X n ω, Y n ω)) P)
    (hXY_ident : ∀ n, IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hpos : P (rectEvent (X 0) (Y 0) A B) ≠ 0) (k : ℕ) :
    P.map (hittingSubsample (fun n ω ↦ (X n ω, Y n ω)) (A ×ˢ B) k) =
      (P.map (fun ω ↦ (X 0 ω, Y 0 ω)))[|A ×ˢ B] := by
  rw [rectEvent_eq_preimage_prod] at hpos
  exact map_hittingSubsample_eq_cond (fun n ↦ (hX_meas n).prodMk (hY_meas n)) hXY_indep hXY_ident
    (hA.prod hB) hpos k

/-- **Mutual independence of bivariate rectangle hitting-time subsamples** at `A ×ˢ B`. -/
theorem iIndepFun_hittingSubsample_rectEvent {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n)) (hY_meas : ∀ n, Measurable (Y n))
    (hXY_indep : iIndepFun (fun n ω ↦ (X n ω, Y n ω)) P)
    (hXY_ident : ∀ n, IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hpos : P (rectEvent (X 0) (Y 0) A B) ≠ 0) :
    iIndepFun (hittingSubsample (fun n ω ↦ (X n ω, Y n ω)) (A ×ˢ B)) P := by
  rw [rectEvent_eq_preimage_prod] at hpos
  exact iIndepFun_hittingSubsample (fun n ↦ (hX_meas n).prodMk (hY_meas n)) hXY_indep hXY_ident
    (hA.prod hB) hpos

end SequentialSubsamplingLaw

end Papers.arxiv_2406_01849
