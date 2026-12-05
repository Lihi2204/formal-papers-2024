module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v2, https://arxiv.org/abs/2407.11228v2,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Uniform Time-Step Partition and Piecewise-Constant Bochner Interpolation

Uniform time-step partition `(0, T] = ⋃_{k=0}^{N-1} (k τ, (k + 1) τ]` (`τ = T / N`) and
piecewise-constant Bochner interpolation `piecewiseConstLp` in `L²(0, T; X)` for the implicit
Euler approximation of `arXiv:2407.11228`.

## Main declarations

* Time-step cells:
  `Papers.«arxiv-2407.11228».timeCell`, `Papers.«arxiv-2407.11228».timeCell_def`,
  `Papers.«arxiv-2407.11228».measurableSet_timeCell`,
  `Papers.«arxiv-2407.11228».volume_timeCell_lt_top`,
  `Papers.«arxiv-2407.11228».volume_restrict_timeCell_lt_top`,
  `Papers.«arxiv-2407.11228».timeCell_subset_Ioc`,
  `Papers.«arxiv-2407.11228».timeCell_disjoint`,
  `Papers.«arxiv-2407.11228».volume_real_timeCell`,
  `Papers.«arxiv-2407.11228».iUnion_timeCell_eq_Ioc`,
  `Papers.«arxiv-2407.11228».iUnion_timeCell_ae_eq_Ioo`,
  `Papers.«arxiv-2407.11228».restrict_timeCell_le_restrict_Ioo`.
* Piecewise-constant Bochner interpolation:
  `Papers.«arxiv-2407.11228».piecewiseConstLp`, `Papers.«arxiv-2407.11228».piecewiseConstLp_def`,
  `Papers.«arxiv-2407.11228».coeFn_piecewiseConstLp`,
  `Papers.«arxiv-2407.11228».piecewiseConstLp_apply_ae`,
  `Papers.«arxiv-2407.11228».piecewiseConstLp_apply_ae_mem`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConstLp_sq`,
  `Papers.«arxiv-2407.11228».compLp_piecewiseConstLp`,
  `Papers.«arxiv-2407.11228».piecewiseConstLp_add`,
  `Papers.«arxiv-2407.11228».piecewiseConstLp_sub`,
  `Papers.«arxiv-2407.11228».piecewiseConstLp_smul`,
  `Papers.«arxiv-2407.11228».integral_Ioo_eq_sum_timeCell`,
  `Papers.«arxiv-2407.11228».integral_piecewiseConstLp_pairing`,
  `Papers.«arxiv-2407.11228».integral_piecewiseConstLp_comp`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`):
  * Section 2.1 (time partition `(0, T] = ⋃_{k=1}^N ((k - 1) τ, k τ]`): `timeCell`,
    `iUnion_timeCell_eq_Ioc`, `iUnion_timeCell_ae_eq_Ioo`.
  * Section 2.2 (piecewise-constant interpolations `v_τ`): `piecewiseConstLp`,
    `norm_piecewiseConstLp_sq`.

-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_11228

/-! ### 1. Uniform Half-Open Time Partition -/

section TimePartition

/-- Half-open time step cell `(k τ, (k + 1) τ]` with `τ = T / N`. -/
@[expose]
def timeCell (T : ℝ) (N k : ℕ) : Set ℝ :=
  Set.Ioc ((k : ℝ) * (T / N)) (((k + 1 : ℕ) : ℝ) * (T / N))

/-- Unfolding identity for `timeCell`. -/
theorem timeCell_def (T : ℝ) (N k : ℕ) :
    timeCell T N k = Set.Ioc ((k : ℝ) * (T / N)) (((k + 1 : ℕ) : ℝ) * (T / N)) := by
  rfl

/-- Every `timeCell` is measurable. -/
theorem measurableSet_timeCell (T : ℝ) (N k : ℕ) : MeasurableSet (timeCell T N k) :=
  measurableSet_Ioc

/-- Every `timeCell` has finite Lebesgue measure. -/
theorem volume_timeCell_lt_top (T : ℝ) (N k : ℕ) : volume (timeCell T N k) < ⊤ :=
  timeCell_def T N k ▸ measure_Ioc_lt_top

/-- Every `timeCell` has finite measure under `volume.restrict (Ioo 0 T)`. -/
theorem volume_restrict_timeCell_lt_top (T : ℝ) (N k : ℕ) :
    volume.restrict (Set.Ioo 0 T) (timeCell T N k) < ⊤ :=
  (Measure.restrict_apply_le _ _).trans_lt (volume_timeCell_lt_top T N k)

/-- For `0 < T` and `k < N`, `timeCell T N k ⊆ Set.Ioc 0 T`. -/
theorem timeCell_subset_Ioc {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) :
    timeCell T N k ⊆ Set.Ioc 0 T := by
  intro t ht
  rw [timeCell_def] at ht
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : 0 < T / N := div_pos hT hNpos
  have hkN : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
  have hk1 : ((k + 1 : ℕ) : ℝ) * (T / N) ≤ T :=
    (mul_le_mul_of_nonneg_right hkN hstep.le).trans_eq (mul_div_cancel₀ T hNpos.ne')
  exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hstep.le) ht.1, ht.2.trans hk1⟩

/-- Distinct time cells are pairwise disjoint. -/
theorem timeCell_disjoint (T : ℝ) (N : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (timeCell T N j) (timeCell T N k) := by
  rw [Set.disjoint_left]
  intro t htj htk
  rw [timeCell_def] at htj htk
  rcases le_or_gt T 0 with hT0 | hTpos
  · have hstep : T / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg hT0 (Nat.cast_nonneg N)
    have hle : ((j + 1 : ℕ) : ℝ) * (T / N) ≤ (j : ℝ) * (T / N) := by push_cast; nlinarith
    linarith [htj.1, htj.2]
  · rcases eq_or_ne N 0 with rfl | hN0
    · simp at htj
    · have hstep : 0 < T / N := div_pos hTpos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hj1 : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [htj.2, htk.1, mul_le_mul_of_nonneg_right hj1 hstep.le]
      · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [htk.2, htj.1, mul_le_mul_of_nonneg_right hk1 hstep.le]

/-- Real Lebesgue measure of `timeCell T N k` is `T / N`. -/
theorem volume_real_timeCell {T : ℝ} (hT : 0 < T) (N k : ℕ) :
    volume.real (timeCell T N k) = T / N := by
  have hstep : 0 ≤ T / N := div_nonneg hT.le (Nat.cast_nonneg N)
  have hle : (k : ℝ) * (T / N) ≤ ((k + 1 : ℕ) : ℝ) * (T / N) := by push_cast; nlinarith
  rw [timeCell_def, Real.volume_real_Ioc_of_le hle]
  push_cast; ring

/-- Exact partition identity `⋃ k ∈ Finset.range N, timeCell T N k = Set.Ioc 0 T`. -/
theorem iUnion_timeCell_eq_Ioc {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    (⋃ k ∈ Finset.range N, timeCell T N k) = Set.Ioc 0 T := by
  ext t
  simp only [mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨fun ⟨k, hk, htk⟩ ↦ timeCell_subset_Ioc hT hN hk htk, fun ht ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : 0 < T / N := div_pos hT hNpos
  have hq_pos : 0 < t / (T / N) := div_pos ht.1 hstep
  have hq_le : t / (T / N) ≤ N :=
    (div_le_iff₀ hstep).mpr (ht.2.trans_eq (mul_div_cancel₀ T hNpos.ne').symm)
  set m : ℕ := ⌈t / (T / N)⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hq_pos
  have hm_le : m ≤ N := Nat.ceil_le.mpr hq_le
  refine ⟨m - 1, by omega, ?_⟩
  rw [timeCell_def, show m - 1 + 1 = m by omega]
  have hk_lt : ((m - 1 : ℕ) : ℝ) < t / (T / N) := Nat.lt_ceil.mp (by omega)
  exact ⟨(lt_div_iff₀ hstep).mp hk_lt, (div_le_iff₀ hstep).mp (Nat.le_ceil _)⟩

/-- Almost-everywhere partition identity
`(⋃ k ∈ Finset.range N, timeCell T N k) =ᵐ[volume] Set.Ioo 0 T`. -/
theorem iUnion_timeCell_ae_eq_Ioo {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    (⋃ k ∈ Finset.range N, timeCell T N k) =ᵐ[volume] Set.Ioo 0 T := by
  rw [iUnion_timeCell_eq_Ioc hT hN]
  exact Ioo_ae_eq_Ioc.symm

private lemma restrict_timeCell_eq_inter_Ioo {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hk : k < N) :
    volume.restrict (timeCell T N k) = volume.restrict (timeCell T N k ∩ Set.Ioo 0 T) := by
  refine Measure.restrict_congr_set ?_
  have hdiff : timeCell T N k \ (timeCell T N k ∩ Set.Ioo 0 T) ⊆ ({T} : Set ℝ) := by
    intro t ⟨ht1, ht2⟩
    have hIoc := timeCell_subset_Ioc hT hN hk ht1
    have hnot : t ∉ Set.Ioo 0 T := fun h ↦ ht2 ⟨ht1, h⟩
    simp only [mem_Ioc, mem_Ioo, not_and, not_lt] at hIoc hnot
    exact mem_singleton_iff.mpr (le_antisymm hIoc.2 (hnot hIoc.1))
  exact ae_eq_set.mpr
    ⟨measure_mono_null hdiff (measure_singleton T),
      by rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]⟩

/-- For `k < N`, Lebesgue measure restricted to `timeCell T N k` is bounded by Lebesgue measure
restricted to `Set.Ioo 0 T`. -/
theorem restrict_timeCell_le_restrict_Ioo {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hk : k < N) :
    volume.restrict (timeCell T N k) ≤ volume.restrict (Set.Ioo 0 T) := by
  rw [restrict_timeCell_eq_inter_Ioo hT hN hk]
  exact Measure.restrict_mono inter_subset_right le_rfl

end TimePartition

/-! ### 2. Piecewise-Constant Bochner Interpolation -/

section PiecewiseConst

variable {X : Type*} [NormedAddCommGroup X]

/-- Piecewise-constant time interpolation `v_τ ∈ L²(0, T; X)` taking value `v (k + 1)` on the
half-open cell `timeCell T N k = (k τ, (k + 1) τ]` (`k = 0, ..., N - 1`). -/
def piecewiseConstLp {T : ℝ} (_hT : 0 < T) {N : ℕ} (_hN : 0 < N) (v : ℕ → X) :
    Lp X 2 (volume.restrict (Set.Ioo 0 T)) :=
  ∑ k ∈ Finset.range N,
    indicatorConstLp 2 (measurableSet_timeCell T N k)
      (volume_restrict_timeCell_lt_top T N k).ne (v (k + 1))

/-- Unfolding identity for `piecewiseConstLp`. -/
theorem piecewiseConstLp_def {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    piecewiseConstLp hT hN v =
      ∑ k ∈ Finset.range N,
        indicatorConstLp 2 (measurableSet_timeCell T N k)
          (volume_restrict_timeCell_lt_top T N k).ne (v (k + 1)) := by
  rfl

/-- Almost-everywhere representation of `piecewiseConstLp hT hN v` as a sum of cell indicators. -/
theorem coeFn_piecewiseConstLp {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    (piecewiseConstLp hT hN v : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦
      ∑ k ∈ Finset.range N, (timeCell T N k).indicator (fun _ ↦ v (k + 1)) t := by
  rw [piecewiseConstLp_def]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) fun k ↦
      indicatorConstLp 2 (measurableSet_timeCell T N k)
        (volume_restrict_timeCell_lt_top T N k).ne (v (k + 1)),
    ae_all_iff.mpr fun k ↦
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_timeCell T N k)
        (hμs := (volume_restrict_timeCell_lt_top T N k).ne) (c := v (k + 1))]
    with t hsum hind
  exact hsum.trans (Finset.sum_congr rfl fun k _ ↦ hind k)

/-- On each cell `timeCell T N k` (`k < N`), `piecewiseConstLp hT hN v` equals `v (k + 1)`
almost everywhere. -/
theorem piecewiseConstLp_apply_ae {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X)
    {k : ℕ} (hk : k < N) :
    ∀ᵐ t ∂volume.restrict (timeCell T N k), piecewiseConstLp hT hN v t = v (k + 1) := by
  have hae := (coeFn_piecewiseConstLp hT hN v).filter_mono
    (ae_mono (restrict_timeCell_le_restrict_Ioo hT hN hk))
  filter_upwards [hae, ae_restrict_mem (measurableSet_timeCell T N k)] with t ht htk
  rw [ht, Finset.sum_eq_single k
      (fun j _ hjk ↦ indicator_of_notMem
        (Set.disjoint_left.mp (timeCell_disjoint T N hjk.symm) htk) _)
      (fun hk_not ↦ False.elim (hk_not (Finset.mem_range.mpr hk))),
    indicator_of_mem htk]

/-- Almost everywhere on `(0, T)`, membership `t ∈ timeCell T N k` (`k < N`) implies
`piecewiseConstLp hT hN v t = v (k + 1)`. -/
theorem piecewiseConstLp_apply_ae_mem {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ k < N, t ∈ timeCell T N k →
      piecewiseConstLp hT hN v t = v (k + 1) := by
  filter_upwards [coeFn_piecewiseConstLp hT hN v] with t ht k hk htk
  rw [ht, Finset.sum_eq_single k
      (fun j _ hjk ↦ indicator_of_notMem
        (Set.disjoint_left.mp (timeCell_disjoint T N hjk.symm) htk) _)
      (fun hk_not ↦ False.elim (hk_not (Finset.mem_range.mpr hk))),
    indicator_of_mem htk]

/-- Linearity (addition) of `piecewiseConstLp`. -/
theorem piecewiseConstLp_add {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v w : ℕ → X) :
    piecewiseConstLp hT hN v + piecewiseConstLp hT hN w =
      piecewiseConstLp hT hN (fun k ↦ v k + w k) := by
  simp only [piecewiseConstLp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact indicatorConstLp_add (p := 2) (hs := measurableSet_timeCell T N k)
    (hμs := (volume_restrict_timeCell_lt_top T N k).ne) (c := v (k + 1)) (c' := w (k + 1))

/-- Linearity (subtraction) of `piecewiseConstLp`. -/
theorem piecewiseConstLp_sub {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v w : ℕ → X) :
    piecewiseConstLp hT hN v - piecewiseConstLp hT hN w =
      piecewiseConstLp hT hN (fun k ↦ v k - w k) := by
  simp only [piecewiseConstLp_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact indicatorConstLp_sub (p := 2) (hs := measurableSet_timeCell T N k)
    (hμs := (volume_restrict_timeCell_lt_top T N k).ne) (c := v (k + 1)) (c' := w (k + 1))

/-- Exact squared `L²(0, T; X)` norm of `piecewiseConstLp`:
`‖piecewiseConstLp hT hN v‖ ^ 2 = (T / N) * ∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ 2`. -/
theorem norm_piecewiseConstLp_sq {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    ‖piecewiseConstLp hT hN v‖ ^ 2 = (T / N) * ∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ 2 := by
  have hint : IntegrableOn (fun t ↦ ‖piecewiseConstLp hT hN v t‖ ^ 2) (Set.Ioc 0 T) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (Lp.memLp (piecewiseConstLp hT hN v)).norm.integrable_sq
  rw [← Lp.integral_norm_sq_eq_norm_sq (piecewiseConstLp hT hN v),
    ← integral_Ioc_eq_integral_Ioo, ← iUnion_timeCell_eq_Ioc hT hN,
    integral_biUnion_finset (Finset.range N) (fun k _ ↦ measurableSet_timeCell T N k)
      (fun _ _ _ _ hjk ↦ timeCell_disjoint T N hjk)
      (fun k hk ↦ hint.mono_set (timeCell_subset_Ioc hT hN (Finset.mem_range.mp hk))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hcell : (fun t ↦ ‖piecewiseConstLp hT hN v t‖ ^ 2) =ᵐ[volume.restrict (timeCell T N k)]
      fun _ ↦ ‖v (k + 1)‖ ^ 2 :=
    (piecewiseConstLp_apply_ae hT hN v (Finset.mem_range.mp hk)).mono fun t ht ↦ by
      dsimp only; rw [ht]
  rw [integral_congr_ae hcell, setIntegral_const, volume_real_timeCell hT N k, smul_eq_mul]

/-- Splitting an integral over `(0, T)` as a sum over `timeCell T N k` (`k = 0, ..., N - 1`). -/
theorem integral_Ioo_eq_sum_timeCell {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (f : ℝ → Y)
    (hf : IntegrableOn f (Set.Ioo 0 T)) :
    ∫ t in Set.Ioo 0 T, f t = ∑ k ∈ Finset.range N, ∫ t in timeCell T N k, f t := by
  have hf_Ioc : IntegrableOn f (Set.Ioc 0 T) := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  rw [← integral_Ioc_eq_integral_Ioo, ← iUnion_timeCell_eq_Ioc hT hN]
  exact integral_biUnion_finset (Finset.range N) (fun k _ ↦ measurableSet_timeCell T N k)
    (fun _ _ _ _ hjk ↦ timeCell_disjoint T N hjk)
    (fun k hk ↦ hf_Ioc.mono_set (timeCell_subset_Ioc hT hN (Finset.mem_range.mp hk)))

/-- Splitting an integral pairing involving `piecewiseConstLp` over `(0, T)` into a sum over the
`N` time cells `timeCell T N k`. -/
theorem integral_piecewiseConstLp_pairing {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) (g : ℝ → X → Y)
    (hg : IntegrableOn (fun t ↦ g t (piecewiseConstLp hT hN v t)) (Set.Ioo 0 T)) :
    ∫ t in Set.Ioo 0 T, g t (piecewiseConstLp hT hN v t) =
      ∑ k ∈ Finset.range N, ∫ t in timeCell T N k, g t (v (k + 1)) := by
  rw [integral_Ioo_eq_sum_timeCell hT hN _ hg]
  refine Finset.sum_congr rfl fun k hk ↦ integral_congr_ae ?_
  exact (piecewiseConstLp_apply_ae hT hN v (Finset.mem_range.mp hk)).mono fun t ht ↦ by
    dsimp only; rw [ht]

/-- Integral of a time-independent map composed with `piecewiseConstLp`. -/
theorem integral_piecewiseConstLp_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) (F : X → Y) :
    ∫ t in Set.Ioo 0 T, F (piecewiseConstLp hT hN v t) =
      (T / N) • ∑ k ∈ Finset.range N, F (v (k + 1)) := by
  have hint : IntegrableOn (fun t ↦ F (piecewiseConstLp hT hN v t)) (Set.Ioo 0 T) := by
    have hsum_int : IntegrableOn
        (fun t ↦ ∑ k ∈ Finset.range N, (timeCell T N k).indicator (fun _ ↦ F (v (k + 1))) t)
        (Set.Ioo 0 T) :=
      integrable_finsetSum (Finset.range N) fun k _ ↦
        ((integrableOn_const (C := F (v (k + 1))) (hs := (volume_timeCell_lt_top T N k).ne)
          (hC := eNorm_ne_top)).integrable_indicator
          (measurableSet_timeCell T N k)).integrableOn
    refine hsum_int.congr_fun_ae ?_
    filter_upwards [coeFn_piecewiseConstLp hT hN v,
      (ae_restrict_iff' measurableSet_Ioo).2
        ((iUnion_timeCell_ae_eq_Ioo hT hN).mono fun _ h ↦ h.mpr)]
      with t hpc htU
    rw [hpc]
    rcases mem_iUnion₂.mp htU with ⟨k, hk, htk⟩
    have hkt : ∑ j ∈ Finset.range N, (timeCell T N j).indicator (fun _ ↦ v (j + 1)) t =
        v (k + 1) := by
      rw [Finset.sum_eq_single k
          (fun j _ hjk ↦ indicator_of_notMem
            (Set.disjoint_left.mp (timeCell_disjoint T N hjk.symm) htk) _)
          (fun hk_not ↦ False.elim (hk_not hk)),
        indicator_of_mem htk]
    rw [hkt, Finset.sum_eq_single k
      (fun j _ hjk ↦ indicator_of_notMem
        (Set.disjoint_left.mp (timeCell_disjoint T N hjk.symm) htk) _)
      (fun hk_not ↦ False.elim (hk_not hk)), indicator_of_mem htk]
  rw [integral_Ioo_eq_sum_timeCell hT hN _ hint, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hcell : (fun t ↦ F (piecewiseConstLp hT hN v t)) =ᵐ[volume.restrict (timeCell T N k)]
      fun _ ↦ F (v (k + 1)) :=
    (piecewiseConstLp_apply_ae hT hN v (Finset.mem_range.mp hk)).mono fun t ht ↦ by
      dsimp only; rw [ht]
  rw [integral_congr_ae hcell, setIntegral_const, volume_real_timeCell hT N k]

variable [NormedSpace ℝ X]

/-- Postcomposition of `piecewiseConstLp` with a continuous linear map `L : X →L[ℝ] Y`. -/
theorem compLp_piecewiseConstLp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (L : X →L[ℝ] Y) (v : ℕ → X) :
    L.compLp (piecewiseConstLp hT hN v) = piecewiseConstLp hT hN (fun k ↦ L (v k)) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp (piecewiseConstLp hT hN v), coeFn_piecewiseConstLp hT hN v,
    coeFn_piecewiseConstLp hT hN (fun k ↦ L (v k))] with t ht1 ht2 ht3
  rw [ht1, ht2, ht3, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases htk : t ∈ timeCell T N k <;> simp [htk]

/-- Linearity (scalar multiplication) of `piecewiseConstLp`. -/
theorem piecewiseConstLp_smul {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (c : ℝ) (v : ℕ → X) :
    c • piecewiseConstLp hT hN v = piecewiseConstLp hT hN (fun k ↦ c • v k) := by
  simp only [piecewiseConstLp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (TauCeti.indicatorConstLp_smul (measurableSet_timeCell T N k)
    (volume_restrict_timeCell_lt_top T N k).ne c (v (k + 1))).symm

end PiecewiseConst

end Papers.arxiv_2407_11228

end
