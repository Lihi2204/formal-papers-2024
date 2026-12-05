module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "A Novel exact
   algorithm for economic lot-sizing with piecewise linear production costs", arXiv:2403.16314,
   https://arxiv.org/abs/2403.16314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16314.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Swoveland's Lemma (Lemma 1) and Sharpness Counterexamples

This module proves Lemma 1 of `arXiv:2403.16314` (credited to Swoveland 1975, `main.tex:219-221`)
under the sharp hypotheses of nonnegative total demand (`0 ≤ ∑ j, d_j`) and right lower
semicontinuity of the piecewise concave production cost at every breakpoint
(`IsLowerSemicontAtBreakpoints`, with uncapacitated top interval `(B_m, +∞)`).

It also proves two compiling counterexamples demonstrating why both hypotheses are necessary:
1. Without `IsLowerSemicontAtBreakpoints`, there is an ELS-PL instance with strictly positive
   demands, setup costs, and unit costs where optimal schedules exist, yet every optimal schedule
   has two fractional periods between consecutive regeneration points.
2. Under a finite upper production capacity `B_{m+1}` excluded from the allowed `B_τ`-periods,
   even a continuous linear instance can force two non-breakpoint periods between consecutive
   regeneration points.

## Main results

* `Papers.arxiv_2403_16314.exists_isOptimalSchedule`: existence of a global minimizer on the
  compact feasible simplex via lower semicontinuity.
* `Papers.arxiv_2403_16314.swoveland_lemma`: Lemma 1 (`main.tex:219-221`), existence of an
  optimal schedule with at most one fractional period between consecutive regeneration points.
* `Papers.arxiv_2403_16314.lemma1_counterexample_no_lsc`: counterexample when lower
  semicontinuity at breakpoints is omitted.
* `Papers.arxiv_2403_16314.lemma1_counterexample_finite_cap`: counterexample when a finite
  upper capacity `B_{m+1}` is excluded from the `B_τ`-periods.
-/

public section

namespace Papers.arxiv_2403_16314

open Filter Topology

/-! ### Lower Semicontinuity of Piecewise Concave Cost Functions -/

/-- Continuity of finite sums of continuous real-valued functions. -/
private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

/-- A concave function on `[a, b]` (`a < b`) is lower semicontinuous from the right at `a`. -/
private lemma lsc_Icc_left_of_concaveOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) :
    LowerSemicontinuousWithinAt f (Set.Ici a) a := by
  intro y hy
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden : 0 < |f b - f a| + 1 := by positivity
  let δ : ℝ := min (b - a) ((f a - y) * (b - a) / (|f b - f a| + 1))
  have hδ : 0 < δ := lt_min hba (div_pos (mul_pos (sub_pos.mpr hy) hba) hden)
  have hmem : Set.Ico a (a + δ) ∈ 𝓝[Set.Ici a] a := Ico_mem_nhdsGE (by linarith only [hδ])
  refine Filter.mem_of_superset hmem ?_
  intro x hx
  have hxa : a ≤ x := hx.1
  have hxlt : x < a + δ := hx.2
  have hxle : x ≤ b := by
    have hδb : δ ≤ b - a := min_le_left _ _
    linarith only [hxlt, hδb]
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxa) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith only [hxle])
  have hcomb : (1 - t) • a + t • b = x := by
    simp only [smul_eq_mul, t]
    field_simp [hba.ne']
    ring
  have hconc := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc
  have htlt : t < (f a - y) / (|f b - f a| + 1) := by
    have h1 : x - a < (f a - y) * (b - a) / (|f b - f a| + 1) :=
      lt_of_lt_of_le (by linarith only [hxlt]) (min_le_right _ _)
    rw [lt_div_iff₀ hden]
    have h2 : (x - a) * (|f b - f a| + 1) < (f a - y) * (b - a) := (lt_div_iff₀ hden).mp h1
    have : t * (|f b - f a| + 1) * (b - a) < (f a - y) * (b - a) := by
      have htba : t * (b - a) = x - a := div_mul_cancel₀ _ hba.ne'
      calc t * (|f b - f a| + 1) * (b - a)
          = (t * (b - a)) * (|f b - f a| + 1) := by ring
        _ = (x - a) * (|f b - f a| + 1) := by rw [htba]
        _ < (f a - y) * (b - a) := h2
    exact lt_of_mul_lt_mul_right this hba.le
  have hdiff : -(f a - y) < t * (f b - f a) := by
    have hle : |t * (f b - f a)| < f a - y := by
      rw [abs_mul, abs_of_nonneg ht0]
      have h1 : t * |f b - f a| ≤ t * (|f b - f a| + 1) := by nlinarith
      have h2 : t * (|f b - f a| + 1) < f a - y := (lt_div_iff₀ hden).mp htlt
      linarith
    exact (abs_lt.mp hle).1
  have hlin : (1 - t) * f a + t * f b = t * (f b - f a) + f a := by ring
  change y < f x
  calc y = -(f a - y) + f a := by ring
    _ < t * (f b - f a) + f a := add_lt_add_left hdiff (f a)
    _ = (1 - t) * f a + t * f b := hlin.symm
    _ ≤ f x := hconc

/-- A concave function on `[a, b]` (`a < b`) is lower semicontinuous from the left at `b`. -/
private lemma lsc_Icc_right_of_concaveOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) :
    LowerSemicontinuousWithinAt f (Set.Iic b) b := by
  intro y hy
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden : 0 < |f a - f b| + 1 := by positivity
  let δ : ℝ := min (b - a) ((f b - y) * (b - a) / (|f a - f b| + 1))
  have hδ : 0 < δ := lt_min hba (div_pos (mul_pos (sub_pos.mpr hy) hba) hden)
  have hmem : Set.Ioc (b - δ) b ∈ 𝓝[Set.Iic b] b := Ioc_mem_nhdsLE (by linarith only [hδ])
  refine Filter.mem_of_superset hmem ?_
  intro x hx
  have hxb : x ≤ b := hx.2
  have hxgt : b - δ < x := hx.1
  have hxge : a ≤ x := by
    have hδb : δ ≤ b - a := min_le_left _ _
    linarith only [hxgt, hδb]
  let t : ℝ := (b - x) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxb) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith only [hxge])
  have hcomb : t • a + (1 - t) • b = x := by
    simp only [smul_eq_mul, t]
    field_simp [hba.ne']
    ring
  have hconc := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ ht0 (sub_nonneg.mpr ht1) (by ring)
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc
  have htlt : t < (f b - y) / (|f a - f b| + 1) := by
    have h1 : b - x < (f b - y) * (b - a) / (|f a - f b| + 1) :=
      lt_of_lt_of_le (by linarith only [hxgt]) (min_le_right _ _)
    rw [lt_div_iff₀ hden]
    have h2 : (b - x) * (|f a - f b| + 1) < (f b - y) * (b - a) := (lt_div_iff₀ hden).mp h1
    have : t * (|f a - f b| + 1) * (b - a) < (f b - y) * (b - a) := by
      have htba : t * (b - a) = b - x := div_mul_cancel₀ _ hba.ne'
      calc t * (|f a - f b| + 1) * (b - a)
          = (t * (b - a)) * (|f a - f b| + 1) := by ring
        _ = (b - x) * (|f a - f b| + 1) := by rw [htba]
        _ < (f b - y) * (b - a) := h2
    exact lt_of_mul_lt_mul_right this hba.le
  have hdiff : -(f b - y) < t * (f a - f b) := by
    have hle : |t * (f a - f b)| < f b - y := by
      rw [abs_mul, abs_of_nonneg ht0]
      have h1 : t * |f a - f b| ≤ t * (|f a - f b| + 1) := by nlinarith
      have h2 : t * (|f a - f b| + 1) < f b - y := (lt_div_iff₀ hden).mp htlt
      linarith
    exact (abs_lt.mp hle).1
  have hlin : t * f a + (1 - t) * f b = t * (f a - f b) + f b := by ring
  change y < f x
  calc y = -(f b - y) + f b := by ring
    _ < t * (f a - f b) + f b := add_lt_add_left hdiff (f b)
    _ = t * f a + (1 - t) * f b := hlin.symm
    _ ≤ f x := hconc

/-- Combining left and right lower semicontinuity at a point `a ∈ ℝ`. -/
private lemma lsc_at_of_Iic_Ici {f : ℝ → ℝ} {a : ℝ}
    (hl : LowerSemicontinuousWithinAt f (Set.Iic a) a)
    (hr : LowerSemicontinuousWithinAt f (Set.Ici a) a) :
    LowerSemicontinuousAt f a := by
  intro y hy
  have h1 := hl y hy
  have h2 := hr y hy
  have hsup : 𝓝[Set.Iic a] a ⊔ 𝓝[Set.Ici a] a = 𝓝 a := by
    rw [← nhdsWithin_union, Set.Iic_union_Ici, nhdsWithin_univ]
  rw [← hsup]
  exact Filter.mem_sup.mpr ⟨h1, h2⟩

/-- Every inventory cost `H_j` (concave on `(-∞, 0]` and `[0, +∞)`) is lower semicontinuous on `ℝ`.
-/
private lemma lowerSemicontinuous_invCost {T m : ℕ} (inst : ELSPCInstance T m) (j : Fin T) :
    LowerSemicontinuous (inst.invCost j) := by
  intro x
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hcont : ContinuousOn (inst.invCost j) (Set.Iio 0) :=
      ((inst.invCost_concave_nonpos j).subset Set.Iio_subset_Iic_self (convex_Iio 0)).continuousOn
        isOpen_Iio
    exact (hcont.continuousAt (isOpen_Iio.mem_nhds hneg)).lowerSemicontinuousAt
  · refine lsc_at_of_Iic_Ici ?_ ?_
    · exact lsc_Icc_right_of_concaveOn (a := -1) (b := 0) (by norm_num)
        ((inst.invCost_concave_nonpos j).subset (fun z hz ↦ hz.2) (convex_Icc (-1) 0))
    · exact lsc_Icc_left_of_concaveOn (a := 0) (b := 1) (by norm_num)
        ((inst.invCost_concave_nonneg j).subset (fun z hz ↦ hz.1) (convex_Icc 0 1))
  · have hcont : ContinuousOn (inst.invCost j) (Set.Ioi 0) :=
      ((inst.invCost_concave_nonneg j).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn
        isOpen_Ioi
    exact (hcont.continuousAt (isOpen_Ioi.mem_nhds hpos)).lowerSemicontinuousAt

/-- Helper: concave function on `B.closedPiece ℓ` is lower semicontinuous from the right at `B ℓ`.
-/
private lemma lsc_piece_right {T m : ℕ} (inst : ELSPCInstance T m) (j : Fin T)
    (ℓ : Fin (m + 1)) :
    LowerSemicontinuousWithinAt (inst.prodPiece j ℓ) (Set.Ici (inst.breakpoints.val ℓ))
      (inst.breakpoints.val ℓ) := by
  have hconc := inst.prodPiece_concave j ℓ
  by_cases h : ℓ.val + 1 < m + 1
  · let b := inst.breakpoints.val ⟨ℓ.val + 1, h⟩
    have hab : inst.breakpoints.val ℓ < b :=
      inst.breakpoints.strictMono (show ℓ < ⟨ℓ.val + 1, h⟩ by simp [Fin.lt_def])
    have hsub : Set.Icc (inst.breakpoints.val ℓ) b ⊆ inst.breakpoints.closedPiece ℓ := by
      intro z hz
      rw [inst.breakpoints.mem_closedPiece_iff, inst.breakpoints.upper_eq_coe h,
        WithTop.coe_le_coe]
      exact hz
    exact lsc_Icc_left_of_concaveOn hab (hconc.subset hsub (convex_Icc _ _))
  · have hsub : Set.Icc (inst.breakpoints.val ℓ) (inst.breakpoints.val ℓ + 1) ⊆
        inst.breakpoints.closedPiece ℓ := by
      intro z hz
      rw [inst.breakpoints.mem_closedPiece_iff, inst.breakpoints.upper_eq_top h]
      exact ⟨hz.1, le_top⟩
    exact lsc_Icc_left_of_concaveOn (by linarith) (hconc.subset hsub (convex_Icc _ _))

/-- Under `IsLowerSemicontAtBreakpoints`, `prodCostReal j` is lower semicontinuous on `[0, +∞)`. -/
private lemma lowerSemicontinuousOn_prodCostReal {T m : ℕ} (inst : ELSPCInstance T m)
    (hlsc : inst.IsLowerSemicontAtBreakpoints) (j : Fin T) :
    LowerSemicontinuousOn (inst.prodCostReal j) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxpos
  · intro y hy
    rw [inst.prodCostReal_zero] at hy
    have hy' : y < inst.prodPiece j 0 0 := lt_of_lt_of_le hy (hlsc.zero_le j)
    have hright := lsc_piece_right inst j 0
    rw [inst.breakpoints.val_zero] at hright
    have hev1 : ∀ᶠ z in 𝓝[Set.Ici 0] (0 : ℝ), y < inst.prodPiece j 0 z := hright y hy'
    have hupper : ∃ u : ℝ, 0 < u ∧ ∀ z, 0 < z → z < u → inst.breakpoints.InPiece 0 z := by
      by_cases hm : 0 < m
      · refine ⟨inst.breakpoints.val ⟨1, by omega⟩,
          inst.breakpoints.val_pos (by simp [Fin.ext_iff]), ?_⟩
        intro z hz0 hzu
        have hlt1 : (0 : Fin (m + 1)).val + 1 < m + 1 := by simp [hm]
        refine ⟨by rw [inst.breakpoints.val_zero]; exact hz0, ?_⟩
        rw [inst.breakpoints.upper_eq_coe hlt1, WithTop.coe_le_coe]
        exact hzu.le
      · refine ⟨1, one_pos, ?_⟩
        intro z hz0 _
        have hnot : ¬ ((0 : Fin (m + 1)).val + 1 < m + 1) := by omega
        refine ⟨by rw [inst.breakpoints.val_zero]; exact hz0, ?_⟩
        rw [inst.breakpoints.upper_eq_top hnot]
        exact le_top
    rcases hupper with ⟨u, hu, hpiece⟩
    have hev2 : Set.Ico 0 u ∈ 𝓝[Set.Ici 0] (0 : ℝ) := Ico_mem_nhdsGE hu
    filter_upwards [hev1, hev2] with z hz1 hz2
    rcases eq_or_lt_of_le hz2.1 with rfl | hzpos
    · rw [inst.prodCostReal_zero]; exact hy
    · rw [inst.prodCostReal_eq_of_inPiece j (hpiece z hzpos hz2.2)]
      exact hz1
  · by_cases hbp : ∃ k : Fin m, x = inst.breakpoints.val k.succ
    · rcases hbp with ⟨k, rfl⟩
      have hleft : LowerSemicontinuousWithinAt (inst.prodCostReal j)
          (Set.Iic (inst.breakpoints.val k.succ)) (inst.breakpoints.val k.succ) := by
        intro y hy
        rw [inst.prodCostReal_val_succ] at hy
        have hab : inst.breakpoints.val k.castSucc < inst.breakpoints.val k.succ :=
          inst.breakpoints.strictMono Fin.castSucc_lt_succ
        have hsub : Set.Icc (inst.breakpoints.val k.castSucc) (inst.breakpoints.val k.succ) ⊆
            inst.breakpoints.closedPiece k.castSucc := by
          intro z hz
          rw [inst.breakpoints.mem_closedPiece_iff, inst.breakpoints.upper_castSucc,
            WithTop.coe_le_coe]
          exact hz
        have hl := lsc_Icc_right_of_concaveOn hab
          ((inst.prodPiece_concave j k.castSucc).subset hsub (convex_Icc _ _)) y hy
        have hnbhd : Set.Ioc (inst.breakpoints.val k.castSucc) (inst.breakpoints.val k.succ) ∈
            𝓝[Set.Iic (inst.breakpoints.val k.succ)] (inst.breakpoints.val k.succ) :=
          Ioc_mem_nhdsLE hab
        filter_upwards [hl, hnbhd] with z hz1 hz2
        have hin : inst.breakpoints.InPiece k.castSucc z := by
          refine ⟨hz2.1, ?_⟩
          rw [inst.breakpoints.upper_castSucc, WithTop.coe_le_coe]
          exact hz2.2
        rw [inst.prodCostReal_eq_of_inPiece j hin]
        exact hz1
      have hright : LowerSemicontinuousWithinAt (inst.prodCostReal j)
          (Set.Ici (inst.breakpoints.val k.succ)) (inst.breakpoints.val k.succ) := by
        intro y hy
        rw [inst.prodCostReal_val_succ] at hy
        have hy' : y < inst.prodPiece j k.succ (inst.breakpoints.val k.succ) :=
          lt_of_lt_of_le hy (hlsc.step_le j k)
        have hr := lsc_piece_right inst j k.succ y hy'
        have hupper : ∃ u : ℝ, inst.breakpoints.val k.succ < u ∧
            ∀ z, inst.breakpoints.val k.succ < z → z < u →
              inst.breakpoints.InPiece k.succ z := by
          by_cases hlt : k.succ.val + 1 < m + 1
          · refine ⟨inst.breakpoints.val ⟨k.succ.val + 1, hlt⟩,
              inst.breakpoints.strictMono (show k.succ < ⟨k.succ.val + 1, hlt⟩ by
                simp [Fin.lt_def]), ?_⟩
            intro z hz1 hz2
            refine ⟨hz1, ?_⟩
            rw [inst.breakpoints.upper_eq_coe hlt, WithTop.coe_le_coe]
            exact hz2.le
          · refine ⟨inst.breakpoints.val k.succ + 1, by linarith, ?_⟩
            intro z hz1 _
            refine ⟨hz1, ?_⟩
            rw [inst.breakpoints.upper_eq_top hlt]
            exact le_top
        rcases hupper with ⟨u, hu, hpiece⟩
        have hnbhd : Set.Ico (inst.breakpoints.val k.succ) u ∈
            𝓝[Set.Ici (inst.breakpoints.val k.succ)] (inst.breakpoints.val k.succ) :=
          Ico_mem_nhdsGE hu
        filter_upwards [hr, hnbhd] with z hz1 hz2
        rcases eq_or_lt_of_le hz2.1 with rfl | hzgt
        · rw [inst.prodCostReal_val_succ]; exact hy
        · rw [inst.prodCostReal_eq_of_inPiece j (hpiece z hzgt hz2.2)]
          exact hz1
      exact (lsc_at_of_Iic_Ici hleft hright).lowerSemicontinuousWithinAt _
    · push Not at hbp
      let ℓ := inst.breakpoints.pieceOf x
      have hin : inst.breakpoints.InPiece ℓ x := inst.breakpoints.inPiece_pieceOf hxpos
      have hopen : ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, inst.breakpoints.InPiece ℓ z := by
        by_cases hlt : ℓ.val + 1 < m + 1
        · let u := inst.breakpoints.val ⟨ℓ.val + 1, hlt⟩
          have hxlt : x < u := by
            have hle : x ≤ u := by
              have h2 := hin.le_upper
              rw [inst.breakpoints.upper_eq_coe hlt, WithTop.coe_le_coe] at h2
              exact h2
            refine lt_of_le_of_ne hle ?_
            intro heq
            exact hbp ⟨ℓ.val, by omega⟩ (by simpa [u, Fin.succ] using heq)
          refine ⟨Set.Ioo (inst.breakpoints.val ℓ) u, isOpen_Ioo, ⟨hin.val_lt, hxlt⟩, ?_⟩
          intro z hz
          refine ⟨hz.1, ?_⟩
          rw [inst.breakpoints.upper_eq_coe hlt, WithTop.coe_le_coe]
          exact hz.2.le
        · refine ⟨Set.Ioi (inst.breakpoints.val ℓ), isOpen_Ioi, hin.val_lt, ?_⟩
          intro z hz
          refine ⟨hz, ?_⟩
          rw [inst.breakpoints.upper_eq_top hlt]
          exact le_top
      rcases hopen with ⟨U, hUopen, hxU, hUpiece⟩
      have hUsub : U ⊆ inst.breakpoints.closedPiece ℓ :=
        fun z hz ↦ (hUpiece z hz).mem_closedPiece
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
      have hIoo_sub : Set.Ioo (x - ε) (x + ε) ⊆ U := by
        intro z hz
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1, hz.2]
      have hcont : ContinuousOn (inst.prodPiece j ℓ) (Set.Ioo (x - ε) (x + ε)) :=
        ((inst.prodPiece_concave j ℓ).subset (hIoo_sub.trans hUsub) (convex_Ioo _ _)).continuousOn
          isOpen_Ioo
      have hcontAt : ContinuousAt (inst.prodPiece j ℓ) x :=
        hcont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      have heq : inst.prodCostReal j =ᶠ[𝓝 x] inst.prodPiece j ℓ := by
        filter_upwards [hUopen.mem_nhds hxU] with z hz
        exact inst.prodCostReal_eq_of_inPiece j (hUpiece z hz)
      have hcontCost : ContinuousAt (inst.prodCostReal j) x := hcontAt.congr heq.symm
      exact hcontCost.lowerSemicontinuousAt.lowerSemicontinuousWithinAt _

/-! ### Existence of an Optimal Feasible Schedule -/

/-- Existence of a global optimal schedule on the compact feasible simplex whenever total demand is
nonnegative and `P_j` is lower semicontinuous at breakpoints. -/
theorem exists_isOptimalSchedule {T m : ℕ} (inst : ELSPCInstance T m)
    (hD : 0 ≤ ∑ j : Fin T, inst.demand j)
    (hlsc : inst.IsLowerSemicontAtBreakpoints) :
    ∃ X : Fin T → ℝ, IsOptimalSchedule inst X := by
  by_cases hT : T = 0
  · subst hT
    refine ⟨Fin.elim0, ⟨⟨fun j ↦ j.elim0, inventory_zero _ _⟩, ?_⟩⟩
    intro Y _
    simp [totalCost_eq_sum]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    let D : ℝ := ∑ j : Fin T, inst.demand j
    let S : Set (Fin T → ℝ) := {X | FeasibleSchedule inst.demand X}
    have hSne : S.Nonempty := by
      refine ⟨Pi.single ⟨0, hTpos⟩ D, ?_⟩
      rw [Set.mem_ofPred_eq, feasibleSchedule_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j = ⟨0, hTpos⟩
        · subst hj; simpa [Pi.single_eq_same] using hD
        · simp [Pi.single_eq_of_ne hj]
      · simp [D]
    let Box : Set (Fin T → ℝ) := {X | ∀ j : Fin T, X j ∈ Set.Icc 0 D}
    have hBoxComp : IsCompact Box := isCompact_pi_infinite fun _ ↦ isCompact_Icc
    have hSsub : S ⊆ Box := by
      intro X hX j
      rw [Set.mem_ofPred_eq, feasibleSchedule_iff] at hX
      refine ⟨hX.1 j, ?_⟩
      change X j ≤ ∑ i : Fin T, inst.demand i
      rw [← hX.2]
      exact Finset.single_le_sum (fun i _ ↦ hX.1 i) (Finset.mem_univ j)
    have hSclosed : IsClosed S := by
      have h1 : S = (⋂ j : Fin T, (fun X : Fin T → ℝ ↦ X j) ⁻¹' Set.Ici 0) ∩
          ((fun X : Fin T → ℝ ↦ ∑ j : Fin T, X j) ⁻¹' {D}) := by
        ext X
        simp [S, feasibleSchedule_iff, D]
      rw [h1]
      refine IsClosed.inter (isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_apply j)) ?_
      exact isClosed_singleton.preimage
        (continuous_finset_sum_real Finset.univ fun j _ ↦ continuous_apply j)
    have hScomp : IsCompact S := hBoxComp.of_isClosed_subset hSclosed hSsub
    have hCostLsc : LowerSemicontinuousOn (totalCost inst) S := by
      have hfun : totalCost inst = fun X ↦ ∑ j : Fin T,
          (inst.prodCostReal j (X j) +
            inst.invCost j (inventory inst.demand X (j.val + 1))) :=
        funext fun X ↦ totalCost_eq_sum inst X
      rw [hfun]
      refine lowerSemicontinuousOn_sum fun j _ ↦ ?_
      refine LowerSemicontinuousOn.add ?_ ?_
      · intro X hX y hy
        have hlscj := lowerSemicontinuousOn_prodCostReal inst hlsc j (X j) (hX.nonneg j) y hy
        have htend : Tendsto (fun Y : Fin T → ℝ ↦ Y j) (𝓝[S] X) (𝓝[Set.Ici 0] (X j)) :=
          ((continuous_apply j).continuousWithinAt (s := S) (x := X)).tendsto_nhdsWithin
            fun Y hY ↦ hY.nonneg j
        exact htend.eventually hlscj
      · intro X _ y hy
        have hcontInv : Continuous (fun Y : Fin T → ℝ ↦ inventory inst.demand Y (j.val + 1)) := by
          have hinv_eq : (fun Y : Fin T → ℝ ↦ inventory inst.demand Y (j.val + 1)) =
              fun Y ↦ ∑ k ∈ Finset.Ico 0 (j.val + 1),
                if hk : k < T then Y ⟨k, hk⟩ - inst.demand ⟨k, hk⟩ else 0 :=
            funext fun Y ↦ inventory_eq_sum inst.demand Y (j.val + 1)
          rw [hinv_eq]
          refine continuous_finset_sum_real _ fun k _ ↦ ?_
          split_ifs with hk
          · exact (continuous_apply (⟨k, hk⟩ : Fin T)).sub continuous_const
          · exact continuous_const
        have hev := hcontInv.continuousAt.eventually
          (lowerSemicontinuous_invCost inst j (inventory inst.demand X (j.val + 1)) y hy)
        exact nhdsWithin_le_nhds hev
    obtain ⟨X₀, hX₀S, hmin⟩ := hCostLsc.exists_isMinOn hSne hScomp
    exact ⟨X₀, ⟨hX₀S, fun Y hY ↦ hmin hY⟩⟩

/-! ### Swoveland's Lemma (Lemma 1, `main.tex:219-221`) -/

/-- Structural tie-breaker score: number of zero-inventory indices in `{1, ..., T}` plus number of
`B_τ`-breakpoint periods in `{0, ..., T - 1}`. -/
private noncomputable def structureScore {T m : ℕ} (inst : ELSPCInstance T m)
    (X : Fin T → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin T ↦ inventory inst.demand X (j.val + 1) = 0).card +
    (Finset.univ.filter fun j : Fin T ↦ IsBreakpointPeriod inst.breakpoints X j).card

private lemma structureScore_le {T m : ℕ} (inst : ELSPCInstance T m) (X : Fin T → ℝ) :
    structureScore inst X ≤ 2 * T := by
  classical
  unfold structureScore
  have h1 : (Finset.univ.filter fun j : Fin T ↦
      inventory inst.demand X (j.val + 1) = 0).card ≤ T :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h2 : (Finset.univ.filter fun j : Fin T ↦
      IsBreakpointPeriod inst.breakpoints X j).card ≤ T :=
    (Finset.card_filter_le _ _).trans (by simp)
  omega

/-- Inventory effect of shifting `+δ` at period `j₁` and `-δ` at period `j₂` (`j₁ < j₂`). -/
private lemma inventory_perturb {T : ℕ} (d X : Fin T → ℝ) {j₁ j₂ : Fin T} (h12 : j₁ < j₂)
    (δ : ℝ) (k : ℕ) :
    inventory d (Function.update (Function.update X j₁ (X j₁ + δ)) j₂ (X j₂ - δ)) k =
      if j₁.val < k ∧ k ≤ j₂.val then inventory d X k + δ else inventory d X k := by
  have hne : j₁ ≠ j₂ := ne_of_lt h12
  induction k with
  | zero => simp [inventory_zero]
  | succ k ih =>
    by_cases hkT : k < T
    · rw [inventory_succ _ _ hkT, inventory_succ _ _ hkT, ih]
      let j : Fin T := ⟨k, hkT⟩
      by_cases hj1 : j = j₁
      · have hk1 : k = j₁.val := by simpa [j] using congr_arg Fin.val hj1
        have hlt2 : k < j₂.val := hk1 ▸ h12
        have hupd : Function.update (Function.update X j₁ (X j₁ + δ)) j₂ (X j₂ - δ) ⟨k, hkT⟩ =
            X ⟨k, hkT⟩ + δ := by
          change Function.update (Function.update X j₁ (X j₁ + δ)) j₂ (X j₂ - δ) j = X j + δ
          rw [hj1, Function.update_of_ne hne, Function.update_self]
        rw [hupd]
        split_ifs with hA hB <;> (try omega); ring
      · by_cases hj2 : j = j₂
        · have hk2 : k = j₂.val := by simpa [j] using congr_arg Fin.val hj2
          have hgt1 : j₁.val < k := hk2 ▸ h12
          have hupd : Function.update (Function.update X j₁ (X j₁ + δ)) j₂ (X j₂ - δ) ⟨k, hkT⟩ =
              X ⟨k, hkT⟩ - δ := by
            change Function.update (Function.update X j₁ (X j₁ + δ)) j₂ (X j₂ - δ) j = X j - δ
            rw [hj2, Function.update_self]
          rw [hupd]
          split_ifs with hA hB <;> (try omega); ring
        · have hk1 : k ≠ j₁.val := fun h ↦ hj1 (Fin.ext h)
          have hk2 : k ≠ j₂.val := fun h ↦ hj2 (Fin.ext h)
          have hupd : Function.update (Function.update X j₁ (X j₁ + δ)) j₂ (X j₂ - δ) ⟨k, hkT⟩ =
              X ⟨k, hkT⟩ := by
            change Function.update (Function.update X j₁ (X j₁ + δ)) j₂ (X j₂ - δ) j = X j
            rw [Function.update_of_ne hj2, Function.update_of_ne hj1]
          rw [hupd]
          split_ifs with hA hB <;> (try omega) <;> ring
    · have hkgt : T ≤ k := Nat.le_of_not_lt hkT
      rw [inventory_succ_of_le _ _ hkgt, inventory_succ_of_le _ _ hkgt, ih]
      have hnot1 : ¬ (k + 1 ≤ j₂.val) := by have := j₂.isLt; omega
      have hnot2 : ¬ (k ≤ j₂.val) := by have := j₂.isLt; omega
      simp [hnot1, hnot2]

/-- **Lemma 1 (Swoveland 1975, `main.tex:219-221`, sharp repaired statement)**:
For any ELS-PC instance with nonnegative total demand and lower semicontinuous production costs
at every breakpoint (with uncapacitated top interval `(B_m, +∞)`), there exists an optimal
schedule having at most one fractional period between any two consecutive regeneration points. -/
theorem swoveland_lemma {T m : ℕ} (inst : ELSPCInstance T m)
    (hD : 0 ≤ ∑ j : Fin T, inst.demand j)
    (hlsc : inst.IsLowerSemicontAtBreakpoints) :
    ∃ X : Fin T → ℝ, IsOptimalSchedule inst X ∧ HasAtMostOneFractionalBetweenRegen inst X := by
  classical
  obtain ⟨X₀, hX₀⟩ := exists_isOptimalSchedule inst hD hlsc
  let P : ℕ → Prop := fun s ↦ ∃ X, IsOptimalSchedule inst X ∧ structureScore inst X = s
  have hP0 : ∃ s ≤ 2 * T, P s := ⟨structureScore inst X₀, structureScore_le inst X₀, X₀, hX₀, rfl⟩
  let sMax := Nat.findGreatest P (2 * T)
  have hPsMax : P sMax := by
    rcases hP0 with ⟨s, hsle, hPs⟩
    exact Nat.findGreatest_spec (m := s) hsle hPs
  obtain ⟨X, hXopt, hXscore⟩ := hPsMax
  refine ⟨X, hXopt, ⟨?_⟩⟩
  intro r w hcon j₁ j₂ hr1 h1w hr2 h2w hf1 hf2
  by_contra hne
  suffices hlt_contra : ∀ a b : Fin T, a < b → r ≤ a.val → a.val < w → r ≤ b.val → b.val < w →
      IsFractionalPeriod inst.breakpoints X a → IsFractionalPeriod inst.breakpoints X b → False by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_contra j₁ j₂ h hr1 h1w hr2 h2w hf1 hf2
    · exact hlt_contra j₂ j₁ h hr2 h2w hr1 h1w hf2 hf1
  intro a b hab hra haw hrb hbw hfa hfb
  let ℓ₁ := inst.breakpoints.pieceOf (X a)
  let ℓ₂ := inst.breakpoints.pieceOf (X b)
  have hin1 : inst.breakpoints.InPiece ℓ₁ (X a) := inst.breakpoints.inPiece_pieceOf hfa.pos
  have hin2 : inst.breakpoints.InPiece ℓ₂ (X b) := inst.breakpoints.inPiece_pieceOf hfb.pos
  have hup1 : ∀ h : ℓ₁.val + 1 < m + 1, X a < inst.breakpoints.val ⟨ℓ₁.val + 1, h⟩ := by
    intro h
    have hle : X a ≤ inst.breakpoints.val ⟨ℓ₁.val + 1, h⟩ := by
      have h2 := hin1.le_upper
      rw [inst.breakpoints.upper_eq_coe h, WithTop.coe_le_coe] at h2
      exact h2
    exact lt_of_le_of_ne hle (hfa.ne_breakpoint ⟨ℓ₁.val + 1, h⟩)
  have hup2 : ∀ h : ℓ₂.val + 1 < m + 1, X b < inst.breakpoints.val ⟨ℓ₂.val + 1, h⟩ := by
    intro h
    have hle : X b ≤ inst.breakpoints.val ⟨ℓ₂.val + 1, h⟩ := by
      have h2 := hin2.le_upper
      rw [inst.breakpoints.upper_eq_coe h, WithTop.coe_le_coe] at h2
      exact h2
    exact lt_of_le_of_ne hle (hfb.ne_breakpoint ⟨ℓ₂.val + 1, h⟩)
  let K : Finset ℕ := Finset.Ioc a.val b.val
  have hK_nz : ∀ k ∈ K, inventory inst.demand X k ≠ 0 := by
    intro k hk
    have hk' := Finset.mem_Ioc.mp hk
    exact hcon.inv_ne_zero k (by omega) (by omega)
  let S_pos : Finset ℝ :=
    {X b - inst.breakpoints.val ℓ₂} ∪
    (if h : ℓ₁.val + 1 < m + 1 then {inst.breakpoints.val ⟨ℓ₁.val + 1, h⟩ - X a} else ∅) ∪
    ((K.filter fun k ↦ inventory inst.demand X k < 0).image fun k ↦ -inventory inst.demand X k)
  let S_neg : Finset ℝ :=
    {X a - inst.breakpoints.val ℓ₁} ∪
    (if h : ℓ₂.val + 1 < m + 1 then {inst.breakpoints.val ⟨ℓ₂.val + 1, h⟩ - X b} else ∅) ∪
    ((K.filter fun k ↦ 0 < inventory inst.demand X k).image fun k ↦ inventory inst.demand X k)
  have hSpos_ne : S_pos.Nonempty := ⟨X b - inst.breakpoints.val ℓ₂, by simp [S_pos]⟩
  have hSneg_ne : S_neg.Nonempty := ⟨X a - inst.breakpoints.val ℓ₁, by simp [S_neg]⟩
  let εp : ℝ := S_pos.min' hSpos_ne
  let εm : ℝ := S_neg.min' hSneg_ne
  have hεp_pos : 0 < εp := by
    rw [Finset.lt_min'_iff]
    intro z hz
    simp only [S_pos, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter] at hz
    rcases hz with (rfl | hz2) | ⟨k, ⟨_, hkneg⟩, rfl⟩
    · linarith [hin2.val_lt]
    · split_ifs at hz2 with h
      · rw [Finset.mem_singleton] at hz2; subst hz2; linarith [hup1 h]
      · simp at hz2
    · linarith
  have hεm_pos : 0 < εm := by
    rw [Finset.lt_min'_iff]
    intro z hz
    simp only [S_neg, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter] at hz
    rcases hz with (rfl | hz2) | ⟨k, ⟨_, hkpos⟩, rfl⟩
    · linarith [hin1.val_lt]
    · split_ifs at hz2 with h
      · rw [Finset.mem_singleton] at hz2; subst hz2; linarith [hup2 h]
      · simp at hz2
    · exact hkpos
  have hbounds : ∀ δ : ℝ, -εm ≤ δ → δ ≤ εp →
      X a + δ ∈ inst.breakpoints.closedPiece ℓ₁ ∧
      X b - δ ∈ inst.breakpoints.closedPiece ℓ₂ ∧
      (∀ k ∈ K,
        (inventory inst.demand X k < 0 → inventory inst.demand X k + δ ≤ 0) ∧
        (0 < inventory inst.demand X k → 0 ≤ inventory inst.demand X k + δ)) := by
    intro δ hδlo hδhi
    have hle_b : εp ≤ X b - inst.breakpoints.val ℓ₂ :=
      Finset.min'_le S_pos _ (by simp [S_pos])
    have hle_a : εm ≤ X a - inst.breakpoints.val ℓ₁ :=
      Finset.min'_le S_neg _ (by simp [S_neg])
    refine ⟨?_, ?_, ?_⟩
    · rw [inst.breakpoints.mem_closedPiece_iff]
      refine ⟨by linarith, ?_⟩
      by_cases h : ℓ₁.val + 1 < m + 1
      · rw [inst.breakpoints.upper_eq_coe h, WithTop.coe_le_coe]
        have hle1 : εp ≤ inst.breakpoints.val ⟨ℓ₁.val + 1, h⟩ - X a :=
          Finset.min'_le S_pos _ (by simp [S_pos, h])
        linarith
      · rw [inst.breakpoints.upper_eq_top h]; exact le_top
    · rw [inst.breakpoints.mem_closedPiece_iff]
      refine ⟨by linarith, ?_⟩
      by_cases h : ℓ₂.val + 1 < m + 1
      · rw [inst.breakpoints.upper_eq_coe h, WithTop.coe_le_coe]
        have hle2 : εm ≤ inst.breakpoints.val ⟨ℓ₂.val + 1, h⟩ - X b :=
          Finset.min'_le S_neg _ (by simp [S_neg, h])
        linarith
      · rw [inst.breakpoints.upper_eq_top h]; exact le_top
    · intro k hk
      constructor
      · intro hkneg
        have hlek : εp ≤ -inventory inst.demand X k := by
          apply Finset.min'_le S_pos
          simp only [S_pos, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          exact Or.inr ⟨k, ⟨hk, hkneg⟩, rfl⟩
        linarith
      · intro hkpos
        have hlek : εm ≤ inventory inst.demand X k := by
          apply Finset.min'_le S_neg
          simp only [S_neg, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          exact Or.inr ⟨k, ⟨hk, hkpos⟩, rfl⟩
        linarith
  let Xpert : ℝ → Fin T → ℝ := fun δ ↦
    Function.update (Function.update X a (X a + δ)) b (X b - δ)
  have hXpert_feas : ∀ δ, -εm ≤ δ → δ ≤ εp → FeasibleSchedule inst.demand (Xpert δ) := by
    intro δ hlo hhi
    obtain ⟨ha_mem, hb_mem, _⟩ := hbounds δ hlo hhi
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hjb : j = b
      · subst hjb
        simp only [Xpert, Function.update_self]
        exact le_trans (inst.breakpoints.val_nonneg ℓ₂)
          (inst.breakpoints.mem_closedPiece_iff.mp hb_mem).1
      · by_cases hja : j = a
        · subst hja
          simp only [Xpert, Function.update_of_ne hjb, Function.update_self]
          exact le_trans (inst.breakpoints.val_nonneg ℓ₁)
            (inst.breakpoints.mem_closedPiece_iff.mp ha_mem).1
        · simp only [Xpert, Function.update_of_ne hjb, Function.update_of_ne hja]
          exact hXopt.feasible.nonneg j
    · rw [inventory_perturb inst.demand X hab δ T]
      have hnot : ¬ (T ≤ b.val) := by have := b.isLt; omega
      simp [hnot, hXopt.feasible.terminal_zero]
  have hscore_inc : ∀ δ, -εm ≤ δ → δ ≤ εp →
      (IsBreakpointPeriod inst.breakpoints (Xpert δ) a ∨
        IsBreakpointPeriod inst.breakpoints (Xpert δ) b ∨
        ∃ k ∈ K, inventory inst.demand (Xpert δ) k = 0) →
      structureScore inst X < structureScore inst (Xpert δ) := by
    intro δ _ _ hnew
    let Z₁ := Finset.univ.filter fun j : Fin T ↦ inventory inst.demand X (j.val + 1) = 0
    let Z₂ := Finset.univ.filter fun j : Fin T ↦ inventory inst.demand (Xpert δ) (j.val + 1) = 0
    let B₁ := Finset.univ.filter fun j : Fin T ↦ IsBreakpointPeriod inst.breakpoints X j
    let B₂ := Finset.univ.filter fun j : Fin T ↦ IsBreakpointPeriod inst.breakpoints (Xpert δ) j
    have hZsub : Z₁ ⊆ Z₂ := by
      intro j hj
      simp only [Z₁, Z₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [inventory_perturb inst.demand X hab δ (j.val + 1)]
      split_ifs with hmem
      · exfalso
        exact hK_nz (j.val + 1) (Finset.mem_Ioc.mpr hmem) hj
      · exact hj
    have hBsub : B₁ ⊆ B₂ := by
      intro j hj
      simp only [B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and, isBreakpointPeriod_iff]
        at hj ⊢
      have hja : j ≠ a := fun heq ↦ by
        rcases hj with ⟨τ, hτ⟩
        exact hfa.ne_breakpoint τ (heq ▸ hτ)
      have hjb : j ≠ b := fun heq ↦ by
        rcases hj with ⟨τ, hτ⟩
        exact hfb.ne_breakpoint τ (heq ▸ hτ)
      rcases hj with ⟨τ, hτ⟩
      exact ⟨τ, by simp [Xpert, Function.update_of_ne hjb, Function.update_of_ne hja, hτ]⟩
    have hZle : Z₁.card ≤ Z₂.card := Finset.card_le_card hZsub
    have hBle : B₁.card ≤ B₂.card := Finset.card_le_card hBsub
    change Z₁.card + B₁.card < Z₂.card + B₂.card
    rcases hnew with haB | hbB | ⟨k, hkK, hk0⟩
    · have ha_not : a ∉ B₁ := by
        simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, isBreakpointPeriod_iff,
          not_exists]
        exact hfa.ne_breakpoint
      have ha_in : a ∈ B₂ := by simp [B₂, haB]
      have hlt : B₁.card < B₂.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hBsub, fun heq ↦ ha_not (heq ▸ ha_in)⟩)
      omega
    · have hb_not : b ∉ B₁ := by
        simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, isBreakpointPeriod_iff,
          not_exists]
        exact hfb.ne_breakpoint
      have hb_in : b ∈ B₂ := by simp [B₂, hbB]
      have hlt : B₁.card < B₂.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hBsub, fun heq ↦ hb_not (heq ▸ hb_in)⟩)
      omega
    · have hkIoc := Finset.mem_Ioc.mp hkK
      have hkpos : 1 ≤ k := by omega
      have hkm1 : k - 1 < T := by have := b.isLt; omega
      let jk : Fin T := ⟨k - 1, hkm1⟩
      have hjk_val : jk.val + 1 = k := by simp [jk]; omega
      have hjk_not : jk ∉ Z₁ := by
        simp only [Z₁, Finset.mem_filter, Finset.mem_univ, true_and, hjk_val]
        exact hK_nz k hkK
      have hjk_in : jk ∈ Z₂ := by
        simp only [Z₂, Finset.mem_filter, Finset.mem_univ, true_and, hjk_val]
        exact hk0
      have hlt : Z₁.card < Z₂.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hZsub, fun heq ↦ hjk_not (heq ▸ hjk_in)⟩)
      omega
  have hscore_pos : structureScore inst X < structureScore inst (Xpert εp) := by
    apply hscore_inc εp (by linarith) le_rfl
    have hmem : εp ∈ S_pos := Finset.min'_mem S_pos hSpos_ne
    simp only [S_pos, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter] at hmem
    rcases hmem with (h1 | h2) | ⟨k, ⟨hkK, _⟩, hk⟩
    · refine Or.inr (Or.inl (isBreakpointPeriod_iff.mpr ⟨ℓ₂, ?_⟩))
      simp only [Xpert, Function.update_self]
      linarith
    · split_ifs at h2 with hlt
      · rw [Finset.mem_singleton] at h2
        refine Or.inl (isBreakpointPeriod_iff.mpr ⟨⟨ℓ₁.val + 1, hlt⟩, ?_⟩)
        simp only [Xpert, Function.update_of_ne (ne_of_lt hab), Function.update_self]
        linarith
      · simp at h2
    · refine Or.inr (Or.inr ⟨k, hkK, ?_⟩)
      rw [inventory_perturb inst.demand X hab εp k]
      simp only [Finset.mem_Ioc.mp hkK, and_self, ↓reduceIte]
      linarith
  have hscore_neg : structureScore inst X < structureScore inst (Xpert (-εm)) := by
    apply hscore_inc (-εm) le_rfl (by linarith)
    have hmem : εm ∈ S_neg := Finset.min'_mem S_neg hSneg_ne
    simp only [S_neg, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter] at hmem
    rcases hmem with (h1 | h2) | ⟨k, ⟨hkK, _⟩, hk⟩
    · refine Or.inl (isBreakpointPeriod_iff.mpr ⟨ℓ₁, ?_⟩)
      simp only [Xpert, Function.update_of_ne (ne_of_lt hab), Function.update_self]
      linarith
    · split_ifs at h2 with hlt
      · rw [Finset.mem_singleton] at h2
        refine Or.inr (Or.inl (isBreakpointPeriod_iff.mpr ⟨⟨ℓ₂.val + 1, hlt⟩, ?_⟩))
        simp only [Xpert, Function.update_self]
        linarith
      · simp at h2
    · refine Or.inr (Or.inr ⟨k, hkK, ?_⟩)
      rw [inventory_perturb inst.demand X hab (-εm) k]
      simp only [Finset.mem_Ioc.mp hkK, and_self, ↓reduceIte]
      linarith
  let c₁ : ℝ := εm / (εp + εm)
  let c₂ : ℝ := εp / (εp + εm)
  have hden : 0 < εp + εm := by linarith
  have hc₁ : 0 < c₁ := div_pos hεm_pos hden
  have hc₂ : 0 < c₂ := div_pos hεp_pos hden
  have hc_sum : c₁ + c₂ = 1 := by
    simp only [c₁, c₂]
    field_simp [hden.ne']
    ring
  have hc_comb : c₁ * εp + c₂ * (-εm) = 0 := by
    simp only [c₁, c₂]
    field_simp [hden.ne']
    ring
  obtain ⟨ha_pos, hb_pos, hinv_pos⟩ := hbounds εp (by linarith) le_rfl
  obtain ⟨ha_neg, hb_neg, hinv_neg⟩ := hbounds (-εm) le_rfl (by linarith)
  have hcost_comb : c₁ * totalCost inst (Xpert εp) + c₂ * totalCost inst (Xpert (-εm)) ≤
      totalCost inst X := by
    rw [totalCost_eq_sum, totalCost_eq_sum, totalCost_eq_sum]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hprod_le :
        c₁ * inst.prodCostReal j (Xpert εp j) + c₂ * inst.prodCostReal j (Xpert (-εm) j) ≤
          inst.prodCostReal j (X j) := by
      by_cases hjb : j = b
      · subst hjb
        simp only [Xpert, Function.update_self]
        rw [inst.prodCostReal_eq_of_inPiece j hin2]
        have h1 := inst.prodCostReal_le_prodPiece hlsc j ℓ₂ hb_pos
        have h2 := inst.prodCostReal_le_prodPiece hlsc j ℓ₂ hb_neg
        have hconc := (inst.prodPiece_concave j ℓ₂).2 hb_pos hb_neg hc₁.le hc₂.le hc_sum
        have hx : c₁ • (X j - εp) + c₂ • (X j - (-εm)) = X j := by
          simp only [smul_eq_mul]
          calc c₁ * (X j - εp) + c₂ * (X j - -εm)
              = (c₁ + c₂) * X j - (c₁ * εp + c₂ * (-εm)) := by ring
            _ = X j := by rw [hc_sum, hc_comb]; ring
        rw [hx] at hconc
        simp only [smul_eq_mul] at hconc
        nlinarith only [h1, h2, hconc, hc₁, hc₂]
      · by_cases hja : j = a
        · subst hja
          simp only [Xpert, Function.update_of_ne hjb, Function.update_self]
          rw [inst.prodCostReal_eq_of_inPiece j hin1]
          have h1 := inst.prodCostReal_le_prodPiece hlsc j ℓ₁ ha_pos
          have h2 := inst.prodCostReal_le_prodPiece hlsc j ℓ₁ ha_neg
          have hconc := (inst.prodPiece_concave j ℓ₁).2 ha_pos ha_neg hc₁.le hc₂.le hc_sum
          have hx : c₁ • (X j + εp) + c₂ • (X j + -εm) = X j := by
            simp only [smul_eq_mul]
            calc c₁ * (X j + εp) + c₂ * (X j + -εm)
                = (c₁ + c₂) * X j + (c₁ * εp + c₂ * (-εm)) := by ring
              _ = X j := by rw [hc_sum, hc_comb]; ring
          rw [hx] at hconc
          simp only [smul_eq_mul] at hconc
          nlinarith only [h1, h2, hconc, hc₁, hc₂]
        · simp only [Xpert, Function.update_of_ne hjb, Function.update_of_ne hja]
          have heq : c₁ * inst.prodCostReal j (X j) + c₂ * inst.prodCostReal j (X j) =
              inst.prodCostReal j (X j) := by rw [← add_mul, hc_sum, one_mul]
          exact heq.le
    have hinv_le :
        c₁ * inst.invCost j (inventory inst.demand (Xpert εp) (j.val + 1)) +
          c₂ * inst.invCost j (inventory inst.demand (Xpert (-εm)) (j.val + 1)) ≤
          inst.invCost j (inventory inst.demand X (j.val + 1)) := by
      rw [inventory_perturb inst.demand X hab εp (j.val + 1),
        inventory_perturb inst.demand X hab (-εm) (j.val + 1)]
      split_ifs with hmem
      · have hkK : j.val + 1 ∈ K := Finset.mem_Ioc.mpr hmem
        have hnz : inventory inst.demand X (j.val + 1) ≠ 0 := hK_nz (j.val + 1) hkK
        have hx : c₁ • (inventory inst.demand X (j.val + 1) + εp) +
            c₂ • (inventory inst.demand X (j.val + 1) + -εm) =
            inventory inst.demand X (j.val + 1) := by
          simp only [smul_eq_mul]
          calc c₁ * (inventory inst.demand X (j.val + 1) + εp) +
                c₂ * (inventory inst.demand X (j.val + 1) + -εm)
              = (c₁ + c₂) * inventory inst.demand X (j.val + 1) +
                  (c₁ * εp + c₂ * (-εm)) := by ring
            _ = inventory inst.demand X (j.val + 1) := by rw [hc_sum, hc_comb]; ring
        rcases lt_or_gt_of_ne hnz with hneg | hpos
        · have hp := (hinv_pos _ hkK).1 hneg
          have hn := (hinv_neg _ hkK).1 hneg
          have hconc := (inst.invCost_concave_nonpos j).2 hp hn hc₁.le hc₂.le hc_sum
          rw [hx] at hconc
          simpa only [smul_eq_mul] using hconc
        · have hp := (hinv_pos _ hkK).2 hpos
          have hn := (hinv_neg _ hkK).2 hpos
          have hconc := (inst.invCost_concave_nonneg j).2 hp hn hc₁.le hc₂.le hc_sum
          rw [hx] at hconc
          simpa only [smul_eq_mul] using hconc
      · have heq : c₁ * inst.invCost j (inventory inst.demand X (j.val + 1)) +
            c₂ * inst.invCost j (inventory inst.demand X (j.val + 1)) =
            inst.invCost j (inventory inst.demand X (j.val + 1)) := by
          rw [← add_mul, hc_sum, one_mul]
        exact heq.le
    linarith
  have h_either : totalCost inst (Xpert εp) ≤ totalCost inst X ∨
      totalCost inst (Xpert (-εm)) ≤ totalCost inst X := by
    by_contra hboth
    push Not at hboth
    have hlt1 : c₁ * totalCost inst X < c₁ * totalCost inst (Xpert εp) :=
      mul_lt_mul_of_pos_left hboth.1 hc₁
    have hlt2 : c₂ * totalCost inst X < c₂ * totalCost inst (Xpert (-εm)) :=
      mul_lt_mul_of_pos_left hboth.2 hc₂
    have heq : c₁ * totalCost inst X + c₂ * totalCost inst X = totalCost inst X := by
      rw [← add_mul, hc_sum, one_mul]
    linarith only [hlt1, hlt2, heq, hcost_comb]
  rcases h_either with hle | hle
  · have hopt' : IsOptimalSchedule inst (Xpert εp) :=
      ⟨hXpert_feas εp (by linarith) le_rfl, fun Y hY ↦ hle.trans (hXopt.cost_le Y hY)⟩
    have hleMax : structureScore inst (Xpert εp) ≤ sMax :=
      Nat.le_findGreatest (structureScore_le inst (Xpert εp)) ⟨Xpert εp, hopt', rfl⟩
    omega
  · have hopt' : IsOptimalSchedule inst (Xpert (-εm)) :=
      ⟨hXpert_feas (-εm) le_rfl (by linarith), fun Y hY ↦ hle.trans (hXopt.cost_le Y hY)⟩
    have hleMax : structureScore inst (Xpert (-εm)) ≤ sMax :=
      Nat.le_findGreatest (structureScore_le inst (Xpert (-εm))) ⟨Xpert (-εm), hopt', rfl⟩
    omega

/-! ### Formalization Note Counterexamples for Lemma 1 (`main.tex:219-221`) -/

/-- Counterexample ELS-PL instance (`T = 2, m = 2`) with strictly positive demands `d = (1, 2)`,
zero inventory costs `H_j = 0`, breakpoints `B = (0, 1, 2)`, and strictly positive setup and unit
costs `s = (10, 1, 10)`, `p = (1, 1, 1)` (violating lower semicontinuity at `B_1 = 1`). -/
def counterexampleNoLscInstance : ELSPLInstance 2 2 where
  breakpoints :=
    { val := ![0, 1, 2]
      val_zero := rfl
      strictMono := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all }
  demand := ![1, 2]
  invCost := fun _ _ ↦ 0
  invCost_zero := fun _ ↦ rfl
  invCost_concave_nonpos := fun _ ↦ concaveOn_const 0 (convex_Iic 0)
  invCost_concave_nonneg := fun _ ↦ concaveOn_const 0 (convex_Ici 0)
  setupCost := fun _ ↦ ![10, 1, 10]
  unitCost := fun _ ↦ ![1, 1, 1]

/-- Helper evaluating `prodCostReal` on `counterexampleNoLscInstance`. -/
private lemma counterexample_prodCostReal (j : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    counterexampleNoLscInstance.toELSPCInstance.prodCostReal j x =
      if x = 0 then 0 else if x ≤ 1 then 10 + x else if x ≤ 2 then 1 + x else 10 + x := by
  let inst := counterexampleNoLscInstance
  by_cases h0 : x = 0
  · subst h0; simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    by_cases h1 : x ≤ 1
    · have hin : inst.toELSPCInstance.breakpoints.InPiece 0 x := by
        refine ⟨by simpa [inst, counterexampleNoLscInstance] using hxpos, ?_⟩
        rw [inst.toELSPCInstance.breakpoints.upper_eq_coe (by decide), WithTop.coe_le_coe]
        simpa [inst, counterexampleNoLscInstance] using h1
      rw [inst.toELSPCInstance.prodCostReal_eq_of_inPiece j hin]
      simp [inst, counterexampleNoLscInstance, h0, h1]
    · by_cases h2 : x ≤ 2
      · have hin : inst.toELSPCInstance.breakpoints.InPiece 1 x := by
          refine ⟨by simp [inst, counterexampleNoLscInstance]; linarith, ?_⟩
          rw [inst.toELSPCInstance.breakpoints.upper_eq_coe (by decide), WithTop.coe_le_coe]
          simpa [inst, counterexampleNoLscInstance] using h2
        rw [inst.toELSPCInstance.prodCostReal_eq_of_inPiece j hin]
        simp [inst, counterexampleNoLscInstance, h0, h1, h2]
      · have hin : inst.toELSPCInstance.breakpoints.InPiece 2 x := by
          refine ⟨by simp [inst, counterexampleNoLscInstance]; linarith, ?_⟩
          rw [inst.toELSPCInstance.breakpoints.upper_eq_top (by decide)]
          exact le_top
        rw [inst.toELSPCInstance.prodCostReal_eq_of_inPiece j hin]
        simp [inst, counterexampleNoLscInstance, h0, h1, h2]

/-- **Counterexample to unguarded Lemma 1 (`main.tex:219-221`, omitting lower semicontinuity)**:
On `counterexampleNoLscInstance` (an ELS-PL instance with strictly positive demands, setup costs,
and unit costs), an optimal schedule exists (with cost `5`), yet every optimal schedule has two
fractional periods between the consecutive regeneration points `0` and `2`. -/
theorem lemma1_counterexample_no_lsc :
    (∀ j, 0 < counterexampleNoLscInstance.demand j) ∧
    (∀ j ℓ, 0 < counterexampleNoLscInstance.setupCost j ℓ ∧
      0 < counterexampleNoLscInstance.unitCost j ℓ) ∧
    (∃ X, IsOptimalSchedule counterexampleNoLscInstance.toELSPCInstance X) ∧
    (∀ X, IsOptimalSchedule counterexampleNoLscInstance.toELSPCInstance X →
      ¬ HasAtMostOneFractionalBetweenRegen counterexampleNoLscInstance.toELSPCInstance X) := by
  let inst := counterexampleNoLscInstance.toELSPCInstance
  have hdem : ∀ j, 0 < counterexampleNoLscInstance.demand j := by
    intro j; fin_cases j <;> simp [counterexampleNoLscInstance]
  have hpos_sp : ∀ j ℓ, 0 < counterexampleNoLscInstance.setupCost j ℓ ∧
      0 < counterexampleNoLscInstance.unitCost j ℓ := by
    intro j ℓ; fin_cases j <;> fin_cases ℓ <;> simp [counterexampleNoLscInstance]
  have hcost_formula : ∀ Y, FeasibleSchedule inst.demand Y →
      totalCost inst Y = inst.prodCostReal 0 (Y 0) + inst.prodCostReal 1 (Y 1) := by
    intro Y _
    rw [totalCost_eq_sum, Fin.sum_univ_two]
    simp [inst, counterexampleNoLscInstance]
  have hsum_eq : ∀ Y, FeasibleSchedule inst.demand Y → Y 0 + Y 1 = 3 := by
    intro Y hY
    rw [feasibleSchedule_iff] at hY
    have h2 := hY.2
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h2
    simp only [inst, ELSPLInstance.toELSPCInstance_demand, counterexampleNoLscInstance,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
    linarith
  have hcost_ge : ∀ Y, FeasibleSchedule inst.demand Y →
      5 ≤ totalCost inst Y ∧ (totalCost inst Y = 5 → 1 < Y 0 ∧ Y 0 < 2 ∧ 1 < Y 1 ∧ Y 1 < 2) := by
    intro Y hY
    rw [hcost_formula Y hY]
    have h0 := hY.nonneg 0
    have h1 := hY.nonneg 1
    have hsum := hsum_eq Y hY
    rw [counterexample_prodCostReal 0 h0, counterexample_prodCostReal 1 h1]
    split_ifs <;> constructor <;> (try linarith) <;> intro heq <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hXstar_feas : FeasibleSchedule inst.demand ![(3 : ℝ) / 2, 3 / 2] := by
    rw [feasibleSchedule_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [inst, ELSPLInstance.toELSPCInstance_demand, counterexampleNoLscInstance,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  have hXstar_cost : totalCost inst ![(3 : ℝ) / 2, 3 / 2] = 5 := by
    rw [hcost_formula _ hXstar_feas]
    rw [counterexample_prodCostReal 0 (by norm_num), counterexample_prodCostReal 1 (by norm_num)]
    norm_num
  have hXstar_opt : IsOptimalSchedule inst ![(3 : ℝ) / 2, 3 / 2] :=
    ⟨hXstar_feas, fun Y hY ↦ by rw [hXstar_cost]; exact (hcost_ge Y hY).1⟩
  refine ⟨hdem, hpos_sp, ⟨![3 / 2, 3 / 2], hXstar_opt⟩, ?_⟩
  intro X hXopt hprop
  have hXcost : totalCost inst X = 5 :=
    le_antisymm (by rw [← hXstar_cost]; exact hXopt.cost_le _ hXstar_feas)
      (hcost_ge X hXopt.feasible).1
  obtain ⟨h0gt, h0lt, h1gt, h1lt⟩ := (hcost_ge X hXopt.feasible).2 hXcost
  have hI1 : inventory inst.demand X 1 = X 0 - 1 := by
    rw [inventory_succ _ _ (by omega : 0 < 2), inventory_zero]
    simp [inst, counterexampleNoLscInstance]
  have hcon : ConsecutiveRegen inst.demand X 0 2 := by
    refine ⟨by omega, le_rfl, inventory_zero _ _, hXopt.feasible.terminal_zero, ?_⟩
    intro k hk0 hk2
    have hk1 : k = 1 := by omega
    subst hk1
    rw [hI1]
    linarith
  have hf0 : IsFractionalPeriod inst.breakpoints X 0 := by
    refine ⟨by linarith, fun τ ↦ ?_⟩
    fin_cases τ <;> (simp [inst, counterexampleNoLscInstance]; linarith)
  have hf1 : IsFractionalPeriod inst.breakpoints X 1 := by
    refine ⟨by linarith, fun τ ↦ ?_⟩
    fin_cases τ <;> (simp [inst, counterexampleNoLscInstance]; linarith)
  have heq := hprop.unique 0 2 hcon 0 1 (by omega) (by omega) (by omega) (by omega) hf0 hf1
  exact Fin.zero_ne_one heq

/-- **Counterexample to finite upper capacity `B_{m+1}` excluded from `B_τ`-periods
(`main.tex:215-221, 260`)**:
For `T = 2`, `m = 1`, breakpoints `B_0 = 0, B_1 = 2`, finite upper cap `B_2 = 5`, and demands
`d = (4, 6)`, the unique feasible schedule `X` satisfying `0 ≤ X_j ≤ 5` is `X = (5, 5)`, which
has `I_1 = 1 ≠ 0` and both periods fractional relative to `{B_0, B_1} = {0, 2}`. -/
theorem lemma1_counterexample_finite_cap :
    let B : Breakpoints 1 :=
      { val := ![0, 2]
        val_zero := rfl
        strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
    let d : Fin 2 → ℝ := ![4, 6]
    (∃ X : Fin 2 → ℝ, FeasibleSchedule d X ∧ ∀ j, X j ≤ 5) ∧
    (∀ X : Fin 2 → ℝ, FeasibleSchedule d X → (∀ j, X j ≤ 5) →
      ConsecutiveRegen d X 0 2 ∧
        IsFractionalPeriod B X 0 ∧ IsFractionalPeriod B X 1) := by
  intro B d
  constructor
  · refine ⟨![5, 5], ?_, fun j ↦ by fin_cases j <;> norm_num⟩
    rw [feasibleSchedule_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · intro X hX hcap
    have hsum : X 0 + X 1 = 10 := by
      have h2 := (feasibleSchedule_iff.mp hX).2
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h2
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
      linarith
    have h0 : X 0 = 5 := by linarith [hcap 0, hcap 1]
    have h1 : X 1 = 5 := by linarith [hcap 0, hcap 1]
    have hI1 : inventory d X 1 = 1 := by
      rw [inventory_succ _ _ (by omega : 0 < 2), inventory_zero]
      simp [d, h0]; norm_num
    refine ⟨⟨by omega, le_rfl, inventory_zero _ _, hX.terminal_zero, fun k hk0 hk2 ↦ ?_⟩, ?_, ?_⟩
    · have hk1 : k = 1 := by omega
      subst hk1; rw [hI1]; norm_num
    · refine ⟨by linarith, fun τ ↦ ?_⟩
      fin_cases τ <;> simp [B, h0]
    · refine ⟨by linarith, fun τ ↦ ?_⟩
      fin_cases τ <;> simp [B, h1]

end Papers.arxiv_2403_16314
