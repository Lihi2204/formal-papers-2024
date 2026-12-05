module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00996.SegmentTree
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Pi

/-!
# Crude `2`-Approximation for Klee's Measure Problem (Algorithm 1 & Lemma 2)

This module formalizes Algorithm 1 and Lemma 2 of Bringmann, Larsen, Nusser, Rotenberg, and Wang
(*"Approximating Klee's Measure Problem and a Lower Bound for Union Volume Estimation"*,
`arXiv:2410.00996`, `main-arxiv.tex:428-479`).

## Main definitions

* `Papers.arxiv_2410_00996.prefixVol`, `totalBoxVol`, `binSearchPrefix`: prefix sums
  `S_j = ∑_{i < j} Vol(O_i)` and `O(log n)` binary search (`main-arxiv.tex:437, 441`).
* `Papers.arxiv_2410_00996.sampleInBox`: affine uniform sampler `[0, 1]^d → B`
  (`main-arxiv.tex:442`).
* `Papers.arxiv_2410_00996.crudeMeasure` and `algCrude`: Algorithm 1 (`main-arxiv.tex:433-446`),
  running `40 n` independent trials with the `appears` data structure from Lemma 1.

## Main results

* `Papers.arxiv_2410_00996.map_sampleInBox_uniform`: `sampleInBox B` transports the uniform
  measure on `(0, 1]^d` to normalized Lebesgue measure on `B`.
* `Papers.arxiv_2410_00996.lem_crude`: Lemma 2 (`main-arxiv.tex:428-431`), proving that
  Algorithm 1 produces an unbiased estimator of `kleeVolume O`, achieves a `2`-approximation with
  probability at least `0.9`, and runs in `O_d(n log₂^{d+1}(n))` steps.
-/

public section

namespace Papers.arxiv_2410_00996

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Prefix volume sum `S_j = ∑_{i < j} Vol(O_i)` for `j ∈ {0, …, n}` (`main-arxiv.tex:437`). -/
noncomputable def prefixVol {d n : ℕ} (O : Fin n → Box d) (j : ℕ) : ℝ :=
  ∑ i : Fin n, if i.1 < j then (O i).vol else 0

/-- Total sum of individual box volumes `S_n = ∑_{i=1}^n Vol(O_i)`. -/
noncomputable def totalBoxVol {d n : ℕ} (O : Fin n → Box d) : ℝ :=
  ∑ i : Fin n, (O i).vol

/-- Sum representation of `totalBoxVol`. -/
theorem totalBoxVol_eq_sum {d n : ℕ} (O : Fin n → Box d) :
    totalBoxVol O = ∑ i : Fin n, (O i).vol := by rfl

private theorem prefixVol_zero {d n : ℕ} (O : Fin n → Box d) : prefixVol O 0 = 0 := by
  simp [prefixVol]

private theorem prefixVol_succ {d n : ℕ} (O : Fin n → Box d) (j : Fin n) :
    prefixVol O (j.1 + 1) = prefixVol O j.1 + (O j).vol := by
  simp only [prefixVol]
  have hsplit : ∀ i : Fin n,
      (if i.1 < j.1 + 1 then (O i).vol else 0) =
        (if i.1 < j.1 then (O i).vol else 0) + (if i = j then (O i).vol else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      by_cases hlt : i.1 < j.1
      · have hlt' : i.1 < j.1 + 1 := by omega
        simp [hlt, hlt', hij]
      · have hlt' : ¬ i.1 < j.1 + 1 := by omega
        simp [hlt, hlt', hij]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

private theorem prefixVol_end {d n : ℕ} (O : Fin n → Box d) :
    prefixVol O n = totalBoxVol O := by
  simp only [prefixVol, totalBoxVol]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.2]

private theorem prefixVol_mono {d n : ℕ} (O : Fin n → Box d) {a b : ℕ} (hab : a ≤ b) :
    prefixVol O a ≤ prefixVol O b := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact (O i).vol_nonneg
  · exact le_rfl

private theorem prefixVol_nonneg {d n : ℕ} (O : Fin n → Box d) (k : ℕ) :
    0 ≤ prefixVol O k := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact (O i).vol_nonneg
  · exact le_rfl

private theorem prefixVol_le_total {d n : ℕ} (O : Fin n → Box d) (k : ℕ) :
    prefixVol O k ≤ totalBoxVol O := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact (O i).vol_nonneg

private theorem totalBoxVol_nonneg {d n : ℕ} (O : Fin n → Box d) : 0 ≤ totalBoxVol O :=
  Finset.sum_nonneg fun i _ ↦ (O i).vol_nonneg

private theorem kleeVolume_le_totalBoxVol {d n : ℕ} (O : Fin n → Box d) :
    kleeVolume O ≤ totalBoxVol O := by
  rw [kleeVolume_eq_toReal, totalBoxVol]
  have hun : boxUnion O = ⋃ i : Fin n, (O i).toSet := by
    ext x; simp [mem_boxUnion_iff]
  have hle : volume (boxUnion O) ≤ ∑ i : Fin n, volume (O i).toSet := by
    rw [hun]; exact measure_iUnion_fintype_le volume fun i ↦ (O i).toSet
  have hfin : (∑ i : Fin n, volume (O i).toSet) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun i _ ↦ (O i).volume_toSet_lt_top).ne
  calc (volume (boxUnion O)).toReal
      ≤ (∑ i : Fin n, volume (O i).toSet).toReal := ENNReal.toReal_mono hfin hle
    _ = ∑ i : Fin n, (O i).vol := by
        rw [ENNReal.toReal_sum fun i _ ↦ (O i).volume_toSet_lt_top.ne]
        exact Finset.sum_congr rfl fun i _ ↦ (Box.vol_eq_toReal _).symm

private theorem totalBoxVol_le_mul_kleeVolume {d n : ℕ} (O : Fin n → Box d) :
    totalBoxVol O ≤ (n : ℝ) * kleeVolume O := by
  calc totalBoxVol O = ∑ i : Fin n, (O i).vol := rfl
    _ ≤ ∑ _i : Fin n, kleeVolume O := Finset.sum_le_sum fun i _ ↦ vol_le_kleeVolume O i
    _ = (n : ℝ) * kleeVolume O := by simp

/-- Binary search on `[lo, hi]` for the smallest index `j` satisfying `u ≤ f (j + 1)`, returning
`(index, steps)`. -/
noncomputable def binSearchPrefixAux (f : ℕ → ℝ) (u : ℝ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 1)
  | fuel + 1, lo, hi =>
      if hi ≤ lo then (lo, 1)
      else
        let mid := (lo + hi) / 2
        if u ≤ f (mid + 1) then
          let r := binSearchPrefixAux f u fuel lo mid
          (r.1, r.2 + 1)
        else
          let r := binSearchPrefixAux f u fuel (mid + 1) hi
          (r.1, r.2 + 1)

/-- Binary search for the smallest `i ∈ Fin n` with `u ≤ S_{i+1} / S_n` (`main-arxiv.tex:441`). -/
noncomputable def binSearchPrefix {d n : ℕ} (O : Fin n → Box d) (u : ℝ) : ℕ × ℕ :=
  let S := totalBoxVol O
  binSearchPrefixAux (fun k ↦ prefixVol O k / S) u (Nat.clog 2 (n + 1)) 0 (n - 1)

private theorem binSearchPrefixAux_steps (f : ℕ → ℝ) (u : ℝ) (fuel lo hi : ℕ) :
    (binSearchPrefixAux f u fuel lo hi).2 ≤ fuel + 1 := by
  induction fuel generalizing lo hi with
  | zero => simp [binSearchPrefixAux]
  | succ f' ih =>
      simp only [binSearchPrefixAux]
      split_ifs
      · omega
      · have := ih lo ((lo + hi) / 2); omega
      · have := ih ((lo + hi) / 2 + 1) hi; omega

private theorem measurableSet_binSearchPrefixAux_eq (f : ℕ → ℝ)
    (fuel lo hi target : ℕ) :
    MeasurableSet {u : ℝ | (binSearchPrefixAux f u fuel lo hi).1 = target} := by
  induction fuel generalizing lo hi with
  | zero =>
      simp only [binSearchPrefixAux]
      by_cases h : lo = target <;> simp [h]
  | succ f' ih =>
      simp only [binSearchPrefixAux]
      by_cases hle : hi ≤ lo
      · simp only [hle, ↓reduceIte]
        by_cases h : lo = target <;> simp [h]
      · simp only [hle, ↓reduceIte]
        have heq : {u : ℝ | (if u ≤ f ((lo + hi) / 2 + 1) then
              ((binSearchPrefixAux f u f' lo ((lo + hi) / 2)).1,
               (binSearchPrefixAux f u f' lo ((lo + hi) / 2)).2 + 1)
            else ((binSearchPrefixAux f u f' ((lo + hi) / 2 + 1) hi).1,
                  (binSearchPrefixAux f u f' ((lo + hi) / 2 + 1) hi).2 + 1)).1 = target} =
            (Set.Iic (f ((lo + hi) / 2 + 1)) ∩
              {u | (binSearchPrefixAux f u f' lo ((lo + hi) / 2)).1 = target}) ∪
            ((Set.Iic (f ((lo + hi) / 2 + 1)))ᶜ ∩
              {u | (binSearchPrefixAux f u f' ((lo + hi) / 2 + 1) hi).1 = target}) := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic,
            Set.mem_compl_iff]
          split_ifs with h <;> simp [h]
        rw [heq]
        exact (measurableSet_Iic.inter (ih _ _)).union (measurableSet_Iic.compl.inter (ih _ _))

private theorem binSearchPrefixAux_spec {f : ℕ → ℝ} (hmono : ∀ a b, a ≤ b → f a ≤ f b)
    (u : ℝ) (fuel lo hi : ℕ) (hfuel : hi - lo < 2 ^ fuel)
    (hlo : f lo < u) (hhi : u ≤ f (hi + 1)) :
    let j := (binSearchPrefixAux f u fuel lo hi).1
    lo ≤ j ∧ j ≤ hi ∧ f j < u ∧ u ≤ f (j + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
      have hlohi : lo = hi := by
        simp at hfuel
        by_contra hne
        have := hmono (hi + 1) lo (by omega); linarith
      subst hlohi
      simp only [binSearchPrefixAux]
      exact ⟨le_rfl, le_rfl, hlo, hhi⟩
  | succ f' ih =>
      simp only [binSearchPrefixAux]
      split_ifs with hle hu
      · have hlohi : lo = hi := by
          by_contra hne
          have := hmono (hi + 1) lo (by omega); linarith
        subst hlohi
        exact ⟨le_rfl, le_rfl, hlo, hhi⟩
      · set mid := (lo + hi) / 2
        have h2 : 2 ^ (f' + 1) = 2 * 2 ^ f' := by ring
        rcases ih lo mid (by omega) hlo hu with ⟨h1, h2', h3, h4⟩
        exact ⟨h1, h2'.trans (by omega), h3, h4⟩
      · set mid := (lo + hi) / 2
        have h2 : 2 ^ (f' + 1) = 2 * 2 ^ f' := by ring
        rcases ih (mid + 1) hi (by omega) (not_le.mp hu) hhi with ⟨h1, h2', h3, h4⟩
        exact ⟨(by omega : lo ≤ mid + 1).trans h1, h2', h3, h4⟩

private theorem binSearchPrefix_eq_iff {d n : ℕ} (hn : 1 ≤ n) (O : Fin n → Box d)
    (hS : 0 < totalBoxVol O) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) (j : Fin n) :
    (binSearchPrefix O u).1 = j.1 ↔
      u ∈ Set.Ioc (prefixVol O j.1 / totalBoxVol O) (prefixVol O (j.1 + 1) / totalBoxVol O) := by
  have hmono : ∀ a b, a ≤ b → prefixVol O a / totalBoxVol O ≤ prefixVol O b / totalBoxVol O :=
    fun a b hab ↦ div_le_div_of_nonneg_right (prefixVol_mono O hab) hS.le
  have hfuel : (n - 1) - 0 < 2 ^ Nat.clog 2 (n + 1) := by
    have := Nat.le_pow_clog one_lt_two (n + 1); omega
  have hlo : prefixVol O 0 / totalBoxVol O < u := by
    rw [prefixVol_zero, zero_div]; exact hu.1
  have hhi : u ≤ prefixVol O ((n - 1) + 1) / totalBoxVol O := by
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, prefixVol_end, div_self hS.ne']; exact hu.2
  rcases binSearchPrefixAux_spec hmono u (Nat.clog 2 (n + 1)) 0 (n - 1) hfuel hlo hhi with
    ⟨_, _, hlt_r, hle_r⟩
  let r := (binSearchPrefix O u).1
  have hlt_r' : prefixVol O r / totalBoxVol O < u := hlt_r
  have hle_r' : u ≤ prefixVol O (r + 1) / totalBoxVol O := hle_r
  constructor
  · intro heq; rw [← heq]; exact ⟨hlt_r', hle_r'⟩
  · rintro ⟨hj1, hj2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono (r + 1) j.1 (by omega); linarith
    · have := hmono (j.1 + 1) r (by omega); linarith

/-- Affine coordinate map `[0, 1]^d → B` used to draw a uniform point from `B`
(`main-arxiv.tex:442`). -/
def sampleInBox {d : ℕ} (B : Box d) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ B.lower k + B.sideLength k * w k

/-- Coordinate formula for `sampleInBox B`. -/
theorem sampleInBox_apply {d : ℕ} (B : Box d) (w : Fin d → ℝ) (k : Fin d) :
    sampleInBox B w k = B.lower k + B.sideLength k * w k := by rfl

/-- Measurability of the affine box sampler `sampleInBox B`. -/
@[fun_prop]
theorem measurable_sampleInBox {d : ℕ} (B : Box d) : Measurable (sampleInBox B) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  unfold sampleInBox
  fun_prop

/-- Pushforward of `Measure.pi (fun _ ↦ uniformMeasure 0 1)` under `sampleInBox B` is normalized
Lebesgue measure on `B.toSet` for any proper box `B`. -/
theorem map_sampleInBox_uniform {d : ℕ} {B : Box d} (hB : B.IsProper) :
    (Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1)).map (sampleInBox B) =
      (ENNReal.ofReal B.vol)⁻¹ • volume.restrict B.toSet := by
  have hmap_pi := Measure.pi_map_pi (μ := fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1)
    (f := fun (k : Fin d) (x : ℝ) ↦ B.lower k + B.sideLength k * x)
    (fun k ↦ (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable)
  have heq_f : (fun (w : Fin d → ℝ) (k : Fin d) ↦ B.lower k + B.sideLength k * w k) =
      sampleInBox B := rfl
  rw [← heq_f, hmap_pi]
  have hcoord : ∀ k : Fin d,
      (TauCeti.Probability.uniformMeasure 0 1).map
        (fun x ↦ B.lower k + B.sideLength k * x) =
      TauCeti.Probability.uniformMeasure (B.lower k) (B.upper k) := fun k ↦ by
    simpa only [Box.sideLength_eq_sub] using
      TauCeti.Probability.map_uniformMeasure_affine (hB.lt k)
  simp_rw [hcoord]
  have : ∀ k : Fin d, SigmaFinite (TauCeti.Probability.uniformMeasure (B.lower k) (B.upper k)) :=
    fun k ↦ have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hB.lt k); inferInstance
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hbox_pi : B.toSet = Set.univ.pi fun k ↦ Set.Icc (B.lower k) (B.upper k) := by
    ext x; simp only [Box.mem_toSet_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  rw [hbox_pi, ← Set.pi_inter_distrib, MeasureTheory.volume_pi_pi]
  have hIcc_Ioc : ∀ k : Fin d,
      volume (s k ∩ Set.Icc (B.lower k) (B.upper k)) =
      volume (s k ∩ Set.Ioc (B.lower k) (B.upper k)) := by
    intro k
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ Set.Ioc_subset_Icc_self))
    have hsub : s k ∩ Set.Icc (B.lower k) (B.upper k) ⊆
        (s k ∩ Set.Ioc (B.lower k) (B.upper k)) ∪ {B.lower k} := by
      intro x ⟨hxs, hlo, hhi⟩
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hxs, hlt, hhi⟩
    calc volume (s k ∩ Set.Icc (B.lower k) (B.upper k))
        ≤ volume ((s k ∩ Set.Ioc (B.lower k) (B.upper k)) ∪ {B.lower k}) := measure_mono hsub
      _ ≤ volume (s k ∩ Set.Ioc (B.lower k) (B.upper k)) + volume ({B.lower k} : Set ℝ) :=
          measure_union_le _ _
      _ = volume (s k ∩ Set.Ioc (B.lower k) (B.upper k)) := by simp
  simp_rw [hIcc_Ioc]
  have hvol_prod : ENNReal.ofReal B.vol = ∏ k : Fin d, ENNReal.ofReal (B.sideLength k) := by
    rw [Box.vol_eq_toReal, ENNReal.ofReal_toReal B.volume_toSet_lt_top.ne, Box.volume_toSet]
  rw [hvol_prod, ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr ENNReal.ofReal_ne_top),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [TauCeti.Probability.uniformMeasure_apply, Box.sideLength_eq_sub]

/-- Single-trial sample space `(u, w) ∈ ℝ × ℝ^d` for Algorithm 1 (`main-arxiv.tex:441-442`). -/
abbrev CrudeTrialSpace (d : ℕ) : Type :=
  ℝ × (Fin d → ℝ)

/-- Single-trial probability measure `Unif(0, 1) × Unif(0, 1)^d`. -/
noncomputable def crudeTrialMeasure (d : ℕ) : Measure (CrudeTrialSpace d) :=
  (TauCeti.Probability.uniformMeasure 0 1).prod
    (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1)

instance instIsProbabilityMeasure_crudeTrialMeasure (d : ℕ) :
    IsProbabilityMeasure (crudeTrialMeasure d) := by
  unfold crudeTrialMeasure; infer_instance

/-- Probability space for all `40 n` independent trials of Algorithm 1. -/
abbrev CrudeSpace (d n : ℕ) : Type :=
  Fin (40 * n) → CrudeTrialSpace d

/-- Product probability measure for Algorithm 1. -/
noncomputable def crudeMeasure (d n : ℕ) : Measure (CrudeSpace d n) :=
  Measure.pi fun _ : Fin (40 * n) ↦ crudeTrialMeasure d

instance instIsProbabilityMeasure_crudeMeasure (d n : ℕ) :
    IsProbabilityMeasure (crudeMeasure d n) := by
  unfold crudeMeasure; infer_instance

/-- Disjoint last-appearance region `D_j = O_j \ ⋃_{r > j} O_r` (`main-arxiv.tex:456`). -/
def lastAppearanceSet {d n : ℕ} (O : Fin n → Box d) (j : Fin n) : Set (Fin d → ℝ) :=
  (O j).toSet \ ⋃ (r : Fin n) (_ : j.1 + 1 ≤ r.1), (O r).toSet

private def afterSet {d n : ℕ} (O : Fin n → Box d) (j : Fin n) : Set (Fin d → ℝ) :=
  ⋃ (r : Fin n) (_ : j.1 + 1 ≤ r.1), (O r).toSet

private theorem measurableSet_afterSet {d n : ℕ} (O : Fin n → Box d) (j : Fin n) :
    MeasurableSet (afterSet O j) :=
  MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ (O r).measurableSet_toSet

private theorem measurableSet_lastAppearanceSet {d n : ℕ} (O : Fin n → Box d) (j : Fin n) :
    MeasurableSet (lastAppearanceSet O j) :=
  (O j).measurableSet_toSet.diff (measurableSet_afterSet O j)

private theorem pairwise_disjoint_lastAppearanceSet {d n : ℕ} (O : Fin n → Box d) :
    Pairwise (Function.onFun Disjoint (lastAppearanceSet O)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, by omega, hxj.1⟩)
  · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, by omega, hxi.1⟩)

private theorem iUnion_lastAppearanceSet {d n : ℕ} (O : Fin n → Box d) :
    (⋃ j : Fin n, lastAppearanceSet O j) = boxUnion O := by
  ext x
  simp only [Set.mem_iUnion, mem_boxUnion_iff]
  constructor
  · rintro ⟨j, hxj⟩; exact ⟨j, hxj.1⟩
  · rintro ⟨i, hxi⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x ∈ (O j).toSet
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
    let jMax := S.max' hSne
    have hjMem : x ∈ (O jMax).toSet := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    refine ⟨jMax, hjMem, fun hlater ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hlater with ⟨r, hrgt, hxr⟩
    have hle : r ≤ jMax := Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxr⟩)
    exact absurd hle (not_le.mpr (show jMax.1 < r.1 by omega))

private theorem sum_vol_lastAppearanceSet {d n : ℕ} (O : Fin n → Box d) :
    (∑ j : Fin n, (volume (lastAppearanceSet O j)).toReal) = kleeVolume O := by
  have hfin : ∀ j : Fin n, volume (lastAppearanceSet O j) ≠ ∞ := fun j ↦
    ((measure_mono Set.sdiff_subset).trans_lt (O j).volume_toSet_lt_top).ne
  have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin n)), lastAppearanceSet O j) = boxUnion O := by
    simpa using iUnion_lastAppearanceSet O
  rw [← ENNReal.toReal_sum (fun j _ ↦ hfin j),
    ← measure_biUnion_finset (fun i _ j _ hij ↦ pairwise_disjoint_lastAppearanceSet O hij)
      (fun j _ ↦ measurableSet_lastAppearanceSet O j),
    hunion, kleeVolume_eq_toReal]

/-- Single-trial indicator (returning `1` if `not appears(x, i + 1)`, else `0`) and step count
for Algorithm 1 (`main-arxiv.tex:441-443`). -/
noncomputable def crudeTrialRun {d n : ℕ} (O : Fin n → Box d) (ds : AppearsDS d)
    (z : CrudeTrialSpace d) : ℝ × ℕ :=
  let bs := binSearchPrefix O z.1
  if h : bs.1 < n then
    let i : Fin n := ⟨bs.1, h⟩
    let x := sampleInBox (O i) z.2
    let q := ds.query x (i.1 + 1)
    (if q.1 then 0 else 1, bs.2 + d + q.2 + 1)
  else
    (0, bs.2 + 1)

/-- Output estimate `Ṽ = (N / (40 n)) · S_n` and total step count of Algorithm 1
(`main-arxiv.tex:433-446`). -/
noncomputable def algCrude {d n : ℕ} (O : Fin n → Box d) (ds : AppearsDS d)
    (ω : CrudeSpace d n) : ℝ × ℕ :=
  let S := totalBoxVol O
  if S ≤ 0 then
    (0, n + 1)
  else
    let hits := ∑ t : Fin (40 * n), (crudeTrialRun O ds (ω t)).1
    let steps := n + ∑ t : Fin (40 * n), (crudeTrialRun O ds (ω t)).2
    ((hits / (40 * n : ℝ)) * S, steps)

private theorem crudeTrialRun_eq_sum {d n : ℕ} (O : Fin n → Box d) (z : CrudeTrialSpace d) :
    (crudeTrialRun O (buildAppearsDS O) z).1 =
      ∑ j : Fin n,
        (if (binSearchPrefix O z.1).1 = j.1 then (1 : ℝ) else 0) *
        (@ite ℝ (sampleInBox (O j) z.2 ∉ afterSet O j) (Classical.propDecidable _) 1 0) := by
  classical
  unfold crudeTrialRun
  dsimp only
  split_ifs with hlt hq
  · set j0 : Fin n := ⟨(binSearchPrefix O z.1).1, hlt⟩
    have hmem : sampleInBox (O j0) z.2 ∈ afterSet O j0 := by
      rcases (AppearsDS.query_correct O _ _).mp hq with ⟨r, hr, hxr⟩
      exact Set.mem_iUnion₂.mpr ⟨r, hr, hxr⟩
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : (binSearchPrefix O z.1).1 = j.1
    · have hjeq : j0 = j := Fin.ext hj
      subst hjeq
      simp [hmem]
    · simp [hj]
  · set j0 : Fin n := ⟨(binSearchPrefix O z.1).1, hlt⟩
    have hnot : sampleInBox (O j0) z.2 ∉ afterSet O j0 := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨r, hr, hxr⟩
      exact hq ((AppearsDS.query_correct O _ _).mpr ⟨r, hr, hxr⟩)
    symm
    rw [Finset.sum_eq_single j0]
    · simp [j0, hnot]
    · intro j _ hne
      have : (binSearchPrefix O z.1).1 ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [this]
    · simp
  · symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : (binSearchPrefix O z.1).1 ≠ j.1 := by omega
    simp [this]

/-- Measurability of the single-trial indicator `(crudeTrialRun O (buildAppearsDS O) z).1`. -/
theorem crudeTrialRun_measurable {d n : ℕ} (O : Fin n → Box d) :
    Measurable (fun z : CrudeTrialSpace d ↦ (crudeTrialRun O (buildAppearsDS O) z).1) := by
  classical
  rw [funext (crudeTrialRun_eq_sum O)]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.mul ?_ ?_
  · have hset : MeasurableSet {z : CrudeTrialSpace d | (binSearchPrefix O z.1).1 = j.1} :=
      (measurableSet_binSearchPrefixAux_eq _ _ _ _ _).preimage measurable_fst
    exact measurable_const.ite hset measurable_const
  · have hset : MeasurableSet {z : CrudeTrialSpace d | sampleInBox (O j) z.2 ∉ afterSet O j} :=
      (measurableSet_afterSet O j).compl.preimage
        ((measurable_sampleInBox (O j)).comp measurable_snd)
    exact measurable_const.ite hset measurable_const

/-- Single-trial indicator takes values in `{0, 1}`. -/
theorem crudeTrialRun_zero_or_one {d n : ℕ} (O : Fin n → Box d) (ds : AppearsDS d)
    (z : CrudeTrialSpace d) :
    (crudeTrialRun O ds z).1 = 0 ∨ (crudeTrialRun O ds z).1 = 1 := by
  unfold crudeTrialRun
  dsimp only
  split_ifs <;> simp

private theorem crudeTrialRun_memLp {d n : ℕ} (O : Fin n → Box d) :
    MemLp (fun z : CrudeTrialSpace d ↦ (crudeTrialRun O (buildAppearsDS O) z).1) 2
      (crudeTrialMeasure d) := by
  refine MemLp.of_bound (crudeTrialRun_measurable O).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rcases crudeTrialRun_zero_or_one O (buildAppearsDS O) z with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem integral_crudeTrialRun {d n : ℕ} (hn : 1 ≤ n) (O : Fin n → Box d)
    (hS : 0 < totalBoxVol O) :
    ∫ z, (crudeTrialRun O (buildAppearsDS O) z).1 ∂(crudeTrialMeasure d) =
      kleeVolume O / totalBoxVol O := by
  classical
  let g1 (j : Fin n) (u : ℝ) : ℝ := if (binSearchPrefix O u).1 = j.1 then 1 else 0
  let g2 (j : Fin n) (w : Fin d → ℝ) : ℝ := if sampleInBox (O j) w ∉ afterSet O j then 1 else 0
  have hsum_eq : (fun z : CrudeTrialSpace d ↦ (crudeTrialRun O (buildAppearsDS O) z).1) =
      fun z ↦ ∑ j : Fin n, g1 j z.1 * g2 j z.2 := by
    funext z; rw [crudeTrialRun_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g1, g2]
    by_cases h : sampleInBox (O j) z.2 ∈ afterSet O j <;> simp [h]
  rw [hsum_eq]
  have hint_prod : ∀ j : Fin n,
      Integrable (fun z : CrudeTrialSpace d ↦ g1 j z.1 * g2 j z.2) (crudeTrialMeasure d) := by
    intro j
    have hg1 : Integrable (g1 j) (TauCeti.Probability.uniformMeasure 0 1) := by
      have hm : Measurable (g1 j) :=
        measurable_const.ite (measurableSet_binSearchPrefixAux_eq _ _ _ _ _) measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp [g1]; split_ifs <;> norm_num
    have hg2 : Integrable (g2 j)
        (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1) := by
      have hm : Measurable (g2 j) :=
        measurable_const.ite
          ((measurableSet_afterSet O j).compl.preimage (measurable_sampleInBox (O j)))
          measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp [g2]; split_ifs <;> norm_num
    exact hg1.mul_prod hg2
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod j]
  have hterm : ∀ j : Fin n,
      ∫ z, g1 j z.1 * g2 j z.2 ∂(crudeTrialMeasure d) =
        (volume (lastAppearanceSet O j)).toReal / totalBoxVol O := by
    intro j
    rw [crudeTrialMeasure, integral_prod_mul]
    have hg1_int : ∫ u, g1 j u ∂(TauCeti.Probability.uniformMeasure 0 1) =
        (O j).vol / totalBoxVol O := by
      let A : Set ℝ := {u | (binSearchPrefix O u).1 = j.1}
      have hA_meas : MeasurableSet A := measurableSet_binSearchPrefixAux_eq _ _ _ _ _
      have hg1_ind : g1 j = A.indicator 1 := by
        ext u; dsimp [g1, A]; by_cases h : (binSearchPrefix O u).1 = j.1 <;> simp [h]
      rw [hg1_ind, integral_indicator_one hA_meas, Measure.real,
        TauCeti.Probability.uniformMeasure_apply]
      have hinter : A ∩ Set.Ioc (0 : ℝ) 1 =
          Set.Ioc (prefixVol O j.1 / totalBoxVol O) (prefixVol O (j.1 + 1) / totalBoxVol O) := by
        ext u
        simp only [Set.mem_inter_iff, A, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hAu, hu⟩; exact (binSearchPrefix_eq_iff hn O hS hu j).mp hAu
        · intro hu
          have h0 : 0 ≤ prefixVol O j.1 / totalBoxVol O :=
            div_nonneg (prefixVol_nonneg O _) hS.le
          have h1 : prefixVol O (j.1 + 1) / totalBoxVol O ≤ 1 :=
            (div_le_one hS).mpr (prefixVol_le_total O _)
          have hu01 : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt h0 hu.1, hu.2.trans h1⟩
          exact ⟨(binSearchPrefix_eq_iff hn O hS hu01 j).mpr hu, hu01⟩
      rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
        ENNReal.toReal_ofReal (by
          rw [← sub_div, prefixVol_succ, add_sub_cancel_left]
          exact div_nonneg (O j).vol_nonneg hS.le),
        ← sub_div, prefixVol_succ, add_sub_cancel_left]
    rw [hg1_int]
    by_cases hprop : (O j).IsProper
    · have hvol_pos : 0 < (O j).vol := Box.vol_pos_iff.mpr hprop
      let ν : Measure (Fin d → ℝ) :=
        Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1
      have hset_meas : MeasurableSet ((sampleInBox (O j)) ⁻¹' (afterSet O j)ᶜ) :=
        (measurableSet_afterSet O j).compl.preimage (measurable_sampleInBox (O j))
      have hg2_ind : g2 j = ((sampleInBox (O j)) ⁻¹' (afterSet O j)ᶜ).indicator 1 := by
        ext w; dsimp [g2]; by_cases h : sampleInBox (O j) w ∉ afterSet O j <;> simp [h]
      have hg2_int : ∫ w, g2 j w ∂ν = (volume (lastAppearanceSet O j)).toReal / (O j).vol := by
        rw [hg2_ind, integral_indicator_one hset_meas, Measure.real,
          ← Measure.map_apply (measurable_sampleInBox (O j)) (measurableSet_afterSet O j).compl,
          map_sampleInBox_uniform hprop, _root_.smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurableSet_afterSet O j).compl]
        have hdiff : (afterSet O j)ᶜ ∩ (O j).toSet = lastAppearanceSet O j := by
          ext x; simp [lastAppearanceSet, afterSet, Set.sdiff_eq, and_comm]
        rw [hdiff, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hvol_pos.le,
          inv_mul_eq_div]
      rw [hg2_int]
      have hv_ne : (O j).vol ≠ 0 := hvol_pos.ne'
      field_simp
    · have hvol0 : (O j).vol = 0 :=
        le_antisymm (not_lt.mp (mt Box.vol_pos_iff.mp hprop)) (O j).vol_nonneg
      have hD0 : (volume (lastAppearanceSet O j)).toReal = 0 := by
        have hle : (volume (lastAppearanceSet O j)).toReal ≤ (O j).vol := by
          rw [Box.vol_eq_toReal]
          exact ENNReal.toReal_mono (O j).volume_toSet_lt_top.ne (measure_mono Set.sdiff_subset)
        exact le_antisymm (hle.trans_eq hvol0) ENNReal.toReal_nonneg
      rw [hvol0, hD0, zero_div, zero_mul]
  simp_rw [hterm, ← Finset.sum_div, sum_vol_lastAppearanceSet]

/-- First component of `algCrude O appDS ω`. -/
theorem algCrude_fst_eq {d n : ℕ} (O : Fin n → Box d) (appDS : AppearsDS d)
    (ω : CrudeSpace d n) :
    (algCrude O appDS ω).1 =
      if totalBoxVol O ≤ 0 then 0
      else ((∑ t : Fin (40 * n), (crudeTrialRun O appDS (ω t)).1) / (40 * n : ℝ)) *
        totalBoxVol O := by
  unfold algCrude; dsimp only; split_ifs <;> rfl

private theorem measurable_binSearchPrefixAux (f : ℕ → ℝ) (fuel lo hi : ℕ) :
    Measurable fun u : ℝ ↦ binSearchPrefixAux f u fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => exact measurable_const
  | succ f' ih =>
      unfold binSearchPrefixAux
      by_cases hle : hi ≤ lo
      · simp only [hle, ↓reduceIte]; exact measurable_const
      · simp only [hle, ↓reduceIte]
        exact Measurable.ite measurableSet_Iic
          ((Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (p.1, p.2 + 1))).comp
            (ih lo ((lo + hi) / 2)))
          ((Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (p.1, p.2 + 1))).comp
            (ih ((lo + hi) / 2 + 1) hi))

/-- Measurability of the step count `(algCrude O appDS ω_c).2`. -/
theorem measurable_algCrude_snd {d n : ℕ} (O : Fin n → Box d) (appDS : AppearsDS d) :
    Measurable fun ω_c : CrudeSpace d n ↦ (algCrude O appDS ω_c).2 := by
  unfold algCrude
  by_cases hS0 : totalBoxVol O ≤ 0
  · simp only [hS0, ↓reduceIte]; exact measurable_const
  · simp only [hS0, ↓reduceIte]
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
    have h1 : Measurable fun z : CrudeTrialSpace d ↦ (crudeTrialRun O appDS z).2 := by
      have heq : (fun z : CrudeTrialSpace d ↦ (crudeTrialRun O appDS z).2) =
          fun z ↦ (binSearchPrefix O z.1).2 + 1 +
            ∑ j : Fin n, if (binSearchPrefix O z.1).1 = j.1 then
              d + (appDS.query (sampleInBox (O j) z.2) (j.1 + 1)).2 else 0 := by
        funext z
        unfold crudeTrialRun
        dsimp only
        by_cases hlt : (binSearchPrefix O z.1).1 < n
        · simp only [hlt, ↓reduceDIte]
          let j0 : Fin n := ⟨(binSearchPrefix O z.1).1, hlt⟩
          rw [Finset.sum_eq_single j0]
          · simp only [j0, ↓reduceIte]; omega
          · intro j _ hne
            have hval : (binSearchPrefix O z.1).1 ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [hval]
          · simp
        · simp only [hlt, ↓reduceDIte]
          have h0 : (∑ j : Fin n, if (binSearchPrefix O z.1).1 = j.1 then
              d + (appDS.query (sampleInBox (O j) z.2) (j.1 + 1)).2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have : (binSearchPrefix O z.1).1 ≠ j.1 := by omega
            simp [this]
          omega
      rw [heq]
      have hbs : Measurable fun z : CrudeTrialSpace d ↦ binSearchPrefix O z.1 :=
        (measurable_binSearchPrefixAux _ _ _ _).comp measurable_fst
      refine (((Measurable.of_discrete (f := Prod.snd)).comp hbs).add measurable_const).add ?_
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hset : MeasurableSet {z : CrudeTrialSpace d | (binSearchPrefix O z.1).1 = j.1} :=
        ((Measurable.of_discrete (f := Prod.fst)).comp hbs) (MeasurableSet.singleton j.1)
      have hq : Measurable fun z : CrudeTrialSpace d ↦
          d + (appDS.query (sampleInBox (O j) z.2) (j.1 + 1)).2 :=
        measurable_const.add ((Measurable.of_discrete (f := Prod.snd)).comp
          ((appDS.measurable_query (j.1 + 1)).comp
            ((measurable_sampleInBox (O j)).comp measurable_snd)))
      exact hq.ite hset measurable_const
    exact h1.comp (measurable_pi_apply t)

/-- **Lemma 2 (`lem:crude`, Algorithm 1, `main-arxiv.tex:428-479`)**: Given the `appears` data
structure from Lemma 1, Algorithm 1 (`algCrude`) runs in `O_d(n log₂^{d+1}(n))` worst-case time,
is unbiased (`E[Ṽ] = V`), and outputs a `2`-approximation to `V = kleeVolume O` with probability
at least `0.9`. -/
theorem lem_crude (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (_hn : 2 ≤ n) (O : Fin n → Box d),
        let ds := buildAppearsDS O
        (∀ ω : CrudeSpace d n,
          ((algCrude O ds ω).2 : ℝ) ≤ C * n * (Real.logb 2 n) ^ (d + 1)) ∧
        (∫ ω, (algCrude O ds ω).1 ∂(crudeMeasure d n) = kleeVolume O) ∧
        ENNReal.ofReal (9 / 10) ≤
          crudeMeasure d n {ω | IsTwoApprox (kleeVolume O) (algCrude O ds ω).1} := by
  rcases lem_appears d with ⟨_, C_q, _, hCq_pos, happears⟩
  refine ⟨1 + 40 * (6 + d + C_q + 1), by positivity, ?_⟩
  intro n hn O
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; norm_num; exact_mod_cast hn
  have hpow1 : (1 : ℝ) ≤ (Real.logb 2 n) ^ (d + 1) := one_le_pow₀ hlog1
  have hds := happears n hn O
  refine ⟨?_, ?_, ?_⟩
  · -- Worst-case time bound `O_d(n log₂^{d+1} n)`.
    intro ω
    unfold algCrude
    dsimp only
    split_ifs with hS0
    · have hn_pos : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have hC2 : (2 : ℝ) ≤ 1 + 40 * (6 + (d : ℝ) + C_q + 1) := by linarith
      have hle : 2 * (n : ℝ) ≤
          (1 + 40 * (6 + (d : ℝ) + C_q + 1)) * (n : ℝ) * (Real.logb 2 n) ^ (d + 1) :=
        calc 2 * (n : ℝ) ≤ (1 + 40 * (6 + (d : ℝ) + C_q + 1)) * (n : ℝ) := by nlinarith
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow1
      push_cast; linarith
    · have htrial : ∀ z : CrudeTrialSpace d,
          ((crudeTrialRun O (buildAppearsDS O) z).2 : ℝ) ≤
            (6 + (d : ℝ) + C_q + 1) * (Real.logb 2 n) ^ (d + 1) := by
        intro z
        unfold crudeTrialRun
        dsimp only
        have hbs_nat : (binSearchPrefix O z.1).2 ≤ Nat.clog 2 (n + 1) + 1 :=
          binSearchPrefixAux_steps _ _ _ _ _
        have hbs_le : ((binSearchPrefix O z.1).2 : ℝ) ≤ 6 * Real.logb 2 n := by
          have hmono : Nat.clog 2 (n + 1) + 1 ≤ Nat.clog 2 (4 * n + 1) + 1 :=
            Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
          exact le_trans (by exact_mod_cast (hbs_nat.trans hmono))
            (clog_four_mul_add_one_le_six_logb hn)
        have hbs_pow : ((binSearchPrefix O z.1).2 : ℝ) ≤ 6 * (Real.logb 2 n) ^ (d + 1) := by
          have hlp : Real.logb 2 n ≤ (Real.logb 2 n) ^ (d + 1) := by
            calc Real.logb 2 n = (Real.logb 2 n) ^ 1 := (pow_one _).symm
              _ ≤ (Real.logb 2 n) ^ (d + 1) := pow_le_pow_right₀ hlog1 (by omega)
          linarith
        by_cases hlt : (binSearchPrefix O z.1).1 < n
        · simp only [hlt, ↓reduceDIte]
          have hq := (hds.2 (sampleInBox (O ⟨(binSearchPrefix O z.1).1, hlt⟩) z.2)
            ((binSearchPrefix O z.1).1 + 1)).2
          push_cast
          nlinarith
        · simp only [hlt, ↓reduceDIte]
          push_cast
          nlinarith
      have hsum : (∑ t : Fin (40 * n), ((crudeTrialRun O (buildAppearsDS O) (ω t)).2 : ℝ)) ≤
          40 * (n : ℝ) * ((6 + (d : ℝ) + C_q + 1) * (Real.logb 2 n) ^ (d + 1)) := by
        calc ∑ t : Fin (40 * n), ((crudeTrialRun O (buildAppearsDS O) (ω t)).2 : ℝ)
            ≤ ∑ _t : Fin (40 * n), ((6 + (d : ℝ) + C_q + 1) * (Real.logb 2 n) ^ (d + 1)) :=
              Finset.sum_le_sum fun t _ ↦ htrial (ω t)
          _ = (40 * n : ℝ) * ((6 + (d : ℝ) + C_q + 1) * (Real.logb 2 n) ^ (d + 1)) := by
              simp [Nat.cast_mul]
      push_cast
      nlinarith
  · -- Unbiasedness `E[Ṽ] = kleeVolume O`.
    by_cases hS0 : totalBoxVol O ≤ 0
    · have hV0 : kleeVolume O = 0 :=
        le_antisymm ((kleeVolume_le_totalBoxVol O).trans hS0) (kleeVolume_nonneg O)
      have heq0 : ∀ ω, (algCrude O (buildAppearsDS O) ω).1 = 0 := fun ω ↦ by
        simp [algCrude, hS0]
      simp [heq0, hV0]
    · have hSpos : 0 < totalBoxVol O := not_le.mp hS0
      have heq_f : (fun ω : CrudeSpace d n ↦ (algCrude O (buildAppearsDS O) ω).1) =
          fun ω ↦ ((∑ t : Fin (40 * n), (crudeTrialRun O (buildAppearsDS O) (ω t)).1) /
            (40 * n : ℝ)) * totalBoxVol O := by
        ext ω; simp [algCrude, hS0]
      rw [heq_f, integral_mul_const, integral_div]
      have hint1 : Integrable (fun z : CrudeTrialSpace d ↦ (crudeTrialRun O (buildAppearsDS O) z).1)
          (crudeTrialMeasure d) := (crudeTrialRun_memLp O).integrable one_le_two
      rw [crudeMeasure, integral_finsetSum Finset.univ fun t _ ↦
          integrable_comp_eval (μ := fun _ : Fin (40 * n) ↦ crudeTrialMeasure d) hint1]
      have heach : ∀ t : Fin (40 * n),
          ∫ ω, (crudeTrialRun O (buildAppearsDS O) (ω t)).1
            ∂(Measure.pi fun _ : Fin (40 * n) ↦ crudeTrialMeasure d) =
            kleeVolume O / totalBoxVol O := fun t ↦ by
        rw [integral_comp_eval (μ := fun _ : Fin (40 * n) ↦ crudeTrialMeasure d)
          (i := t) hint1.aestronglyMeasurable, integral_crudeTrialRun hn1 O hSpos]
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h40n : (40 * n : ℝ) ≠ 0 := by positivity
      have hSne : totalBoxVol O ≠ 0 := hSpos.ne'
      push_cast
      field_simp
  · -- Success probability `≥ 0.9`.
    by_cases hV0 : kleeVolume O = 0
    · have hS0 : totalBoxVol O ≤ 0 := by
        have := totalBoxVol_le_mul_kleeVolume O
        rw [hV0, mul_zero] at this
        exact this
      have hall : {ω : CrudeSpace d n | IsTwoApprox (kleeVolume O)
          (algCrude O (buildAppearsDS O) ω).1} = Set.univ := by
        ext ω
        simp [algCrude, hS0, hV0, isTwoApprox_iff]
      rw [hall, measure_univ]
      exact ENNReal.ofReal_le_one.mpr (by norm_num)
    · have hVpos : 0 < kleeVolume O := lt_of_le_of_ne (kleeVolume_nonneg O) (Ne.symm hV0)
      have hSpos : 0 < totalBoxVol O := lt_of_lt_of_le hVpos (kleeVolume_le_totalBoxVol O)
      have hSnotle : ¬ totalBoxVol O ≤ 0 := not_le.mpr hSpos
      let f : CrudeTrialSpace d → ℝ := fun z ↦ (crudeTrialRun O (buildAppearsDS O) z).1
      let p : ℝ := kleeVolume O / totalBoxVol O
      have hp_pos : 0 < p := div_pos hVpos hSpos
      have hmean : ∫ z, f z ∂(crudeTrialMeasure d) = p := integral_crudeTrialRun hn1 O hSpos
      have hmemLp : MemLp f 2 (crudeTrialMeasure d) := crudeTrialRun_memLp O
      have hvar_le : Var[f; crudeTrialMeasure d] ≤ p := by
        rw [variance_eq_sub hmemLp]
        have hsq : (fun z ↦ f z ^ 2) = f := by
          ext z
          rcases crudeTrialRun_zero_or_one O (buildAppearsDS O) z with h0 | h1
          · simp [f, h0]
          · simp [f, h1]
        have hsq_int : ∫ z, (f ^ 2) z ∂(crudeTrialMeasure d) = p := by
          simpa [Pi.pow_apply, hsq] using hmean
        rw [hsq_int, hmean]
        nlinarith
      have : Nonempty (Fin (40 * n)) := ⟨⟨0, by omega⟩⟩
      have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin (40 * n))
        hmemLp (t := p / 2) (by positivity)
      rw [hmean, Fintype.card_fin] at hcheb
      have hnp_ge : (1 : ℝ) ≤ (n : ℝ) * p := by
        have hle := totalBoxVol_le_mul_kleeVolume O
        dsimp only [p]
        rw [mul_div_assoc', one_le_div hSpos]
        exact hle
      have hbound_real : Var[f; crudeTrialMeasure d] / (((40 * n : ℕ) : ℝ) * (p / 2) ^ 2) ≤
          1 / 10 := by
        have hdenom_pos : 0 < ((40 * n : ℕ) : ℝ) * (p / 2) ^ 2 := by positivity
        have hdenom_eq : ((40 * n : ℕ) : ℝ) * (p / 2) ^ 2 = 10 * ((n : ℝ) * p) * p := by
          push_cast; ring
        rw [hdenom_eq, div_le_iff₀ (by positivity)]
        calc Var[f; crudeTrialMeasure d] ≤ p := hvar_le
          _ = 1 / 10 * (10 * 1 * p) := by ring
          _ ≤ 1 / 10 * (10 * ((n : ℝ) * p) * p) := by nlinarith
      let bad : Set (CrudeSpace d n) :=
        {ω | p / 2 ≤ |(∑ t : Fin (40 * n), f (ω t)) / ((40 * n : ℕ) : ℝ) - p|}
      have hbad_le : crudeMeasure d n bad ≤ ENNReal.ofReal (1 / 10) :=
        hcheb.trans (ENNReal.ofReal_le_ofReal hbound_real)
      have hsub : badᶜ ⊆ {ω | IsTwoApprox (kleeVolume O) (algCrude O (buildAppearsDS O) ω).1} := by
        intro ω hω
        have hlt : |(∑ t : Fin (40 * n), f (ω t)) / ((40 * n : ℕ) : ℝ) - p| < p / 2 :=
          not_le.mp hω
        rw [abs_lt] at hlt
        have heq : (algCrude O (buildAppearsDS O) ω).1 =
            ((∑ t : Fin (40 * n), f (ω t)) / ((40 * n : ℕ) : ℝ)) * totalBoxVol O := by
          simp only [algCrude, hSnotle, ↓reduceIte, f, Nat.cast_mul, Nat.cast_ofNat]
        change IsTwoApprox (kleeVolume O) (algCrude O (buildAppearsDS O) ω).1
        rw [isTwoApprox_iff, heq]
        have hpS : p * totalBoxVol O = kleeVolume O := div_mul_cancel₀ _ hSpos.ne'
        constructor
        · nlinarith
        · nlinarith
      have hbad_meas : MeasurableSet bad := by
        have hm : Measurable fun ω : CrudeSpace d n ↦
            |(∑ t : Fin (40 * n), f (ω t)) / ((40 * n : ℕ) : ℝ) - p| :=
          continuous_abs.measurable.comp
            (((Finset.measurable_sum Finset.univ fun t _ ↦
                (crudeTrialRun_measurable O).comp (measurable_pi_apply t)).div_const _).sub_const p)
        exact measurableSet_le measurable_const hm
      have hcompl : ENNReal.ofReal (9 / 10) ≤ crudeMeasure d n badᶜ := by
        rw [prob_compl_eq_one_sub hbad_meas]
        have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 10) = ENNReal.ofReal (9 / 10) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          norm_num
        rw [← h1]
        exact tsub_le_tsub_left hbad_le 1
      exact hcompl.trans (measure_mono hsub)

end Papers.arxiv_2410_00996
