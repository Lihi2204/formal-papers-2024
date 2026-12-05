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

public import Papers.arxiv_2410_00996.ClassOverlap
public import Papers.arxiv_2410_00996.CrudeApprox
public import TauCeti.Probability.PointProcess.Poisson.Finite

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Dyadic-Grid Class `p`-Sampling (Lemma 3)

This module formalizes the dyadic-grid class `p`-sampling algorithm (Lemma 3) of Bringmann,
Larsen, Nusser, Rotenberg, and Wang (*"Approximating Klee's Measure Problem and a Lower Bound for
Union Volume Estimation"*, `arXiv:2410.00996`, `main-arxiv.tex:504-533`).

## Main definitions

* `Papers.arxiv_2410_00996.gridCell`, `boxGridCells`, `activeCells`, `gridUnion`: the dyadic
  grid `𝒢_∞` of cell sizes `2^{L_k}` and active cells `𝒢` intersecting `U_t`
  (`main-arxiv.tex:512-516`).
* `Papers.arxiv_2410_00996.classSampleMeasure`, `classPSample`, and `classPSampleSteps`:
  rejection-based `p`-sampler for a single class union `U_t` using the `inClass` data structure.

## Main results

* `Papers.arxiv_2410_00996.lem_p_sample`: Lemma 3 (`main-arxiv.tex:506-509`), generating a
  `p`-sample of `U_t` in expected time `O_d(|C_t| log₂(max |C_t| 2) + p · Vol(U_t) · log₂^{d+1} n)`.
-/

public section

namespace Papers.arxiv_2410_00996

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ## Dyadic grid cells and `3^d` volume ratio (`main-arxiv.tex:511-530`) -/

/-- Half-open dyadic grid cell `∏_k [c_k · 2^{L_k}, (c_k + 1) · 2^{L_k})`
(`main-arxiv.tex:514`). -/
noncomputable def gridCell {d : ℕ} (L c : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k ↦ Set.Ico ((c k : ℝ) * (2 : ℝ) ^ (L k)) (((c k : ℝ) + 1) * (2 : ℝ) ^ (L k))

/-- Common volume `∏_k 2^{L_k}` of every dyadic grid cell of type `L`. -/
noncomputable def cellVol {d : ℕ} (L : Fin d → ℤ) : ℝ :=
  ∏ k : Fin d, (2 : ℝ) ^ (L k)

private theorem cellVol_pos {d : ℕ} (L : Fin d → ℤ) : 0 < cellVol L :=
  Finset.prod_pos fun k _ ↦ zpow_pos two_pos (L k)

private theorem measurableSet_gridCell {d : ℕ} (L c : Fin d → ℤ) :
    MeasurableSet (gridCell L c) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private theorem volume_gridCell {d : ℕ} (L c : Fin d → ℤ) :
    volume (gridCell L c) = ENNReal.ofReal (cellVol L) := by
  rw [gridCell, MeasureTheory.volume_pi_pi]
  have hcoord : ∀ k : Fin d,
      volume (Set.Ico ((c k : ℝ) * (2 : ℝ) ^ (L k)) (((c k : ℝ) + 1) * (2 : ℝ) ^ (L k))) =
        ENNReal.ofReal ((2 : ℝ) ^ (L k)) := by
    intro k
    rw [Real.volume_Ico]
    congr 1; ring
  simp_rw [hcoord, cellVol]
  exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (zpow_pos two_pos (L k)).le).symm

private theorem pairwise_disjoint_gridCell {d : ℕ} (L : Fin d → ℤ) :
    Pairwise (Function.onFun Disjoint (gridCell L)) := by
  intro c₁ c₂ hne
  refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
  ext k
  have h1 := hx1 k (Set.mem_univ k)
  have h2 := hx2 k (Set.mem_univ k)
  have hs : (0 : ℝ) < (2 : ℝ) ^ (L k) := zpow_pos two_pos (L k)
  have hlt1 : (c₁ k : ℝ) < (c₂ k : ℝ) + 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hlt2 : (c₂ k : ℝ) < (c₁ k : ℝ) + 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h1z : c₁ k < c₂ k + 1 := by exact_mod_cast hlt1
  have h2z : c₂ k < c₁ k + 1 := by exact_mod_cast hlt2
  omega

/-- Finite set of grid cell coordinates intersecting a box `B` of dyadic type `L`. -/
noncomputable def boxGridCells {d : ℕ} (L : Fin d → ℤ) (B : Box d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k : Fin d ↦
    Finset.Icc ⌊B.lower k / (2 : ℝ) ^ (L k)⌋ ⌊B.upper k / (2 : ℝ) ^ (L k)⌋

private theorem mem_boxGridCells_iff {d : ℕ} {L : Fin d → ℤ} {B : Box d}
    (hB : HasBoxType B L) (c : Fin d → ℤ) :
    c ∈ boxGridCells L B ↔ (gridCell L c ∩ B.toSet).Nonempty := by
  simp only [boxGridCells, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro hc
    have hcoord : ∀ k : Fin d,
        ∃ y : ℝ, ((c k : ℝ) * (2 : ℝ) ^ (L k) ≤ y ∧ y < ((c k : ℝ) + 1) * (2 : ℝ) ^ (L k)) ∧
          (B.lower k ≤ y ∧ y ≤ B.upper k) := by
      intro k
      have hs : (0 : ℝ) < (2 : ℝ) ^ (L k) := zpow_pos two_pos (L k)
      have hlo : B.lower k < ((c k : ℝ) + 1) * (2 : ℝ) ^ (L k) := by
        have h1 : B.lower k / (2 : ℝ) ^ (L k) < (c k : ℝ) + 1 :=
          lt_of_lt_of_le (Int.lt_floor_add_one _)
            (by exact_mod_cast Int.add_le_add_right (hc k).1 1)
        exact (div_lt_iff₀ hs).mp h1
      have hhi : (c k : ℝ) * (2 : ℝ) ^ (L k) ≤ B.upper k := by
        have h1 : (c k : ℝ) ≤ B.upper k / (2 : ℝ) ^ (L k) :=
          le_trans (by exact_mod_cast (hc k).2) (Int.floor_le _)
        exact (le_div_iff₀ hs).mp h1
      refine ⟨max (B.lower k) ((c k : ℝ) * (2 : ℝ) ^ (L k)), ⟨le_max_right _ _, ?_⟩,
        ⟨le_max_left _ _, ?_⟩⟩
      · exact max_lt hlo (by nlinarith)
      · exact max_le (hB.isProper.lt k).le hhi
    choose x hx using hcoord
    refine ⟨x, fun k _ ↦ (hx k).1, Box.mem_toSet_iff.mpr fun k ↦ (hx k).2⟩
  · rintro ⟨x, hxG, hxB⟩ k
    have h1 := hxG k (Set.mem_univ k)
    have h2 := Box.mem_toSet_iff.mp hxB k
    have hs : (0 : ℝ) < (2 : ℝ) ^ (L k) := zpow_pos two_pos (L k)
    constructor
    · have hlt : B.lower k / (2 : ℝ) ^ (L k) < (c k : ℝ) + 1 :=
        (div_lt_iff₀ hs).mpr (lt_of_le_of_lt h2.1 h1.2)
      have hltZ : ⌊B.lower k / (2 : ℝ) ^ (L k)⌋ < c k + 1 :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      omega
    · have hle : (c k : ℝ) ≤ B.upper k / (2 : ℝ) ^ (L k) :=
        (le_div_iff₀ hs).mpr (h1.1.trans h2.2)
      exact Int.le_floor.mpr hle

private theorem card_boxGridCells_le {d : ℕ} {L : Fin d → ℤ} {B : Box d} (hB : HasBoxType B L) :
    (boxGridCells L B).card ≤ 3 ^ d := by
  rw [boxGridCells, Fintype.card_piFinset]
  calc ∏ k : Fin d, (Finset.Icc ⌊B.lower k / (2 : ℝ) ^ (L k)⌋
          ⌊B.upper k / (2 : ℝ) ^ (L k)⌋).card
      ≤ ∏ _k : Fin d, 3 := by
        refine Finset.prod_le_prod fun k _ ↦ ?_
        have hs : (0 : ℝ) < (2 : ℝ) ^ (L k) := zpow_pos two_pos (L k)
        have hlen : B.upper k - B.lower k < 2 * (2 : ℝ) ^ (L k) := by
          have h := hB.upper_lt k
          rw [Box.sideLength_eq_sub, zpow_add_one₀ two_ne_zero] at h
          linarith
        have hdiv : B.upper k / (2 : ℝ) ^ (L k) < B.lower k / (2 : ℝ) ^ (L k) + 2 := by
          rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hs]; linarith
        have hfl : B.lower k / (2 : ℝ) ^ (L k) < (⌊B.lower k / (2 : ℝ) ^ (L k)⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have hltZ : ⌊B.upper k / (2 : ℝ) ^ (L k)⌋ < ⌊B.lower k / (2 : ℝ) ^ (L k)⌋ + 3 :=
          Int.floor_lt.mpr (by push_cast; linarith)
        rw [Int.card_Icc]
        omega
    _ = 3 ^ d := by simp

private theorem boxGridCells_nonempty {d : ℕ} {L : Fin d → ℤ} {B : Box d} (hB : HasBoxType B L) :
    (boxGridCells L B).Nonempty := by
  refine ⟨fun k ↦ ⌊B.lower k / (2 : ℝ) ^ (L k)⌋, ?_⟩
  simp only [boxGridCells, Fintype.mem_piFinset, Finset.mem_Icc]
  intro k
  have hs : (0 : ℝ) < (2 : ℝ) ^ (L k) := zpow_pos two_pos (L k)
  exact ⟨le_rfl, Int.floor_mono (div_le_div_of_nonneg_right (hB.isProper.lt k).le hs.le)⟩

/-- Active dyadic grid cells `𝒢` intersecting class union `U_t` (`main-arxiv.tex:516`). -/
noncomputable def activeCells {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) : Finset (Fin d → ℤ) :=
  (P.classes t).biUnion fun i ↦ boxGridCells (P.classType t) (O i)

/-- Union `U = ⋃_{G ∈ 𝒢} G` of active dyadic grid cells for class `t` (`main-arxiv.tex:516`). -/
noncomputable def gridUnion {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) : Set (Fin d → ℝ) :=
  ⋃ c ∈ activeCells P t, gridCell (P.classType t) c

private theorem activeCells_nonempty {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    (activeCells P t).Nonempty := by
  rcases P.classes_nonempty t with ⟨i, hi⟩
  rcases boxGridCells_nonempty (P.hasBoxType_of_mem hi) with ⟨c, hc⟩
  exact ⟨c, Finset.mem_biUnion.mpr ⟨i, hi, hc⟩⟩

/-- Cardinality bound `|𝒢| ≤ 3^d · |C_t|` (`main-arxiv.tex:529`). -/
theorem card_activeCells_le {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    (activeCells P t).card ≤ 3 ^ d * (P.classes t).card := by
  calc (activeCells P t).card
      ≤ ∑ i ∈ P.classes t, (boxGridCells (P.classType t) (O i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ P.classes t, 3 ^ d :=
        Finset.sum_le_sum fun i hi ↦ card_boxGridCells_le (P.hasBoxType_of_mem hi)
    _ = 3 ^ d * (P.classes t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every class union `U_t` is contained in its active grid union `gridUnion P t`. -/
theorem classUnion_subset_gridUnion {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    P.classUnion t ⊆ gridUnion P t := by
  intro x hx
  rcases (P.mem_classUnion_iff t).mp hx with ⟨i, hi, hxi⟩
  let L := P.classType t
  let c : Fin d → ℤ := fun k ↦ ⌊x k / (2 : ℝ) ^ (L k)⌋
  have hxG : x ∈ gridCell L c := by
    intro k _
    have hs : (0 : ℝ) < (2 : ℝ) ^ (L k) := zpow_pos two_pos (L k)
    refine ⟨(le_div_iff₀ hs).mp (Int.floor_le _), (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)⟩
  have hc_mem : c ∈ boxGridCells L (O i) :=
    (mem_boxGridCells_iff (P.hasBoxType_of_mem hi) c).mpr ⟨x, hxG, hxi⟩
  exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_biUnion.mpr ⟨i, hi, hc_mem⟩, hxG⟩

private theorem measurableSet_gridUnion {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    MeasurableSet (gridUnion P t) :=
  MeasurableSet.biUnion (activeCells P t).countable_toSet fun c _ ↦
    measurableSet_gridCell (P.classType t) c

private theorem volume_gridUnion {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    volume (gridUnion P t) =
      ((activeCells P t).card : ℝ≥0∞) * ENNReal.ofReal (cellVol (P.classType t)) := by
  rw [gridUnion, measure_biUnion_finset
    (fun c₁ _ c₂ _ hne ↦ pairwise_disjoint_gridCell (P.classType t) hne)
    (fun c _ ↦ measurableSet_gridCell (P.classType t) c)]
  simp_rw [volume_gridCell, Finset.sum_const, nsmul_eq_mul]

private theorem volume_gridUnion_lt_top {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    volume (gridUnion P t) < ∞ := by
  rw [volume_gridUnion]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top

/-- Volume ratio `Vol(U) ≤ 3^d · Vol(U_t)` (`main-arxiv.tex:529`), proved via `3^d`-coloring of
active cells and unit-scale open sub-boxes inside each intersecting box of class `C_t`. -/
theorem volume_gridUnion_le {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    (volume (gridUnion P t)).toReal ≤ (3 : ℝ) ^ d * P.classVol t := by
  let L := P.classType t
  have hcell_pos : 0 < cellVol L := cellVol_pos L
  have hvolU : (volume (gridUnion P t)).toReal = ((activeCells P t).card : ℝ) * cellVol L := by
    rw [volume_gridUnion, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hcell_pos.le]
  -- For every active cell `c ∈ 𝒢`, choose an intersecting box `B_c ∈ C_t` and an open sub-box
  -- `J_c ⊆ B_c ∩ ∏_k ((c_k - 1) 2^{L_k}, (c_k + 2) 2^{L_k})` of volume `cellVol L`.
  have hex : ∀ c : Fin d → ℤ, c ∈ activeCells P t →
      ∃ J : Set (Fin d → ℝ), MeasurableSet J ∧ J ⊆ P.classUnion t ∧
        volume J = ENNReal.ofReal (cellVol L) ∧
        J ⊆ Set.univ.pi fun k ↦
          Set.Ioo (((c k : ℝ) - 1) * (2 : ℝ) ^ (L k)) (((c k : ℝ) + 2) * (2 : ℝ) ^ (L k)) := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨i, hi, hic⟩
    have hBi : HasBoxType (O i) L := P.hasBoxType_of_mem hi
    rcases (mem_boxGridCells_iff hBi c).mp hic with ⟨x, hxG, hxB⟩
    let s : Fin d → ℝ := fun k ↦ (2 : ℝ) ^ (L k)
    let lo : Fin d → ℝ := fun k ↦ max ((O i).lower k) (min ((c k : ℝ) * s k) ((O i).upper k - s k))
    let J : Set (Fin d → ℝ) := Set.univ.pi fun k ↦ Set.Ioo (lo k) (lo k + s k)
    refine ⟨J, MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo, ?_, ?_, ?_⟩
    · intro y hy
      refine (P.mem_classUnion_iff t).mpr ⟨i, hi, Box.mem_toSet_iff.mpr fun k ↦ ?_⟩
      have hyk := hy k (Set.mem_univ k)
      have hlen : s k ≤ (O i).upper k - (O i).lower k := by
        simpa only [Box.sideLength_eq_sub] using hBi.lower_le k
      have hlo_ge : (O i).lower k ≤ lo k := le_max_left _ _
      have hlo_le : lo k + s k ≤ (O i).upper k := by
        have h1 : (O i).lower k + s k ≤ (O i).upper k := by linarith
        have h2 : min ((c k : ℝ) * s k) ((O i).upper k - s k) + s k ≤ (O i).upper k := by
          have := min_le_right ((c k : ℝ) * s k) ((O i).upper k - s k)
          linarith
        exact add_le_of_le_sub_right (max_le (by linarith) (by linarith))
      exact ⟨hlo_ge.trans hyk.1.le, hyk.2.le.trans hlo_le⟩
    · rw [MeasureTheory.volume_pi_pi]
      have hc_vol : ∀ k : Fin d, volume (Set.Ioo (lo k) (lo k + s k)) = ENNReal.ofReal (s k) := by
        intro k; rw [Real.volume_Ioo, add_sub_cancel_left]
      simp_rw [hc_vol, cellVol]
      exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (zpow_pos two_pos (L k)).le).symm
    · intro y hy k _
      have hyk := hy k (Set.mem_univ k)
      have hxGk := hxG k (Set.mem_univ k)
      have hxBk := Box.mem_toSet_iff.mp hxB k
      have hsk : 0 < s k := zpow_pos two_pos (L k)
      have hlow_bound : ((c k : ℝ) - 1) * s k ≤ lo k := by
        refine le_trans ?_ (le_max_right _ _)
        refine le_min (by nlinarith) ?_
        have hcu : (c k : ℝ) * s k ≤ (O i).upper k := hxGk.1.trans hxBk.2
        linarith
      have hhigh_bound : lo k + s k ≤ ((c k : ℝ) + 2) * s k := by
        have hbl : (O i).lower k < ((c k : ℝ) + 1) * s k := lt_of_le_of_lt hxBk.1 hxGk.2
        have hmin : min ((c k : ℝ) * s k) ((O i).upper k - s k) ≤ (c k : ℝ) * s k :=
          min_le_left _ _
        have hlo_ub : lo k ≤ ((c k : ℝ) + 1) * s k := max_le hbl.le (by nlinarith)
        linarith
      exact ⟨lt_of_le_of_lt hlow_bound hyk.1, lt_of_lt_of_le hyk.2 hhigh_bound⟩
  classical
  let J : (Fin d → ℤ) → Set (Fin d → ℝ) := fun c ↦
    if hc : c ∈ activeCells P t then (hex c hc).choose else ∅
  let color (c : Fin d → ℤ) : Fin d → Fin 3 := fun k ↦ ⟨(c k % 3).toNat, by omega⟩
  have hcol_bound : ∀ r : Fin d → Fin 3,
      (((activeCells P t).filter fun c ↦ color c = r).card : ℝ) * cellVol L ≤ P.classVol t := by
    intro r
    let S := (activeCells P t).filter fun c ↦ color c = r
    have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint J := by
      intro c₁ hc₁ c₂ hc₂ hne
      have h1 := Finset.mem_filter.mp hc₁
      have h2 := Finset.mem_filter.mp hc₂
      have hsp1 := (hex c₁ h1.1).choose_spec
      have hsp2 := (hex c₂ h2.1).choose_spec
      have hdiff_k : ∃ k : Fin d, c₁ k ≠ c₂ k := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hdiff_k with ⟨k, hk⟩
      have hmod : c₁ k % 3 = c₂ k % 3 := by
        have hcr : (color c₁ k).1 = (color c₂ k).1 :=
          congrArg (fun f ↦ (f k).1) (h1.2.trans h2.2.symm)
        dsimp only [color] at hcr
        omega
      have hgap : c₁ k + 3 ≤ c₂ k ∨ c₂ k + 3 ≤ c₁ k := by omega
      refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      have hy1' : y ∈ (hex c₁ h1.1).choose := by simpa only [J, h1.1, ↓reduceDIte] using hy1
      have hy2' : y ∈ (hex c₂ h2.1).choose := by simpa only [J, h2.1, ↓reduceDIte] using hy2
      have hk1 := hsp1.2.2.2 hy1' k (Set.mem_univ k)
      have hk2 := hsp2.2.2.2 hy2' k (Set.mem_univ k)
      dsimp only at hk1 hk2
      have hs : (0 : ℝ) < (2 : ℝ) ^ (L k) := zpow_pos two_pos (L k)
      rcases hgap with hle | hle
      · have hleR : (c₁ k : ℝ) + 2 ≤ (c₂ k : ℝ) - 1 := by
          exact_mod_cast (show c₁ k + 2 ≤ c₂ k - 1 by omega)
        nlinarith [hk1.1, hk1.2, hk2.1, hk2.2]
      · have hleR : (c₂ k : ℝ) + 2 ≤ (c₁ k : ℝ) - 1 := by
          exact_mod_cast (show c₂ k + 2 ≤ c₁ k - 1 by omega)
        nlinarith [hk1.1, hk1.2, hk2.1, hk2.2]
    have hsub : (⋃ c ∈ S, J c) ⊆ P.classUnion t := by
      refine Set.iUnion₂_subset fun c hc ↦ ?_
      have hcA : c ∈ activeCells P t := (Finset.mem_filter.mp hc).1
      simpa only [J, hcA, ↓reduceDIte] using (hex c hcA).choose_spec.2.1
    have hmeas : ∀ c ∈ S, MeasurableSet (J c) := fun c hc ↦ by
      have hcA : c ∈ activeCells P t := (Finset.mem_filter.mp hc).1
      simpa only [J, hcA, ↓reduceDIte] using (hex c hcA).choose_spec.1
    have hvol_eq : volume (⋃ c ∈ S, J c) = (S.card : ℝ≥0∞) * ENNReal.ofReal (cellVol L) := by
      rw [measure_biUnion_finset hdisj hmeas]
      have hterm : ∀ c ∈ S, volume (J c) = ENNReal.ofReal (cellVol L) := fun c hc ↦ by
        have hcA : c ∈ activeCells P t := (Finset.mem_filter.mp hc).1
        simpa only [J, hcA, ↓reduceDIte] using (hex c hcA).choose_spec.2.2.1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hle_enn : (S.card : ℝ≥0∞) * ENNReal.ofReal (cellVol L) ≤ volume (P.classUnion t) :=
      hvol_eq ▸ measure_mono hsub
    have hle_real := ENNReal.toReal_mono (P.volume_classUnion_lt_top t).ne hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hcell_pos.le,
      ← P.classVol_eq_toReal t] at hle_real
    exact hle_real
  have hpart : (activeCells P t).card =
      ∑ r : Fin d → Fin 3, ((activeCells P t).filter fun c ↦ color c = r).card :=
    Finset.card_eq_sum_card_fiberwise (fun c _ ↦ Finset.mem_univ (color c))
  rw [hvolU, hpart, Nat.cast_sum, Finset.sum_mul]
  calc ∑ r : Fin d → Fin 3,
          (((activeCells P t).filter fun c ↦ color c = r).card : ℝ) * cellVol L
      ≤ ∑ _r : Fin d → Fin 3, P.classVol t := Finset.sum_le_sum fun r _ ↦ hcol_bound r
    _ = (3 : ℝ) ^ d * P.classVol t := by simp

/-! ## Lemma 3: `p`-sampling from a class (`main-arxiv.tex:506-533`) -/

/-- Uniform point in grid cell `c` of type `L` from `w ∈ (0, 1]^d`. -/
noncomputable def cellPoint {d : ℕ} (L c : Fin d → ℤ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ ((c k : ℝ) + w k) * (2 : ℝ) ^ (L k)

private theorem measurable_cellPoint {d : ℕ} (L : Fin d → ℤ) :
    Measurable fun p : (Fin d → ℤ) × (Fin d → ℝ) ↦ cellPoint L p.1 p.2 := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  unfold cellPoint
  have h1 : Measurable fun p : (Fin d → ℤ) × (Fin d → ℝ) ↦ (p.1 k : ℝ) :=
    (Measurable.of_discrete (f := fun c : Fin d → ℤ ↦ (c k : ℝ))).comp measurable_fst
  have h2 : Measurable fun p : (Fin d → ℤ) × (Fin d → ℝ) ↦ p.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  exact (h1.add h2).mul measurable_const

private theorem volume_singleton_pi_zero {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) :
    volume ({y} : Set (Fin d → ℝ)) = 0 := by
  have heq : ({y} : Set (Fin d → ℝ)) = Set.Icc y y := Set.Icc_self y |>.symm
  rw [heq, Real.volume_Icc_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by simp)

/-- Uniform probability measure over a nonempty active grid union `U = gridUnion P t`
implemented by picking a uniform active cell `c ∈ 𝒢` and a uniform point in `gridCell L c`
(`main-arxiv.tex:520`). -/
noncomputable def gridUniformMeasure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) : Measure (Fin d → ℝ) :=
  (volume (gridUnion P t))⁻¹ • volume.restrict (gridUnion P t)

private theorem volume_gridUnion_pos {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    0 < volume (gridUnion P t) := by
  rw [volume_gridUnion]
  have hcard : 0 < (activeCells P t).card := (activeCells_nonempty P t).card_pos
  exact ENNReal.mul_pos (Nat.cast_pos.mpr hcard).ne'
    (ENNReal.ofReal_pos.mpr (cellVol_pos (P.classType t))).ne'

private instance instIsProbabilityMeasure_gridUniformMeasure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    IsProbabilityMeasure (gridUniformMeasure P t) := by
  refine ⟨?_⟩
  rw [gridUniformMeasure, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (volume_gridUnion_pos P t).ne' (volume_gridUnion_lt_top P t).ne]

/-- Probability measure on cell-and-offset draws `(c, w)` implementing Step 2 of Lemma 3
(`main-arxiv.tex:520`): uniform `c ∈ activeCells P t` times uniform `w ∈ (0, 1]^d`. -/
noncomputable def cellDrawMeasure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    Measure ((Fin d → ℤ) × (Fin d → ℝ)) :=
  let μC : Measure (Fin d → ℤ) :=
    ((activeCells P t).card : ℝ≥0∞)⁻¹ • ∑ c ∈ activeCells P t, Measure.dirac c
  μC.prod (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1)

private instance instIsProbabilityMeasure_cellDrawMeasure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    IsProbabilityMeasure (cellDrawMeasure P t) := by
  have hμC : IsProbabilityMeasure
      (((activeCells P t).card : ℝ≥0∞)⁻¹ • ∑ c ∈ activeCells P t, Measure.dirac c) := by
    refine ⟨?_⟩
    rw [_root_.smul_apply, smul_eq_mul]
    have hsum : (∑ c ∈ activeCells P t, Measure.dirac c) Set.univ =
        ((activeCells P t).card : ℝ≥0∞) := by
      induction (activeCells P t) using Finset.induction_on with
      | empty => simp
      | insert c s hc ih =>
          rw [Finset.sum_insert hc, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
            Set.indicator_univ, Pi.one_apply, ih, Finset.card_insert_of_notMem hc, Nat.cast_add,
            Nat.cast_one, add_comm]
    rw [hsum]
    have hpos : 0 < (activeCells P t).card := (activeCells_nonempty P t).card_pos
    exact ENNReal.inv_mul_cancel (Nat.cast_pos.mpr hpos).ne' (ENNReal.natCast_ne_top _)
  unfold cellDrawMeasure
  infer_instance

private theorem map_cellDrawMeasure_eq_gridUniform {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    (cellDrawMeasure P t).map (fun p ↦ cellPoint (P.classType t) p.1 p.2) =
      gridUniformMeasure P t := by
  let L := P.classType t
  have hmeas := measurable_cellPoint L
  ext A hA
  rw [Measure.map_apply hmeas hA, cellDrawMeasure, Measure.prod_apply (hmeas hA)]
  have hsum_dirac : ∀ (g : (Fin d → ℤ) → ℝ≥0∞),
      ∫⁻ c, g c ∂(((activeCells P t).card : ℝ≥0∞)⁻¹ •
        ∑ c ∈ activeCells P t, Measure.dirac c) =
      ((activeCells P t).card : ℝ≥0∞)⁻¹ * ∑ c ∈ activeCells P t, g c := by
    intro g
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    clear hmeas
    induction (activeCells P t) using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
        rw [Finset.sum_insert hc, lintegral_add_measure, lintegral_dirac' c Measurable.of_discrete,
          Finset.sum_insert hc, ih]
  rw [hsum_dirac]
  have hcell_eval : ∀ c : Fin d → ℤ,
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1)
        (Prod.mk c ⁻¹' ((fun p ↦ cellPoint L p.1 p.2) ⁻¹' A)) =
      (ENNReal.ofReal (cellVol L))⁻¹ * volume (A ∩ gridCell L c) := by
    intro c
    let B : Box d :=
      ⟨fun k ↦ (c k : ℝ) * (2 : ℝ) ^ (L k), fun k ↦ ((c k : ℝ) + 1) * (2 : ℝ) ^ (L k)⟩
    have hBp : B.IsProper := Box.isProper_iff.mpr fun k ↦ by
      have hs : (0 : ℝ) < (2 : ℝ) ^ (L k) := zpow_pos two_pos (L k)
      dsimp only [B]; nlinarith
    have hBvol : B.vol = cellVol L := by
      rw [Box.vol_eq_prod_of_le hBp.le, cellVol]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Box.sideLength_eq_sub]; dsimp only [B]; ring
    have hfun : (fun w ↦ cellPoint L c w) = sampleInBox B := by
      ext w k; simp only [cellPoint, sampleInBox_apply, Box.sideLength_eq_sub, B]; ring
    have hpre : Prod.mk c ⁻¹' ((fun p ↦ cellPoint L p.1 p.2) ⁻¹' A) =
        (sampleInBox B) ⁻¹' A := by
      ext w; simp [← hfun]
    rw [hpre, ← Measure.map_apply (measurable_sampleInBox B) hA, map_sampleInBox_uniform hBp,
      hBvol, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    congr 1
    -- `B.toSet` and `gridCell L c` differ only on upper boundary hyperplanes of volume 0.
    have hsub : gridCell L c ⊆ B.toSet := fun x hx ↦
      Box.mem_toSet_iff.mpr fun k ↦ ⟨(hx k (Set.mem_univ k)).1, (hx k (Set.mem_univ k)).2.le⟩
    have hvol_eq : volume (B.toSet \ gridCell L c) = 0 := by
      have hfin : volume (gridCell L c) ≠ ∞ := by rw [volume_gridCell]; exact ENNReal.ofReal_ne_top
      rw [measure_sdiff hsub (measurableSet_gridCell L c).nullMeasurableSet hfin,
        Box.volume_toSet, volume_gridCell, cellVol]
      have hside : ∀ k : Fin d, ENNReal.ofReal (B.sideLength k) =
          ENNReal.ofReal ((2 : ℝ) ^ (L k)) := fun k ↦ by
        congr 1; rw [Box.sideLength_eq_sub]; dsimp only [B]; ring
      simp_rw [hside, ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (zpow_pos two_pos (L k)).le]
      exact tsub_self _
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right A hsub))
    have hcov : A ∩ B.toSet ⊆ (A ∩ gridCell L c) ∪ (B.toSet \ gridCell L c) := by
      intro x ⟨h1, h2⟩
      by_cases hG : x ∈ gridCell L c
      · exact Or.inl ⟨h1, hG⟩
      · exact Or.inr ⟨h2, hG⟩
    calc volume (A ∩ B.toSet)
        ≤ volume ((A ∩ gridCell L c) ∪ (B.toSet \ gridCell L c)) := measure_mono hcov
      _ ≤ volume (A ∩ gridCell L c) + volume (B.toSet \ gridCell L c) := measure_union_le _ _
      _ = volume (A ∩ gridCell L c) := by rw [hvol_eq, add_zero]
  simp_rw [hcell_eval, ← Finset.mul_sum]
  rw [← measure_biUnion_finset
      (fun c₁ _ c₂ _ hne ↦ (pairwise_disjoint_gridCell L hne).mono
        Set.inter_subset_right Set.inter_subset_right)
      (fun c _ ↦ hA.inter (measurableSet_gridCell L c)),
    ← Set.inter_iUnion₂]
  rw [gridUniformMeasure, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
    volume_gridUnion, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
  rfl

/-- Sample space for Lemma 3 (`lem:p-sample`, `main-arxiv.tex:518-525`): Poisson count `K` paired
with an infinite i.i.d. sequence of `(cell, offset)` draws. -/
abbrev ClassSampleSpace (d : ℕ) : Type :=
  ℕ × (ℕ → (Fin d → ℤ) × (Fin d → ℝ))

/-- Product probability measure `Pois(p · Vol(U)) × (cellDrawMeasure P t)^ℕ` for Lemma 3. -/
noncomputable def classSampleMeasure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) (p : ℝ≥0) :
    Measure (ClassSampleSpace d) :=
  (poissonMeasure (p * (volume (gridUnion P t)).toNNReal)).prod
    (Measure.infinitePi fun _ : ℕ ↦ cellDrawMeasure P t)

instance instIsProbabilityMeasure_classSampleMeasure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) (p : ℝ≥0) :
    IsProbabilityMeasure (classSampleMeasure P t p) := by
  unfold classSampleMeasure; infer_instance

private noncomputable def rawClassSamplePt {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses)
    (q : (Fin d → ℤ) × (Fin d → ℝ)) : Fin d → ℝ :=
  let pt := cellPoint (P.classType t) q.1 q.2
  @ite _ (pt ∈ gridUnion P t) (Classical.propDecidable _) pt
    (fun k ↦ ((activeCells_nonempty P t).choose k : ℝ) * (2 : ℝ) ^ (P.classType t k))

/-- Raw `p`-sample `S ⊆ gridUnion P t` generated before `inClass` filtering
(`main-arxiv.tex:518-521`). -/
noncomputable def rawClassSample {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses)
    (ω : ClassSampleSpace d) : Finset (Fin d → ℝ) :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  (Finset.range ω.1).image fun i ↦ rawClassSamplePt P t (ω.2 i)

/-- Filtered `p`-sample `S ∩ U_t` computed by querying `InClassDS` on every point of `S`
(`main-arxiv.tex:523-525`). -/
noncomputable def classPSample {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (ds : InClassDS d) (t : Fin P.numClasses)
    (ω : ClassSampleSpace d) : Finset (Fin d → ℝ) :=
  (rawClassSample P t ω).filter fun x ↦ (ds.query x t.1).1 = true

/-- Step count of Lemma 3 (`main-arxiv.tex:532`): constructing the active grid cells `𝒢` in
`O(|𝒢| log |𝒢|)` steps plus `1 + d + inClass_query_steps` per point drawn in `S`. -/
noncomputable def classPSampleSteps {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (ds : InClassDS d) (t : Fin P.numClasses)
    (ω : ClassSampleSpace d) : ℕ :=
  let g := (activeCells P t).card
  let buildGrid := g * (Nat.clog 2 (g + 1) + 1) + 1
  let queryLoop := ∑ i ∈ Finset.range ω.1,
    (1 + d + (ds.query (cellPoint (P.classType t) (ω.2 i).1 (ω.2 i).2) t.1).2)
  buildGrid + queryLoop

private theorem isPSample_rawClassSample {d n : ℕ} (hd : 1 ≤ d) {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) (p : ℝ≥0) :
    IsPSample (classSampleMeasure P t p) (gridUnion P t) p (rawClassSample P t) := by
  classical
  let L := P.classType t
  let U := gridUnion P t
  let r : ℝ≥0 := p * (volume U).toNNReal
  let fPt : (Fin d → ℤ) × (Fin d → ℝ) → (Fin d → ℝ) := fun q ↦ cellPoint L q.1 q.2
  let fClean : (Fin d → ℤ) × (Fin d → ℝ) → (Fin d → ℝ) := rawClassSamplePt P t
  have hfPt_meas : Measurable fPt := measurable_cellPoint L
  have hU_meas : MeasurableSet U := measurableSet_gridUnion P t
  have hfClean_meas : Measurable fClean := by
    have heq : fClean = fun q ↦ if fPt q ∈ U then fPt q else
        fun k ↦ ((activeCells_nonempty P t).choose k : ℝ) * (2 : ℝ) ^ (L k) := by
      funext q; unfold fClean rawClassSamplePt; rfl
    rw [heq]
    exact hfPt_meas.ite (hU_meas.preimage hfPt_meas) measurable_const
  have hfallback_mem :
      (fun k ↦ ((activeCells_nonempty P t).choose k : ℝ) * (2 : ℝ) ^ (L k)) ∈ U := by
    refine Set.mem_iUnion₂.mpr ⟨(activeCells_nonempty P t).choose,
      (activeCells_nonempty P t).choose_spec, fun k _ ↦ ?_⟩
    have hs : (0 : ℝ) < (2 : ℝ) ^ (L k) := zpow_pos two_pos (L k)
    exact ⟨le_rfl, by nlinarith⟩
  refine ⟨fun ω x hx ↦ ?_, ?_⟩
  · unfold rawClassSample at hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    unfold rawClassSamplePt
    dsimp only
    split_ifs with hmem
    · exact hmem
    · exact hfallback_mem
  · -- First show the Dirac multiset sum `N ω = ∑ i ∈ range ω.1, δ_{fPt (ω.2 i)}` is Poisson
    -- with intensity `(p : ℝ≥0∞) • volume.restrict U`.
    let N : ClassSampleSpace d → Measure (Fin d → ℝ) :=
      fun ω ↦ ∑ i ∈ Finset.range ω.1, Measure.dirac (fPt (ω.2 i))
    have hN_meas : Measurable N := by
      refine measurable_from_prod_countable_right fun k ↦ ?_
      exact Finset.measurable_sum (Finset.range k) fun i _ ↦
        Measure.measurable_dirac.comp (hfPt_meas.comp (measurable_pi_apply i))
    have hmap_law : (classSampleMeasure P t p).map N =
        TauCeti.Probability.finitePoissonLaw r (gridUniformMeasure P t) := by
      rw [TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi,
        ← map_cellDrawMeasure_eq_gridUniform P t,
        ← Measure.infinitePi_map_pi (fun _ : ℕ ↦ cellDrawMeasure P t) (fun _ ↦ hfPt_meas),
        classSampleMeasure]
      have hprod := Measure.map_prod_map (poissonMeasure r)
        (Measure.infinitePi fun _ : ℕ ↦ cellDrawMeasure P t)
        measurable_id (Measurable.of_eval fun i ↦ hfPt_meas.comp (measurable_pi_apply i))
      simp only [Measure.map_id, Function.comp_def] at hprod
      rw [hprod, Measure.map_map
        (measurable_from_prod_countable_right fun k ↦
          Finset.measurable_sum (Finset.range k) fun i _ ↦
            Measure.measurable_dirac.comp (measurable_pi_apply i))
        (by fun_prop)]
      rfl
    have hN_pois : TauCeti.Probability.IsPoissonRandomMeasure (classSampleMeasure P t p) N
        ((p : ℝ≥0∞) • volume.restrict U) := by
      have hint_eq : ((r : ℝ≥0∞) • gridUniformMeasure P t) = (p : ℝ≥0∞) • volume.restrict U := by
        rw [gridUniformMeasure, smul_smul, ENNReal.coe_mul,
          ENNReal.coe_toNNReal (volume_gridUnion_lt_top P t).ne, mul_assoc,
          ENNReal.mul_inv_cancel (volume_gridUnion_pos P t).ne' (volume_gridUnion_lt_top P t).ne,
          mul_one]
      rw [← hint_eq]
      refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional hN_meas fun f hf ↦ ?_
      have hlf := Measure.laplaceFunctional_map (classSampleMeasure P t p) hN_meas measurable_id hf
      simp only [Function.id_comp] at hlf
      rw [← hlf, hmap_law]
      exact TauCeti.Probability.laplaceFunctional_finitePoissonLaw r (gridUniformMeasure P t) hf
    -- Next show `N ω = ∑ x ∈ rawClassSample P t ω, Measure.dirac x` almost everywhere:
    -- (a) `fPt (ω.2 i) ∈ U` a.e. for all `i : ℕ`, and
    -- (b) `fPt (ω.2 i) ≠ fPt (ω.2 j)` a.e. for all `i ≠ j : ℕ` since `volume {y} = 0` (`d ≥ 1`).
    have hae_mem : ∀ i : ℕ, ∀ᵐ ω ∂(classSampleMeasure P t p), fPt (ω.2 i) ∈ U := by
      intro i
      rw [ae_iff, classSampleMeasure]
      have hset : {ω : ClassSampleSpace d | fPt (ω.2 i) ∉ U} =
          Set.univ ×ˢ ((fun seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) ↦ fPt (seq i)) ⁻¹' Uᶜ) := by
        ext ω; simp
      rw [hset, Measure.prod_prod, measure_univ, one_mul]
      have hev :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ cellDrawMeasure P t) i).measure_preimage
          (hU_meas.compl.preimage hfPt_meas).nullMeasurableSet
      change (Measure.infinitePi fun _ : ℕ ↦ cellDrawMeasure P t)
        ((fun seq : ℕ → _ ↦ seq i) ⁻¹' (fPt ⁻¹' Uᶜ)) = 0
      rw [hev, ← Measure.map_apply hfPt_meas hU_meas.compl, map_cellDrawMeasure_eq_gridUniform P t,
        gridUniformMeasure, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hU_meas.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    have hae_neq : ∀ i j : ℕ, i ≠ j →
        ∀ᵐ ω ∂(classSampleMeasure P t p), fPt (ω.2 i) ≠ fPt (ω.2 j) := by
      intro i j hij
      rw [ae_iff, classSampleMeasure]
      have hset : {ω : ClassSampleSpace d | ¬ fPt (ω.2 i) ≠ fPt (ω.2 j)} =
          Set.univ ×ˢ {seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) | fPt (seq i) = fPt (seq j)} := by
        ext ω; simp
      rw [hset, Measure.prod_prod, measure_univ, one_mul]
      -- Push forward pair `(seq i, seq j)` to `gridUniformMeasure × gridUniformMeasure`.
      have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ cellDrawMeasure P t)
        (fun _ ↦ hfPt_meas)
      have hpair := hind.indepFun hij
      have hlaw (m : ℕ) : (Measure.infinitePi fun _ : ℕ ↦ cellDrawMeasure P t).map
          (fPt ∘ fun seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) ↦ seq m) = gridUniformMeasure P t := by
        have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ cellDrawMeasure P t) m
        rw [← Measure.map_map hfPt_meas (measurable_pi_apply m), hmp.map_eq,
          map_cellDrawMeasure_eq_gridUniform P t]
      have hmap_pair : (Measure.infinitePi fun _ : ℕ ↦ cellDrawMeasure P t).map
          (fun seq ↦ (fPt (seq i), fPt (seq j))) =
          (gridUniformMeasure P t).prod (gridUniformMeasure P t) := by
        have h1 := (indepFun_iff_map_prod_eq_prod_map_map
          (hfPt_meas.comp (measurable_pi_apply i)).aemeasurable
          (hfPt_meas.comp (measurable_pi_apply j)).aemeasurable).mp hpair
        rw [hlaw i, hlaw j] at h1
        exact h1
      have hdiag : MeasurableSet {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 = q.2} :=
        isClosed_diagonal.measurableSet
      have hpre : {seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) | fPt (seq i) = fPt (seq j)} =
          (fun seq ↦ (fPt (seq i), fPt (seq j))) ⁻¹' {q | q.1 = q.2} := rfl
      have hpair_meas : Measurable (fun seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) ↦
          (fPt (seq i), fPt (seq j))) :=
        (hfPt_meas.comp (measurable_pi_apply i)).prodMk (hfPt_meas.comp (measurable_pi_apply j))
      rw [hpre, ← Measure.map_apply hpair_meas hdiag, hmap_pair, Measure.prod_apply hdiag]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y ↦ ?_)
      change (gridUniformMeasure P t) (Prod.mk y ⁻¹' {q : (Fin d → ℝ) × (Fin d →
        ℝ) | q.1 = q.2}) = 0
      have hslice : Prod.mk y ⁻¹' {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 = q.2} = {y} := by
        ext z; simp [eq_comm]
      rw [hslice, gridUniformMeasure, _root_.smul_apply, smul_eq_mul,
        Measure.restrict_apply (MeasurableSet.singleton y)]
      have h0 : volume ({y} ∩ U) = 0 :=
        measure_mono_null Set.inter_subset_left (volume_singleton_pi_zero hd y)
      rw [h0, mul_zero]
    have hae_all : ∀ᵐ ω ∂(classSampleMeasure P t p),
        (∀ i : ℕ, fPt (ω.2 i) ∈ U) ∧ (∀ i j : ℕ, i ≠ j → fPt (ω.2 i) ≠ fPt (ω.2 j)) := by
      refine (ae_all_iff.mpr hae_mem).and ?_
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
      · exact (hae_neq i j hij).mono fun _ h _ ↦ h
    have hae_eq : N =ᵐ[classSampleMeasure P t p]
        fun ω ↦ ∑ x ∈ rawClassSample P t ω, Measure.dirac x := by
      filter_upwards [hae_all] with ω ⟨hmem, hneq⟩
      have hclean : ∀ i ∈ Finset.range ω.1, fClean (ω.2 i) = fPt (ω.2 i) := fun i _ ↦ by
        simp [fClean, rawClassSamplePt, fPt, U, L, hmem i]
      have hinj : Set.InjOn (fun i ↦ fClean (ω.2 i)) (Finset.range ω.1 : Set ℕ) := by
        intro i hi j hj heq
        dsimp only at heq
        by_contra hij
        rw [hclean i hi, hclean j hj] at heq
        exact hneq i j hij heq
      unfold rawClassSample
      dsimp only [N]
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hclean i hi]
    -- Show measurability of `M ω := ∑ x ∈ rawClassSample P t ω, Measure.dirac x` using the
    -- explicit first-occurrence indicator so `IsPoissonRandomMeasure.congr` applies.
    have hM_meas : Measurable fun ω : ClassSampleSpace d ↦
        ∑ x ∈ rawClassSample P t ω, Measure.dirac x := by
      refine measurable_from_prod_countable_right fun k ↦ ?_
      have heq_k : (fun seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) ↦
            ∑ x ∈ rawClassSample P t (k, seq), Measure.dirac x) =
          fun seq ↦ ∑ i ∈ Finset.range k,
            if ∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i) then
              Measure.dirac (fClean (seq i))
            else 0 := by
        funext seq
        unfold rawClassSample
        dsimp only [fClean]
        clear hN_pois hae_eq hae_all hae_mem hae_neq hmap_law
        induction k with
        | zero => simp
        | succ k' ih =>
            rw [Finset.range_add_one, Finset.image_insert,
              Finset.sum_insert Finset.notMem_range_self]
            by_cases hprev : ∃ j ∈ Finset.range k',
                rawClassSamplePt P t (seq j) = rawClassSamplePt P t (seq k')
            · rcases hprev with ⟨j, hj, hjeq⟩
              have hmem : rawClassSamplePt P t (seq k') ∈
                  (Finset.range k').image (fun i ↦ rawClassSamplePt P t (seq i)) :=
                Finset.mem_image.mpr ⟨j, hj, hjeq⟩
              rw [Finset.insert_eq_of_mem hmem, ih]
              have hnot : ¬ ∀ j ∈ Finset.range k',
                  rawClassSamplePt P t (seq j) ≠ rawClassSamplePt P t (seq k') := by
                push Not; exact ⟨j, hj, hjeq⟩
              simp only [hnot, ↓reduceIte, zero_add]
            · have hall : ∀ j ∈ Finset.range k',
                  rawClassSamplePt P t (seq j) ≠ rawClassSamplePt P t (seq k') := by
                intro j hj heq; exact hprev ⟨j, hj, heq⟩
              have hnotmem : rawClassSamplePt P t (seq k') ∉
                  (Finset.range k').image (fun i ↦ rawClassSamplePt P t (seq i)) := by
                intro hm
                rcases Finset.mem_image.mp hm with ⟨j, hj, hjeq⟩
                exact hall j hj hjeq
              rw [Finset.sum_insert hnotmem, ih]
              split_ifs
              rfl
      rw [heq_k]
      refine Finset.measurable_sum (Finset.range k) fun i _ ↦ ?_
      have hset : MeasurableSet {seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) |
          ∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i)} := by
        have hcap : {seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) |
            ∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i)} =
            ⋂ j ∈ Finset.range i, {seq | fClean (seq j) ≠ fClean (seq i)} := by
          ext seq; simp
        rw [hcap]
        refine MeasurableSet.biInter (Finset.range i).countable_toSet fun j _ ↦ ?_
        have hdiag : MeasurableSet {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 = q.2}ᶜ :=
          isClosed_diagonal.measurableSet.compl
        exact ((hfClean_meas.comp (measurable_pi_apply j)).prodMk
          (hfClean_meas.comp (measurable_pi_apply i))) hdiag
      suffices h : Measurable (Set.piecewise
          {seq : ℕ → (Fin d → ℤ) × (Fin d →
            ℝ) | ∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i)}
          (fun seq ↦ Measure.dirac (fClean (seq i))) (fun _ ↦ 0)) by
        convert h using 1
        funext seq
        simp [Set.piecewise]
      exact (Measure.measurable_dirac.comp (hfClean_meas.comp (measurable_pi_apply i))).piecewise
        hset measurable_const
    exact hN_pois.congr hM_meas hae_eq

/-- `classPSampleSteps` is Borel measurable on `ClassSampleSpace d`. -/
theorem measurable_classPSampleSteps {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (ds : InClassDS d) (t : Fin P.numClasses) :
    Measurable fun ω : ClassSampleSpace d ↦ (classPSampleSteps P ds t ω : ℝ) := by
  have hnat : Measurable fun ω : ClassSampleSpace d ↦ classPSampleSteps P ds t ω := by
    refine measurable_from_prod_countable_right fun k ↦ ?_
    unfold classPSampleSteps
    refine measurable_const.add (Finset.measurable_sum (Finset.range k) fun i _ ↦ ?_)
    have hpt : Measurable fun seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) ↦
        cellPoint (P.classType t) (seq i).1 (seq i).2 :=
      (measurable_cellPoint (P.classType t)).comp (measurable_pi_apply i)
    exact measurable_const.add
      ((Measurable.of_discrete (f := Prod.snd)).comp ((ds.measurable_query t.1).comp hpt))
  exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hnat

/-- Pointwise cardinality bound `|(classPSample P ds t ω)| ≤ ω.1`. -/
theorem card_classPSample_le {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (ds : InClassDS d) (t : Fin P.numClasses)
    (ω : ClassSampleSpace d) :
    (classPSample P ds t ω).card ≤ ω.1 := by
  classical
  unfold classPSample rawClassSample
  exact (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (by simp))

/-- Any sum of a measurable `ℕ`-valued cost over `classPSample P ds t ω` is Borel measurable. -/
theorem measurable_sum_classPSample {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (ds : InClassDS d) (t : Fin P.numClasses)
    {f : (Fin d → ℝ) → ℕ} (hf : Measurable f) :
    Measurable fun ω : ClassSampleSpace d ↦ ∑ x ∈ classPSample P ds t ω, f x := by
  classical
  let L := P.classType t
  let U := gridUnion P t
  let fPt : (Fin d → ℤ) × (Fin d → ℝ) → (Fin d → ℝ) := fun q ↦ cellPoint L q.1 q.2
  let fClean : (Fin d → ℤ) × (Fin d → ℝ) → (Fin d → ℝ) := rawClassSamplePt P t
  have hfPt_meas : Measurable fPt := measurable_cellPoint L
  have hfClean_meas : Measurable fClean := by
    have heq : fClean = fun q ↦ if fPt q ∈ U then fPt q else
        fun k ↦ ((activeCells_nonempty P t).choose k : ℝ) * (2 : ℝ) ^ (L k) := by
      funext q; unfold fClean rawClassSamplePt; rfl
    rw [heq]
    exact hfPt_meas.ite ((measurableSet_gridUnion P t).preimage hfPt_meas) measurable_const
  refine measurable_from_prod_countable_right fun k ↦ ?_
  have heq_k : (fun seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) ↦
        ∑ x ∈ classPSample P ds t (k, seq), f x) =
      fun seq ↦ ∑ i ∈ Finset.range k,
        if (∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i)) ∧
            (ds.query (fClean (seq i)) t.1).1 = true then
          f (fClean (seq i))
        else 0 := by
    funext seq
    unfold classPSample rawClassSample
    dsimp only [fClean]
    rw [Finset.sum_filter]
    induction k with
    | zero => simp
    | succ k' ih =>
        rw [Finset.range_add_one, Finset.image_insert, Finset.sum_insert Finset.notMem_range_self]
        by_cases hprev : ∃ j ∈ Finset.range k',
            rawClassSamplePt P t (seq j) = rawClassSamplePt P t (seq k')
        · rcases hprev with ⟨j, hj, hjeq⟩
          have hmem : rawClassSamplePt P t (seq k') ∈
              (Finset.range k').image (fun i ↦ rawClassSamplePt P t (seq i)) :=
            Finset.mem_image.mpr ⟨j, hj, hjeq⟩
          rw [Finset.insert_eq_of_mem hmem, ih]
          have hnot : ¬ ((∀ j ∈ Finset.range k',
              rawClassSamplePt P t (seq j) ≠ rawClassSamplePt P t (seq k')) ∧
              (ds.query (rawClassSamplePt P t (seq k')) t.1).1 = true) := fun h ↦ h.1 j hj hjeq
          simp only [hnot, ↓reduceIte, zero_add]
        · have hall : ∀ j ∈ Finset.range k',
              rawClassSamplePt P t (seq j) ≠ rawClassSamplePt P t (seq k') := by
            intro j hj heq; exact hprev ⟨j, hj, heq⟩
          have hnotmem : rawClassSamplePt P t (seq k') ∉
              (Finset.range k').image (fun i ↦ rawClassSamplePt P t (seq i)) := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨j, hj, hjeq⟩
            exact hall j hj hjeq
          rw [Finset.sum_insert hnotmem, ih]
          congr 1
          by_cases hq : (ds.query (rawClassSamplePt P t (seq k')) t.1).1 = true
          · simp only [hq, ↓reduceIte]
            split_ifs with h
            · rfl
            · exact (h ⟨hall, trivial⟩).elim
          · simp [hq]
  rw [heq_k]
  refine Finset.measurable_sum (Finset.range k) fun i _ ↦ ?_
  have huniq : MeasurableSet {seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) |
      ∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i)} := by
    have hcap : {seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) |
        ∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i)} =
        ⋂ j ∈ Finset.range i, {seq | fClean (seq j) ≠ fClean (seq i)} := by ext seq; simp
    rw [hcap]
    refine MeasurableSet.biInter (Finset.range i).countable_toSet fun j _ ↦ ?_
    exact ((hfClean_meas.comp (measurable_pi_apply j)).prodMk
      (hfClean_meas.comp (measurable_pi_apply i))) isClosed_diagonal.measurableSet.compl
  have hqset : MeasurableSet {seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) |
      (ds.query (fClean (seq i)) t.1).1 = true} :=
    ((Measurable.of_discrete (f := Prod.fst)).comp
      ((ds.measurable_query t.1).comp (hfClean_meas.comp (measurable_pi_apply i))))
      (MeasurableSet.singleton true)
  have hboth : MeasurableSet {seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) |
      (∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i)) ∧
        (ds.query (fClean (seq i)) t.1).1 = true} :=
    huniq.inter hqset
  suffices h : Measurable (Set.piecewise
      {seq : ℕ → (Fin d → ℤ) × (Fin d → ℝ) |
        (∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i)) ∧
          (ds.query (fClean (seq i)) t.1).1 = true}
      (fun seq ↦ f (fClean (seq i))) (fun _ ↦ 0)) by
    convert h using 1
    funext seq
    by_cases hcond : (∀ j ∈ Finset.range i, fClean (seq j) ≠ fClean (seq i)) ∧
        (ds.query (fClean (seq i)) t.1).1 = true <;>
      simp [Set.piecewise, hcond]
  exact (hf.comp (hfClean_meas.comp (measurable_pi_apply i))).piecewise hboth measurable_const

/-- Expected first-coordinate Poisson count `∫ ω, ω.1 = p * Vol(gridUnion P t)`. -/
theorem integral_fst_classSampleMeasure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) (p : ℝ≥0) :
    ∫ ω : ClassSampleSpace d, (ω.1 : ℝ) ∂(classSampleMeasure P t p) =
      (p : ℝ) * (volume (gridUnion P t)).toReal := by
  let r : ℝ≥0 := p * (volume (gridUnion P t)).toNNReal
  have hpm := MeasureTheory.integral_prod_mul (μ := poissonMeasure r)
    (ν := Measure.infinitePi fun _ : ℕ ↦ cellDrawMeasure P t)
    (fun k : ℕ ↦ (k : ℝ)) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_natCast_poissonMeasure] at hpm
  change ∫ ω : ClassSampleSpace d, (ω.1 : ℝ) ∂(classSampleMeasure P t p) = (r : ℝ)
  exact hpm

/-- Integrability of the first-coordinate Poisson count under `classSampleMeasure P t p`. -/
theorem integrable_fst_classSampleMeasure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) (p : ℝ≥0) :
    Integrable (fun ω : ClassSampleSpace d ↦ (ω.1 : ℝ)) (classSampleMeasure P t p) := by
  let r : ℝ≥0 := p * (volume (gridUnion P t)).toNNReal
  have hpois_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
    simpa [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  simpa only [classSampleMeasure, mul_one] using
    hpois_int.mul_prod (integrable_const (1 : ℝ))

private theorem clog_two_mul_le (k m : ℕ) :
    Nat.clog 2 (2 ^ k * m) ≤ k + Nat.clog 2 m := by
  rw [Nat.clog_le_iff_le_pow one_lt_two, pow_add]
  exact Nat.mul_le_mul_left (2 ^ k) (Nat.le_pow_clog one_lt_two m)

private theorem clog_le_logb_add_one {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 := by
  cases h : Nat.clog 2 m with
  | zero =>
      have : (0 : ℝ) ≤ Real.logb 2 m :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ m by omega))
      simp; linarith
  | succ r =>
      have hlt : 2 ^ r < m := by
        by_contra hge
        have hle : Nat.clog 2 m ≤ r := (Nat.clog_le_iff_le_pow one_lt_two).mpr (not_lt.mp hge)
        omega
      have hltR : ((2 : ℝ) ^ (r : ℝ)) < (m : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hlt
      have hlog : (r : ℝ) < Real.logb 2 m :=
        (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hltR
      push_cast; linarith

/-- `classPSampleSteps` is integrable under `classSampleMeasure P t p` whenever `2 ≤ n` and
`ds = buildInClassDS P`. -/
theorem integrable_classPSampleSteps {d n : ℕ} (hn : 2 ≤ n) {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) (p : ℝ≥0) :
    Integrable (fun ω : ClassSampleSpace d ↦ (classPSampleSteps P (buildInClassDS P) t ω : ℝ))
      (classSampleMeasure P t p) := by
  rcases lem_in_class d with ⟨_, C_q, _, hCq_pos, hinClass⟩
  have hds := hinClass n hn O P
  let g := (activeCells P t).card
  let buildGrid : ℕ := g * (Nat.clog 2 (g + 1) + 1) + 1
  let Qstep : ℝ := 1 + (d : ℝ) + C_q * (Real.logb 2 n) ^ (d + 1)
  have hQ_nn : 0 ≤ Qstep := by
    have : (0 : ℝ) ≤ Real.logb 2 n :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
    dsimp only [Qstep]; positivity
  let r : ℝ≥0 := p * (volume (gridUnion P t)).toNNReal
  have hpois_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
    simpa [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hfst_int : Integrable (fun ω : ClassSampleSpace d ↦ (ω.1 : ℝ))
      (classSampleMeasure P t p) := by
    simpa only [classSampleMeasure, mul_one] using
      hpois_int.mul_prod (integrable_const (1 : ℝ))
  have hupper_int : Integrable (fun ω : ClassSampleSpace d ↦ (buildGrid : ℝ) + (ω.1 : ℝ) * Qstep)
      (classSampleMeasure P t p) :=
    (integrable_const _).add (hfst_int.mul_const Qstep)
  refine hupper_int.mono' (measurable_classPSampleSteps P (buildInClassDS P) t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simp only [classPSampleSteps, buildGrid, Nat.cast_add, Nat.cast_sum]
  have hsum : (∑ i ∈ Finset.range ω.1,
        ((1 + d + ((buildInClassDS P).query
          (cellPoint (P.classType t) (ω.2 i).1 (ω.2 i).2) t.1).2 : ℕ) : ℝ)) ≤
      (ω.1 : ℝ) * Qstep := by
    calc _ ≤ ∑ _i ∈ Finset.range ω.1, Qstep := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hq := (hds.2 (cellPoint (P.classType t) (ω.2 i).1 (ω.2 i).2) t).2
            push_cast; dsimp only [Qstep]; linarith
      _ = (ω.1 : ℝ) * Qstep := by simp
  push_cast at hsum ⊢
  dsimp only [g]
  linarith

/-- **Lemma 3 (`lem:p-sample`, `main-arxiv.tex:506-533`)**: For constant dimension `d ≥ 1`, there
exists `C_s(d) > 0` such that for all `n ≥ 2`, boxes `O : Fin n → Box d`, class partition `P`,
class `t`, and rate `p : ℝ≥0`, `classPSample` produces a `p`-sample of `U_t = P.classUnion t`
with expected running time
`≤ C_s(d) · (|C_t| · log₂(max |C_t| 2) + p · Vol(U_t) · log₂^{d+1}(n))`. -/
theorem lem_p_sample (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ (n : ℕ) (_hn : 2 ≤ n) (O : Fin n → Box d) (P : BoxClassPartition O)
        (t : Fin P.numClasses) (p : ℝ≥0),
        let ds := buildInClassDS P
        IsPSample (classSampleMeasure P t p) (P.classUnion t) p (classPSample P ds t) ∧
        (∫ ω, (classPSampleSteps P ds t ω : ℝ) ∂(classSampleMeasure P t p)) ≤
          C_s * ((P.classes t).card * Real.logb 2 (max (P.classes t).card 2 : ℕ) +
            (p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1)) := by
  rcases lem_in_class d with ⟨_, C_q, _, hCq_pos, hinClass⟩
  let C_grid : ℝ := (3 : ℝ) ^ d * (2 * (d : ℝ) + 5) + 1
  let C_loop : ℝ := (3 : ℝ) ^ d * (1 + (d : ℝ) + C_q)
  refine ⟨max C_grid C_loop, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro n hn O P t p
  dsimp only
  have hlog_n : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; norm_num; exact_mod_cast hn
  have hpow_n : (1 : ℝ) ≤ (Real.logb 2 n) ^ (d + 1) := one_le_pow₀ hlog_n
  have hds := hinClass n hn O P
  constructor
  · -- `classPSample` is a `p`-sample of `P.classUnion t` by Property (i) (`IsPSample.inter`).
    classical
    have hraw := isPSample_rawClassSample hd P t p
    have hinter := hraw.inter (classUnion_subset_gridUnion P t) (P.measurableSet_classUnion t)
    have hfun_eq : (fun ω ↦ (rawClassSample P t ω).filter (· ∈ P.classUnion t)) =
        classPSample P (buildInClassDS P) t := by
      ext ω x
      simp only [classPSample, Finset.mem_filter, (hds.2 x t).1]
    rwa [hfun_eq] at hinter
  · -- Expected running time bound.
    let g := (activeCells P t).card
    let buildGrid : ℕ := g * (Nat.clog 2 (g + 1) + 1) + 1
    let Qstep : ℝ := 1 + (d : ℝ) + C_q * (Real.logb 2 n) ^ (d + 1)
    let r : ℝ≥0 := p * (volume (gridUnion P t)).toNNReal
    have hstep_le : ∀ ω : ClassSampleSpace d,
        (classPSampleSteps P (buildInClassDS P) t ω : ℝ) ≤
          (buildGrid : ℝ) + (ω.1 : ℝ) * Qstep := by
      intro ω
      simp only [classPSampleSteps, buildGrid, Nat.cast_add, Nat.cast_sum]
      have hsum : (∑ i ∈ Finset.range ω.1,
            ((1 + d + ((buildInClassDS P).query
              (cellPoint (P.classType t) (ω.2 i).1 (ω.2 i).2) t.1).2 : ℕ) : ℝ)) ≤
          (ω.1 : ℝ) * Qstep := by
        calc _ ≤ ∑ _i ∈ Finset.range ω.1, Qstep := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hq := (hds.2 (cellPoint (P.classType t) (ω.2 i).1 (ω.2 i).2) t).2
                push_cast; dsimp only [Qstep]; linarith
          _ = (ω.1 : ℝ) * Qstep := by simp
      push_cast at hsum ⊢
      dsimp only [g]
      linarith
    have hpois_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
      simpa [Real.rpow_one] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
    have hfst_int : Integrable (fun ω : ClassSampleSpace d ↦ (ω.1 : ℝ))
        (classSampleMeasure P t p) := by
      simpa only [classSampleMeasure, mul_one] using
        hpois_int.mul_prod (integrable_const (1 : ℝ))
    have hupper_int : Integrable (fun ω : ClassSampleSpace d ↦ (buildGrid : ℝ) + (ω.1 : ℝ) * Qstep)
        (classSampleMeasure P t p) :=
      (integrable_const _).add (hfst_int.mul_const Qstep)
    have hInt := integrable_classPSampleSteps hn P t p
    have hint_fst : ∫ ω, (ω.1 : ℝ) ∂(classSampleMeasure P t p) = (r : ℝ) := by
      have hpm := MeasureTheory.integral_prod_mul (μ := poissonMeasure r)
        (ν := Measure.infinitePi fun _ : ℕ ↦ cellDrawMeasure P t)
        (fun k : ℕ ↦ (k : ℝ)) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, one_smul,
        TauCeti.Probability.integral_natCast_poissonMeasure] at hpm
      exact hpm
    have hint_le : (∫ ω, (classPSampleSteps P (buildInClassDS P) t ω : ℝ)
          ∂(classSampleMeasure P t p)) ≤
        (buildGrid : ℝ) + (r : ℝ) * Qstep := by
      calc _ ≤ ∫ ω, ((buildGrid : ℝ) + (ω.1 : ℝ) * Qstep) ∂(classSampleMeasure P t p) :=
              integral_mono hInt hupper_int hstep_le
        _ = (∫ _ω, (buildGrid : ℝ) ∂(classSampleMeasure P t p)) +
            ∫ ω, (ω.1 : ℝ) * Qstep ∂(classSampleMeasure P t p) :=
              integral_add (integrable_const _) (hfst_int.mul_const Qstep)
        _ = (buildGrid : ℝ) + (r : ℝ) * Qstep := by
              rw [integral_const, probReal_univ, one_smul, integral_mul_const, hint_fst]
    -- Bound `(buildGrid : ℝ)` using `g ≤ 3^d * |C_t|`.
    let c := (P.classes t).card
    let m := max c 2
    have hc_pos : 1 ≤ c := (P.classes_nonempty t).card_pos
    have hm_ge2 : 2 ≤ m := le_max_right c 2
    have hcm : c ≤ m := le_max_left c 2
    have hg_le : g ≤ 3 ^ d * c := card_activeCells_le P t
    have hlog_m : (1 : ℝ) ≤ Real.logb 2 (m : ℕ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; norm_num; exact_mod_cast hm_ge2
    have h3_le : 3 ^ d ≤ 2 ^ (2 * d) := by
      calc 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by omega) d
        _ = (2 ^ 2) ^ d := by norm_num
        _ = 2 ^ (2 * d) := by rw [← pow_mul]
    have hg1_le : g + 1 ≤ 2 ^ (2 * d + 1) * m := by
      have h2pow : 2 ^ (2 * d + 1) = 2 ^ (2 * d) + 2 ^ (2 * d) := by ring
      have h1_le_2pow : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
      calc g + 1 ≤ 3 ^ d * c + 1 := by omega
        _ ≤ 2 ^ (2 * d) * m + 2 ^ (2 * d) * m := by
            have h1 : 3 ^ d * c ≤ 2 ^ (2 * d) * m := Nat.mul_le_mul h3_le hcm
            have h2 : 1 ≤ 2 ^ (2 * d) * m := Nat.mul_pos (by omega) (by omega)
            omega
        _ = 2 ^ (2 * d + 1) * m := by rw [h2pow, add_mul]
    have hclog_g : Nat.clog 2 (g + 1) ≤ (2 * d + 1) + Nat.clog 2 m :=
      (Nat.clog_mono_right 2 hg1_le).trans (clog_two_mul_le (2 * d + 1) m)
    have hclog_gR : ((Nat.clog 2 (g + 1) + 1 : ℕ) : ℝ) ≤ (2 * (d : ℝ) + 4) * Real.logb 2 m := by
      have h1 : ((Nat.clog 2 (g + 1) + 1 : ℕ) : ℝ) ≤
          (2 * (d : ℝ) + 1) + (Nat.clog 2 m : ℝ) + 1 := by
            exact_mod_cast (show Nat.clog 2 (g + 1) + 1 ≤ 2 * d + 1 + Nat.clog 2 m + 1 by omega)
      have h2 := clog_le_logb_add_one hm_ge2
      nlinarith
    have hbuild_le : (buildGrid : ℝ) ≤ C_grid * ((c : ℝ) * Real.logb 2 m) := by
      have hgR : (g : ℝ) ≤ (3 : ℝ) ^ d * (c : ℝ) := by exact_mod_cast hg_le
      have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
      have h1_le : (1 : ℝ) ≤ (c : ℝ) * Real.logb 2 m := one_le_mul_of_one_le_of_one_le hcR hlog_m
      have hmul : (g : ℝ) * ((Nat.clog 2 (g + 1) + 1 : ℕ) : ℝ) ≤
          ((3 : ℝ) ^ d * (c : ℝ)) * ((2 * (d : ℝ) + 4) * Real.logb 2 m) :=
        mul_le_mul hgR hclog_gR (by positivity) (by positivity)
      simp only [buildGrid, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      push_cast at hmul
      have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ d := by positivity
      dsimp only [C_grid]
      nlinarith
    -- Bound `(r : ℝ) * Qstep` using `volume_gridUnion_le`.
    have hr_le : (r : ℝ) ≤ (p : ℝ) * ((3 : ℝ) ^ d * P.classVol t) := by
      have hr_eq : (r : ℝ) = (p : ℝ) * (volume (gridUnion P t)).toReal := by
        simp only [r, NNReal.coe_mul]; rfl
      rw [hr_eq]
      exact mul_le_mul_of_nonneg_left (volume_gridUnion_le P t) p.coe_nonneg
    have hQ_le : Qstep ≤ (1 + (d : ℝ) + C_q) * (Real.logb 2 n) ^ (d + 1) := by
      dsimp only [Qstep]; nlinarith
    have hloop_le : (r : ℝ) * Qstep ≤
        C_loop * ((p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1)) := by
      have hcv_nn : 0 ≤ P.classVol t := P.classVol_nonneg t
      have hprod := mul_le_mul hr_le hQ_le (by dsimp only [Qstep]; positivity) (by positivity)
      calc (r : ℝ) * Qstep
          ≤ ((p : ℝ) * ((3 : ℝ) ^ d * P.classVol t)) *
              ((1 + (d : ℝ) + C_q) * (Real.logb 2 n) ^ (d + 1)) := hprod
        _ = C_loop * ((p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1)) := by
              dsimp only [C_loop]; ring
    have hterm1_nn : 0 ≤ (c : ℝ) * Real.logb 2 m := by positivity
    have hterm2_nn : 0 ≤ (p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1) := by
      have := P.classVol_nonneg t; positivity
    calc (∫ ω, (classPSampleSteps P (buildInClassDS P) t ω : ℝ) ∂(classSampleMeasure P t p))
        ≤ (buildGrid : ℝ) + (r : ℝ) * Qstep := hint_le
      _ ≤ C_grid * ((c : ℝ) * Real.logb 2 m) +
            C_loop * ((p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1)) :=
          add_le_add hbuild_le hloop_le
      _ ≤ max C_grid C_loop * ((c : ℝ) * Real.logb 2 m) +
            max C_grid C_loop * ((p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hterm1_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hterm2_nn)
      _ = max C_grid C_loop *
            ((P.classes t).card * Real.logb 2 (max (P.classes t).card 2 : ℕ) +
              (p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1)) := by
          dsimp only [c, m]; ring

end Papers.arxiv_2410_00996
