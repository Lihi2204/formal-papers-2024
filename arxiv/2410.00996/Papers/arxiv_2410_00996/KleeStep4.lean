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

public import Papers.arxiv_2410_00996.GridSample

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Pi

/-!
# Algorithm 2 Step 4, Quality, and Expected Time (Lemmas 8 & 9)

This module formalizes Section 4.3 of Bringmann, Larsen, Nusser, Rotenberg, and Wang
(*"Approximating Klee's Measure Problem and a Lower Bound for Union Volume Estimation"*,
`arXiv:2410.00996`, `main-arxiv.tex:598-658`): joining the per-class `p`-samples via `appears`
filtering (Algorithm 2 Steps 4–5), the quality guarantee (Lemma 8), and the expected running time
(Lemma 9).

## Main definitions

* `Papers.arxiv_2410_00996.classOrderPerm` and `orderedBoxes`: Step 1 permutation grouping
  boxes by class order (`main-arxiv.tex:599, 609`).
* `Papers.arxiv_2410_00996.classDiff`: disjoint partition `D_t = U_t \ ⋃_{s > t} U_s`
  (`main-arxiv.tex:601`).
* `Papers.arxiv_2410_00996.kmpStep4Measure`, `kmpStep4Estimate`, `kmpStep4Steps`: Steps 4–5
  of Algorithm 2 (`main-arxiv.tex:612-617`).

## Main results

* `Papers.arxiv_2410_00996.lem_kmp_quality`: Lemma 8 (`main-arxiv.tex:621-635`).
* `Papers.arxiv_2410_00996.lem_kmp_time`: Lemma 9 (`main-arxiv.tex:637-658`). -/

public section

namespace Papers.arxiv_2410_00996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ## Step 1: Class-ordered box permutation and disjoint class differences -/

/-- Class sort key of box `i`: `0` for improper boxes, and `t.1 + 1` for boxes in class `t`. -/
noncomputable def classKey {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (i : Fin n) : ℕ := by
  classical
  exact if h : ∃ t : Fin P.numClasses, i ∈ P.classes t then h.choose.1 + 1 else 0

private theorem classKey_eq_of_mem {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) {t : Fin P.numClasses} {i : Fin n} (hi : i ∈ P.classes t) :
    classKey P i = t.1 + 1 := by
  classical
  have hex : ∃ s : Fin P.numClasses, i ∈ P.classes s := ⟨t, hi⟩
  simp only [classKey, hex, ↓reduceDIte]
  have hspec := hex.choose_spec
  by_contra hne
  have hne' : hex.choose ≠ t := fun h ↦ hne (by rw [h])
  exact Finset.disjoint_left.mp (P.classes_disjoint hne') hspec hi

private theorem classKey_eq_zero_of_not_proper {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) {i : Fin n} (hi : ¬ (O i).IsProper) :
    classKey P i = 0 := by
  classical
  have hnot : ¬ ∃ t : Fin P.numClasses, i ∈ P.classes t := fun h ↦
    hi ((P.mem_classes_iff_proper i).mp h)
  simp only [classKey, hnot, ↓reduceDIte]

private noncomputable def classRank {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (i : Fin n) : ℕ :=
  classKey P i * (n + 1) + i.1

private theorem classRank_injective {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) : Function.Injective (classRank P) := by
  intro i j hij
  simp only [classRank] at hij
  have hi := i.2
  have hj := j.2
  have hkey : classKey P i = classKey P j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (classKey P i + 1) * (n + 1) ≤ classKey P j * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) hlt
      nlinarith
    · have : (classKey P j + 1) * (n + 1) ≤ classKey P i * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) hgt
      nlinarith
  rw [hkey] at hij
  exact Fin.ext (by omega)

private theorem classKey_le_of_classRank_le {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) {i j : Fin n} (h : classRank P i ≤ classRank P j) :
    classKey P i ≤ classKey P j := by
  simp only [classRank] at h
  have hi := i.2
  have hj := j.2
  by_contra hgt
  have hlt : classKey P j + 1 ≤ classKey P i := by omega
  have hmul : (classKey P j + 1) * (n + 1) ≤ classKey P i * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) hlt
  nlinarith

/-- Permutation of `Fin n` ordering improper boxes first, followed by classes `C_0, …, C_{m-1}`
in increasing order of class index (`main-arxiv.tex:599, 609`). -/
noncomputable def classOrderPerm {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) : Equiv.Perm (Fin n) := by
  let R : Finset ℕ := Finset.univ.image (classRank P)
  have hcard : R.card = n := by
    rw [Finset.card_image_of_injective _ (classRank_injective P), Finset.card_univ,
      Fintype.card_fin]
  let iso : Fin n ≃o R := R.orderIsoOfFin hcard
  let fEquiv : Fin n ≃ R := Equiv.ofBijective
    (fun i ↦ ⟨classRank P i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j hij ↦ classRank_injective P (congrArg Subtype.val hij),
     fun ⟨v, hv⟩ ↦ by
       rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
       exact ⟨i, rfl⟩⟩
  exact iso.toEquiv.trans fEquiv.symm

private theorem classOrderPerm_mono {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) :
    Monotone (fun j : Fin n ↦ classKey P (classOrderPerm P j)) := by
  intro j₁ j₂ hj
  refine classKey_le_of_classRank_le P ?_
  let R : Finset ℕ := Finset.univ.image (classRank P)
  have hcard : R.card = n := by
    rw [Finset.card_image_of_injective _ (classRank_injective P), Finset.card_univ,
      Fintype.card_fin]
  let iso : Fin n ≃o R := R.orderIsoOfFin hcard
  let fEquiv : Fin n ≃ R := Equiv.ofBijective
    (fun i ↦ ⟨classRank P i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j hij ↦ classRank_injective P (congrArg Subtype.val hij),
     fun ⟨v, hv⟩ ↦ by
       rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
       exact ⟨i, rfl⟩⟩
  have hval : ∀ j : Fin n, classRank P (classOrderPerm P j) = (iso j).1 := fun j ↦ by
    have heq : fEquiv (fEquiv.symm (iso j)) = iso j := fEquiv.apply_symm_apply (iso j)
    exact congrArg Subtype.val heq
  rw [hval j₁, hval j₂]
  exact iso.monotone hj

/-- Input boxes relabeled in class order (`main-arxiv.tex:609`). -/
noncomputable def orderedBoxes {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) : Fin n → Box d :=
  fun j ↦ O (classOrderPerm P j)

/-- Relabeling boxes by `classOrderPerm` preserves `boxUnion`. -/
theorem boxUnion_orderedBoxes {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) :
    boxUnion (orderedBoxes P) = boxUnion O := by
  ext x
  simp only [mem_boxUnion_iff, orderedBoxes]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨classOrderPerm P j, hj⟩,
    fun ⟨i, hi⟩ ↦ ⟨(classOrderPerm P).symm i, by simpa using hi⟩⟩

/-- Relabeling boxes by `classOrderPerm` preserves `kleeVolume`. -/
theorem kleeVolume_orderedBoxes {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) :
    kleeVolume (orderedBoxes P) = kleeVolume O := by
  simp only [kleeVolume_eq_toReal, boxUnion_orderedBoxes]

/-- Starting index `i_t + 1` (0-indexed) in `orderedBoxes P` of all classes strictly after `t`. -/
noncomputable def classEndIdx {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ classKey P (classOrderPerm P j) ≤ t.1 + 1).card

private theorem downward_closed_finset_eq_lt_card {n : ℕ} (F : Finset (Fin n))
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ F → i ∈ F) :
    F = Finset.univ.filter fun j : Fin n ↦ j.1 < F.card := by
  have hsub : F ⊆ Finset.univ.filter fun j : Fin n ↦ j.1 < F.card := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    let init : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 ≤ j.1
    have hinit_sub : init ⊆ F := fun i hi ↦
      hdown i j (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2) hj
    have hinit_card : init.card = j.1 + 1 := by
      let e : Fin (j.1 + 1) ↪ Fin n :=
        ⟨fun r ↦ ⟨r.1, by omega⟩, fun _ _ hab ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)⟩
      have himg : init = Finset.univ.map e := by
        ext i
        simp only [init, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        exact ⟨fun h ↦ ⟨⟨i.1, by omega⟩, rfl⟩, by rintro ⟨r, rfl⟩; exact Nat.lt_succ_iff.mp r.2⟩
      rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hinit_sub
    omega
  have hcard_le : (Finset.univ.filter fun j : Fin n ↦ j.1 < F.card).card ≤ F.card := by
    have hF_le : F.card ≤ n := (Finset.card_le_univ F).trans_eq (Fintype.card_fin n)
    let e : Fin F.card ↪ Fin n :=
      ⟨fun r ↦ ⟨r.1, by omega⟩, fun _ _ hab ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)⟩
    have himg : (Finset.univ.filter fun j : Fin n ↦ j.1 < F.card) = Finset.univ.map e := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, by rintro ⟨r, rfl⟩; exact r.2⟩
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact Finset.eq_of_subset_of_card_le hsub hcard_le

private theorem classEndIdx_le_iff {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) (j : Fin n) :
    classEndIdx P t ≤ j.1 ↔ ∃ s : Fin P.numClasses, t < s ∧ classOrderPerm P j ∈ P.classes s := by
  let F : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦
    classKey P (classOrderPerm P r) ≤ t.1 + 1
  have hFeq : F = Finset.univ.filter fun r : Fin n ↦ r.1 < F.card :=
    downward_closed_finset_eq_lt_card F fun i r hir hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (classOrderPerm_mono P hir).trans (Finset.mem_filter.mp hr).2⟩
  have hmem_iff : j.1 < classEndIdx P t ↔ classKey P (classOrderPerm P j) ≤ t.1 + 1 := by
    have h1 : j ∈ F ↔ j ∈ Finset.univ.filter fun r : Fin n ↦ r.1 < F.card := by
      conv_lhs => rw [hFeq]
    simpa only [F, classEndIdx, Finset.mem_filter, Finset.mem_univ, true_and] using h1.symm
  constructor
  · intro hge
    have hgt : t.1 + 1 < classKey P (classOrderPerm P j) :=
      not_le.mp (mt hmem_iff.mpr (not_lt.mpr hge))
    by_cases hp : (O (classOrderPerm P j)).IsProper
    · rcases (P.mem_classes_iff_proper (classOrderPerm P j)).mpr hp with ⟨s, hs⟩
      rw [classKey_eq_of_mem P hs] at hgt
      exact ⟨s, Fin.mk_lt_mk.mpr (by omega), hs⟩
    · rw [classKey_eq_zero_of_not_proper P hp] at hgt; omega
  · rintro ⟨s, hts, hs⟩
    by_contra hlt
    have hle := hmem_iff.mp (not_le.mp hlt)
    rw [classKey_eq_of_mem P hs] at hle
    exact absurd hts (not_lt.mpr (Fin.mk_le_mk.mpr (by omega)))

/-- `appears(x, classEndIdx P t)` on `orderedBoxes P` holds iff `x` lies in some later class
`U_s` (`s > t`) (`main-arxiv.tex:602`). -/
theorem appears_classEndIdx_iff {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (x : Fin d → ℝ) (t : Fin P.numClasses) :
    ((buildAppearsDS (orderedBoxes P)).query x (classEndIdx P t)).1 = true ↔
      x ∈ ⋃ (s : Fin P.numClasses) (_ : t < s), P.classUnion s := by
  rw [AppearsDS.query_correct]
  constructor
  · rintro ⟨j, hj, hxj⟩
    rcases (classEndIdx_le_iff P t j).mp hj with ⟨s, hts, hs⟩
    exact Set.mem_iUnion₂.mpr ⟨s, hts, (P.mem_classUnion_iff s).mpr ⟨classOrderPerm P j, hs, hxj⟩⟩
  · intro hx
    rcases Set.mem_iUnion₂.mp hx with ⟨s, hts, hxs⟩
    rcases (P.mem_classUnion_iff s).mp hxs with ⟨i, hi, hxi⟩
    refine ⟨(classOrderPerm P).symm i, ?_, by simpa [orderedBoxes] using hxi⟩
    exact (classEndIdx_le_iff P t _).mpr ⟨s, hts, by simpa using hi⟩

/-- Disjoint class-difference piece `D_t := U_t \ ⋃_{s > t} U_s` (`main-arxiv.tex:601`). -/
def classDiff {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) : Set (Fin d → ℝ) :=
  P.classUnion t \ ⋃ (s : Fin P.numClasses) (_ : t < s), P.classUnion s

/-- Each `classDiff P t` is Borel measurable. -/
theorem measurableSet_classDiff {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (t : Fin P.numClasses) :
    MeasurableSet (classDiff P t) :=
  (P.measurableSet_classUnion t).diff <|
    MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦ P.measurableSet_classUnion s

/-- The sets `D_t = classDiff P t` are pairwise disjoint (`main-arxiv.tex:601`). -/
theorem pairwiseDisjoint_classDiff {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) :
    ((Finset.univ : Finset (Fin P.numClasses)) : Set (Fin P.numClasses)).PairwiseDisjoint
      (classDiff P) := by
  intro s _ t _ hst
  refine Set.disjoint_left.mpr fun x hxs hxt ↦ ?_
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact hxs.2 (Set.mem_iUnion₂.mpr ⟨t, hlt, hxt.1⟩)
  · exact hxt.2 (Set.mem_iUnion₂.mpr ⟨s, hgt, hxs.1⟩)

/-- The disjoint pieces `D_t` cover `⋃ t, U_t` (`main-arxiv.tex:601`). -/
theorem biUnion_classDiff_eq {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) :
    (⋃ t ∈ (Finset.univ : Finset (Fin P.numClasses)), classDiff P t) =
      ⋃ t : Fin P.numClasses, P.classUnion t := by
  classical
  ext x
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, ht.1⟩
  · rintro ⟨t₀, ht₀⟩
    let S : Finset (Fin P.numClasses) := Finset.univ.filter fun t ↦ x ∈ P.classUnion t
    have hSne : S.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
    let tmax := S.max' hSne
    refine ⟨tmax, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨s, hts, hxs⟩
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxs⟩
    exact absurd hts (not_lt.mpr (Finset.le_max' S s hsS))

/-- Total Lebesgue volume of `⋃ t, D_t` equals `volume (boxUnion O)`. -/
theorem volume_biUnion_classDiff {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) :
    volume (⋃ t ∈ (Finset.univ : Finset (Fin P.numClasses)), classDiff P t) =
      volume (boxUnion O) := by
  rw [biUnion_classDiff_eq, P.volume_iUnion_classUnion_eq]

/-! ## Algorithm 2 Step 4–5 and Lemma 8 (`lem:kmp-quality`) -/

/-- Product sample space for Step 4 of Algorithm 2 across all `m` classes. -/
abbrev Step4Space (d m : ℕ) : Type :=
  Fin m → ClassSampleSpace d

/-- Independent product probability measure over all classes `t : Fin P.numClasses` at rate `p`. -/
noncomputable def kmpStep4Measure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (p : ℝ≥0) : Measure (Step4Space d P.numClasses) :=
  Measure.pi fun t : Fin P.numClasses ↦ classSampleMeasure P t p

instance instIsProbabilityMeasure_kmpStep4Measure {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (p : ℝ≥0) :
    IsProbabilityMeasure (kmpStep4Measure P p) := by
  unfold kmpStep4Measure; infer_instance

/-- Filtered per-class sample `S_t' := {x ∈ S_t : appears(x, i_t + 1) = false}`
(`main-arxiv.tex:615`). -/
noncomputable def kmpClassFilteredSample {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d)
    (t : Fin P.numClasses) (ω : ClassSampleSpace d) : Finset (Fin d → ℝ) :=
  (classPSample P inDS t ω).filter fun x ↦ !(appDS.query x (classEndIdx P t)).1

/-- Total filtered sample count `N := ∑_t |S_t'|` in Algorithm 2 (`main-arxiv.tex:617, 627`). -/
noncomputable def kmpStep4Count {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d)
    (ω : Step4Space d P.numClasses) : ℕ :=
  ∑ t : Fin P.numClasses, (kmpClassFilteredSample P appDS inDS t (ω t)).card

/-- Volume estimate `∑_t |S_t'| / p` output in Step 5 of Algorithm 2 (`main-arxiv.tex:617`). -/
noncomputable def kmpStep4Estimate {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d)
    (p : ℝ≥0) (ω : Step4Space d P.numClasses) : ℝ :=
  (kmpStep4Count P appDS inDS ω : ℝ) / (p : ℝ)

/-- Ratio formula for `kmpStep4Estimate`. -/
theorem kmpStep4Estimate_eq {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d)
    (p : ℝ≥0) (ω : Step4Space d P.numClasses) :
    kmpStep4Estimate P appDS inDS p ω = (kmpStep4Count P appDS inDS ω : ℝ) / (p : ℝ) := by rfl

/-- Exact step count of Step 4 of Algorithm 2: sampling each `S_t` via Lemma 3 plus querying
`appears(x, classEndIdx P t)` on every point `x ∈ S_t` (`main-arxiv.tex:612-616, 647`). -/
noncomputable def kmpStep4Steps {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d)
    (ω : Step4Space d P.numClasses) : ℕ :=
  ∑ t : Fin P.numClasses,
    (classPSampleSteps P inDS t (ω t) +
      ∑ x ∈ classPSample P inDS t (ω t), (appDS.query x (classEndIdx P t)).2)

private theorem isPSample_kmpClassFilteredSample {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {O : Fin n → Box d} (P : BoxClassPartition O) (t : Fin P.numClasses) (p : ℝ≥0) :
    IsPSample (classSampleMeasure P t p) (classDiff P t) p
      (kmpClassFilteredSample P (buildAppearsDS (orderedBoxes P)) (buildInClassDS P) t) := by
  classical
  rcases lem_p_sample d hd with ⟨_, _, hps⟩
  have hS := (hps n hn O P t p).1
  have hinter := hS.inter Set.sdiff_subset (measurableSet_classDiff P t)
  convert hinter using 1
  · rfl
  · ext ω x
    simp only [kmpClassFilteredSample, Finset.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ⟨hx, hqf⟩
      refine ⟨hx, hS.subset_set ω hx, fun hmem ↦ ?_⟩
      have hqt := (appears_classEndIdx_iff P x t).mpr hmem
      rw [hqf] at hqt; exact Bool.false_ne_true hqt
    · rintro ⟨hx, hxd⟩
      refine ⟨hx, ?_⟩
      cases hq : ((buildAppearsDS (orderedBoxes P)).query x (classEndIdx P t)).1 with
      | false => rfl
      | true => exact (hxd.2 ((appears_classEndIdx_iff P x t).mp hq)).elim

/-- Under `kmpStep4Measure P p`, the total filtered count `N = ∑_t |S_t'|` follows
`Pois(p · Vol(⋃ O_i))` (`main-arxiv.tex:627`). -/
theorem hasLaw_kmpStep4Count {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {O : Fin n → Box d} (P : BoxClassPartition O) (p : ℝ≥0) :
    HasLaw (kmpStep4Count P (buildAppearsDS (orderedBoxes P)) (buildInClassDS P))
      (poissonMeasure (p * (volume (boxUnion O)).toNNReal)) (kmpStep4Measure P p) := by
  classical
  let appDS := buildAppearsDS (orderedBoxes P)
  let inDS := buildInClassDS P
  let S_t : (t : Fin P.numClasses) → Step4Space d P.numClasses → Finset (Fin d → ℝ) :=
    fun t ω ↦ kmpClassFilteredSample P appDS inDS t (ω t)
  have hSt_single : ∀ t : Fin P.numClasses,
      IsPSample (classSampleMeasure P t p) (classDiff P t) p
        (kmpClassFilteredSample P appDS inDS t) :=
    fun t ↦ isPSample_kmpClassFilteredSample hd hn P t p
  have hSt_prod : ∀ t : Fin P.numClasses,
      IsPSample (kmpStep4Measure P p) (classDiff P t) p (S_t t) := fun t ↦ by
    refine ⟨fun ω x hx ↦ (hSt_single t).subset_set (ω t) hx, ?_⟩
    have hmp := measurePreserving_eval (fun s : Fin P.numClasses ↦ classSampleMeasure P s p) t
    have hmeasN : Measurable fun ω : ClassSampleSpace d ↦
        ∑ x ∈ kmpClassFilteredSample P appDS inDS t ω, Measure.dirac x :=
      (hSt_single t).isPoisson.measurable
    have hident : IdentDistrib
        (fun ω : ClassSampleSpace d ↦
          ∑ x ∈ kmpClassFilteredSample P appDS inDS t ω, Measure.dirac x)
        (fun ω : Step4Space d P.numClasses ↦ ∑ x ∈ S_t t ω, Measure.dirac x)
        (classSampleMeasure P t p) (kmpStep4Measure P p) := by
      refine ⟨hmeasN.aemeasurable, (hmeasN.comp (measurable_pi_apply t)).aemeasurable, ?_⟩
      change (classSampleMeasure P t p).map _ =
        (kmpStep4Measure P p).map ((fun ω ↦ ∑ x ∈ kmpClassFilteredSample P appDS inDS t ω,
          Measure.dirac x) ∘ (fun ω : Step4Space d P.numClasses ↦ ω t))
      rw [← Measure.map_map hmeasN (measurable_pi_apply t), kmpStep4Measure, hmp.map_eq]
    exact (hSt_single t).isPoisson.of_identDistrib (hmeasN.comp (measurable_pi_apply t)) hident
  have hind : iIndepFun (fun (t : (Finset.univ : Finset (Fin P.numClasses))) ω ↦
      ∑ x ∈ S_t t.1 ω, Measure.dirac x) (kmpStep4Measure P p) := by
    have hpi := iIndepFun_pi (μ := fun s : Fin P.numClasses ↦ classSampleMeasure P s p)
      (X := fun s ω ↦ ∑ x ∈ kmpClassFilteredSample P appDS inDS s ω, Measure.dirac x)
      (fun s ↦ (hSt_single s).isPoisson.measurable.aemeasurable)
    exact hpi.precomp Subtype.val_injective
  have hbi := IsPSample.biUnion_disjoint (I := (Finset.univ : Finset (Fin P.numClasses)))
    (fun t _ ↦ measurableSet_classDiff P t) (pairwiseDisjoint_classDiff P)
    (fun t _ ↦ hSt_prod t) hind
  have hU_meas : MeasurableSet (⋃ t ∈ (Finset.univ : Finset (Fin P.numClasses)), classDiff P t) :=
    MeasurableSet.biUnion (Finset.univ.countable_toSet) fun t _ ↦ measurableSet_classDiff P t
  have hU_fin : volume (⋃ t ∈ (Finset.univ : Finset (Fin P.numClasses)), classDiff P t) < ∞ := by
    rw [volume_biUnion_classDiff]; exact volume_boxUnion_lt_top O
  have hcard_law := hbi.hasLaw_card hU_meas hU_fin
  rw [volume_biUnion_classDiff] at hcard_law
  have hcard_eq : (fun ω : Step4Space d P.numClasses ↦
        ((Finset.univ : Finset (Fin P.numClasses)).biUnion fun t ↦ S_t t ω).card) =
      kmpStep4Count P appDS inDS := by
    funext ω
    have hpdisj :
        ((Finset.univ : Finset (Fin P.numClasses)) : Set (Fin P.numClasses)).PairwiseDisjoint
          (fun t ↦ S_t t ω) := fun s _ t _ hst ↦ Finset.disjoint_left.mpr fun x hxs hxt ↦
      Set.disjoint_left.mp
        (pairwiseDisjoint_classDiff P (Finset.mem_univ s) (Finset.mem_univ t) hst)
        ((hSt_prod s).subset_set ω hxs) ((hSt_prod t).subset_set ω hxt)
    exact Finset.card_biUnion hpdisj
  simpa only [hcard_eq] using hcard_law

/-- Measurability of `kmpStep4Count` under `Step4Space`. -/
theorem measurable_kmpStep4Count {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d) :
    Measurable (kmpStep4Count P appDS inDS) := by
  unfold kmpStep4Count
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have hfilt : (fun ω : ClassSampleSpace d ↦ (kmpClassFilteredSample P appDS inDS t ω).card) =
      fun ω ↦ ∑ x ∈ classPSample P inDS t ω,
        if (appDS.query x (classEndIdx P t)).1 = false then 1 else 0 := by
    funext ω
    simp only [kmpClassFilteredSample, Finset.card_filter, Bool.not_eq_true']
  have h1 : Measurable fun ω : ClassSampleSpace d ↦
      (kmpClassFilteredSample P appDS inDS t ω).card := by
    rw [hfilt]
    exact measurable_sum_classPSample P inDS t
      ((Measurable.of_discrete (f := fun b : Bool × ℕ ↦ if b.1 = false then 1 else 0)).comp
        (appDS.measurable_query (classEndIdx P t)))
  exact h1.comp (measurable_pi_apply t)

/-- **Lemma 8 (`lem:kmp-quality`, `main-arxiv.tex:621-635`)**: For `d ≥ 1`, `n ≥ 2`, `ε > 0`,
`V = kleeVolume O > 0`, and any crude estimate `0 < Vtilde ≤ 2 V`, setting
`p = 8 / (ε² Vtilde)`, Algorithm 2's Steps 4–5 output a `(1 + ε)`-approximation to `V` with
probability at least `3 / 4`. -/
theorem lem_kmp_quality {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {O : Fin n → Box d} (P : BoxClassPartition O)
    {ε Vtilde : ℝ} (hε : 0 < ε) (hVpos : 0 < kleeVolume O)
    (hVt_pos : 0 < Vtilde) (hVt_le : Vtilde ≤ 2 * kleeVolume O) :
    let p : ℝ≥0 := Real.toNNReal (8 / (ε ^ 2 * Vtilde))
    let appDS := buildAppearsDS (orderedBoxes P)
    let inDS := buildInClassDS P
    ENNReal.ofReal (3 / 4) ≤
      (kmpStep4Measure P p)
        {ω | IsEpsApprox ε (kleeVolume O) (kmpStep4Estimate P appDS inDS p ω)} := by
  dsimp only
  let p : ℝ≥0 := Real.toNNReal (8 / (ε ^ 2 * Vtilde))
  let appDS := buildAppearsDS (orderedBoxes P)
  let inDS := buildInClassDS P
  let μ := kmpStep4Measure P p
  let r : ℝ≥0 := p * (volume (boxUnion O)).toNNReal
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < 8 / (ε ^ 2 * Vtilde) := by positivity
    simpa [p, Real.coe_toNNReal _ this.le] using this
  have hp_eq : (p : ℝ) = 8 / (ε ^ 2 * Vtilde) := Real.coe_toNNReal _ (by positivity)
  have hr_eq : (r : ℝ) = (p : ℝ) * kleeVolume O := by
    rw [kleeVolume_eq_toReal]; exact NNReal.coe_mul _ _
  have hr_pos : (0 : ℝ) < (r : ℝ) := by rw [hr_eq]; positivity
  have hε2r : 4 ≤ ε ^ 2 * (r : ℝ) := by
    rw [hr_eq, hp_eq]
    have h1 : ε ^ 2 * (8 / (ε ^ 2 * Vtilde) * kleeVolume O) = 8 * kleeVolume O / Vtilde := by
      field_simp
    rw [h1, le_div_iff₀ hVt_pos]
    linarith
  have hN_law := hasLaw_kmpStep4Count hd hn P p
  let X : Step4Space d P.numClasses → ℝ := fun ω ↦ (kmpStep4Count P appDS inDS ω : ℝ)
  have hX_meas : Measurable X :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_kmpStep4Count P appDS inDS)
  have hX_law : HasLaw X ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) μ := by
    refine ⟨hX_meas.aemeasurable, ?_⟩
    change μ.map ((Nat.cast : ℕ → ℝ) ∘ kmpStep4Count P appDS inDS) = _
    rw [← Measure.map_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
      (measurable_kmpStep4Count P appDS inDS), hN_law.map_eq]
  have hMemLp : MemLp X 2 μ := by
    have hPois := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
    rw [← hX_law.map_eq] at hPois
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX_law.aemeasurable).mp hPois
  have hmean : μ[X] = (r : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hX_law
  have hvar : Var[X; μ] = (r : ℝ) :=
    TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hX_law
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hMemLp (c :=
    ε * (r : ℝ)) (by positivity)
  rw [hmean, hvar] at hcheb
  have hdiv_le : (r : ℝ) / (ε * (r : ℝ)) ^ 2 ≤ 1 / 4 := by
    have hden : 0 < (ε * (r : ℝ)) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have : (ε * (r : ℝ)) ^ 2 = (ε ^ 2 * (r : ℝ)) * (r : ℝ) := by ring
    rw [this]
    nlinarith
  let bad : Set (Step4Space d P.numClasses) := {ω | ε * (r : ℝ) ≤ |X ω - (r : ℝ)|}
  have hbad_le : μ bad ≤ ENNReal.ofReal (1 / 4) := hcheb.trans (ENNReal.ofReal_le_ofReal hdiv_le)
  have hbad_meas : MeasurableSet bad :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hX_meas.sub_const (r : ℝ)))
  have hsub : badᶜ ⊆ {ω | IsEpsApprox ε (kleeVolume O) (kmpStep4Estimate P appDS inDS p ω)} := by
    intro ω hω
    have hlt : |X ω - (r : ℝ)| < ε * (r : ℝ) := not_le.mp hω
    change IsEpsApprox ε (kleeVolume O) (kmpStep4Estimate P appDS inDS p ω)
    rw [isEpsApprox_iff, kmpStep4Estimate]
    change |X ω / (p : ℝ) - kleeVolume O| ≤ ε * kleeVolume O
    have hrew : X ω / (p : ℝ) - kleeVolume O = (X ω - (r : ℝ)) / (p : ℝ) := by
      rw [hr_eq]; field_simp
    rw [hrew, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    have : ε * kleeVolume O * (p : ℝ) = ε * (r : ℝ) := by rw [hr_eq]; ring
    linarith
  have hcompl : ENNReal.ofReal (3 / 4) ≤ μ badᶜ := by
    rw [prob_compl_eq_one_sub hbad_meas]
    have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 4) = ENNReal.ofReal (3 / 4) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
    rw [← h1]
    exact tsub_le_tsub_left hbad_le 1
  exact hcompl.trans (measure_mono hsub)

/-! ## Algorithm 2 Total Steps and Lemma 9 (`lem:kmp-time`) -/

/-- Step 1 sorting / classification step count (`O_d(n log n)`, `main-arxiv.tex:643`). -/
def kmpStep1Steps (d n : ℕ) : ℕ :=
  d * n * (Nat.clog 2 (n + 1) + 1) + 1

/-- Step 5 summation step count (`O(n)`, `main-arxiv.tex:657`). -/
def kmpStep5Steps (n : ℕ) : ℕ :=
  n + 1

/-- Exact step count of a full run of Algorithm 2 given Step 3 randomness `ω_c` and Step 4
randomness `ω_4` (`main-arxiv.tex:608-617, 643-658`). -/
noncomputable def kmpAlgoSteps {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d)
    (ω_c : CrudeSpace d n) (ω_4 : Step4Space d P.numClasses) : ℕ :=
  kmpStep1Steps d n + appDS.buildSteps + inDS.buildSteps +
    (algCrude (orderedBoxes P) appDS ω_c).2 +
    kmpStep4Steps P appDS inDS ω_4 + kmpStep5Steps n

/-- Decomposition of `kmpAlgoSteps` across Algorithm 2's five steps. -/
theorem kmpAlgoSteps_eq {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d)
    (ω_c : CrudeSpace d n) (ω_4 : Step4Space d P.numClasses) :
    kmpAlgoSteps P appDS inDS ω_c ω_4 =
      kmpStep1Steps d n + appDS.buildSteps + inDS.buildSteps +
        (algCrude (orderedBoxes P) appDS ω_c).2 +
        kmpStep4Steps P appDS inDS ω_4 + kmpStep5Steps n := by rfl

/-- Measurability of `kmpStep4Steps` as a real-valued random variable. -/
theorem measurable_kmpStep4Steps {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d) :
    Measurable fun ω : Step4Space d P.numClasses ↦ (kmpStep4Steps P appDS inDS ω : ℝ) := by
  have heq : (fun ω : Step4Space d P.numClasses ↦ (kmpStep4Steps P appDS inDS ω : ℝ)) =
      fun ω ↦ ∑ t : Fin P.numClasses,
        ((classPSampleSteps P inDS t (ω t) : ℝ) +
          ((∑ x ∈ classPSample P inDS t (ω t), (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ)) := by
    funext ω; simp [kmpStep4Steps]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have h1 := measurable_classPSampleSteps P inDS t
  have h2 : Measurable fun ω : ClassSampleSpace d ↦
      ((∑ x ∈ classPSample P inDS t ω, (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_sum_classPSample P inDS t
        ((Measurable.of_discrete (f := Prod.snd)).comp (appDS.measurable_query (classEndIdx P t))))
  exact (h1.add h2).comp (measurable_pi_apply t)

/-- Measurability of `kmpStep4Steps` as a `ℕ`-valued random variable. -/
theorem measurable_kmpStep4Steps_nat {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d) :
    Measurable (kmpStep4Steps P appDS inDS) := by
  intro s _
  have hpre : kmpStep4Steps P appDS inDS ⁻¹' s =
      (fun ω ↦ (kmpStep4Steps P appDS inDS ω : ℝ)) ⁻¹' ((Nat.cast : ℕ → ℝ) '' s) := by
    ext ω; simp [Set.mem_image]
  rw [hpre]
  exact measurable_kmpStep4Steps P appDS inDS ((Set.to_countable s).image _).measurableSet

/-- Integrability of `kmpAlgoSteps` in `ω_4` under `kmpStep4Measure P p`. -/
theorem integrable_kmpAlgoSteps {d n : ℕ} (hn : 2 ≤ n)
    {O : Fin n → Box d} (P : BoxClassPartition O) (p : ℝ≥0) (ω_c : CrudeSpace d n) :
    Integrable (fun ω_4 : Step4Space d P.numClasses ↦
      (kmpAlgoSteps P (buildAppearsDS (orderedBoxes P)) (buildInClassDS P) ω_c ω_4 : ℝ))
      (kmpStep4Measure P p) := by
  rcases lem_appears d with ⟨_, C_q1, _, hCq1_pos, happears⟩
  have hds1 := happears n hn (orderedBoxes P)
  let appDS := buildAppearsDS (orderedBoxes P)
  let inDS := buildInClassDS P
  have hsum_int : Integrable (fun ω_4 : Step4Space d P.numClasses ↦
      (kmpStep4Steps P appDS inDS ω_4 : ℝ)) (kmpStep4Measure P p) := by
    have heq : (fun ω_4 : Step4Space d P.numClasses ↦ (kmpStep4Steps P appDS inDS ω_4 : ℝ)) =
        fun ω_4 ↦ ∑ t : Fin P.numClasses,
          ((classPSampleSteps P inDS t (ω_4 t) : ℝ) +
            ((∑ x ∈ classPSample P inDS t (ω_4 t),
              (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ)) := by
      funext ω_4; simp [kmpStep4Steps]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun t _ ↦ Integrable.add ?_ ?_
    · exact integrable_comp_eval (μ := fun s : Fin P.numClasses ↦ classSampleMeasure P s p)
        (integrable_classPSampleSteps hn P t p)
    · have hmeas_app : Measurable fun ω : ClassSampleSpace d ↦
          ((∑ x ∈ classPSample P inDS t ω, (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ) :=
        (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          (measurable_sum_classPSample P inDS t
            ((Measurable.of_discrete (f := Prod.snd)).comp
              (appDS.measurable_query (classEndIdx P t))))
      have hint_single : Integrable (fun ω : ClassSampleSpace d ↦
          ((∑ x ∈ classPSample P inDS t ω, (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ))
          (classSampleMeasure P t p) := by
        refine ((integrable_fst_classSampleMeasure P t p).mul_const
            (C_q1 * (Real.logb 2 n) ^ (d + 1))).mono' hmeas_app.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_sum]
        have hlog_nn : 0 ≤ Real.logb 2 n :=
          Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
        calc ∑ x ∈ classPSample P inDS t ω, ((appDS.query x (classEndIdx P t)).2 : ℝ)
            ≤ ∑ _x ∈ classPSample P inDS t ω, (C_q1 * (Real.logb 2 n) ^ (d + 1)) :=
              Finset.sum_le_sum fun x _ ↦ (hds1.2 x (classEndIdx P t)).2
          _ = ((classPSample P inDS t ω).card : ℝ) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) := by
              simp
          _ ≤ (ω.1 : ℝ) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_classPSample_le P inDS t ω)
                (by positivity)
      exact integrable_comp_eval (μ := fun s : Fin P.numClasses ↦ classSampleMeasure P s p)
        hint_single
  have hrew : (fun ω_4 : Step4Space d P.numClasses ↦
        (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ)) =
      fun ω_4 ↦ ((kmpStep1Steps d n + appDS.buildSteps + inDS.buildSteps +
          (algCrude (orderedBoxes P) appDS ω_c).2 + kmpStep5Steps n : ℕ) : ℝ) +
        (kmpStep4Steps P appDS inDS ω_4 : ℝ) := by
    funext ω_4; unfold kmpAlgoSteps; push_cast; ring
  rw [hrew]
  exact (integrable_const _).add hsum_int

/-- **Lemma 9 (`lem:kmp-time`, `main-arxiv.tex:637-658`)**: For constant dimension `d ≥ 1`, there
exists `C_t(d) > 0` such that for all `n ≥ 2`, boxes `O : Fin n → Box d`, class partition `P`,
`ε > 0`, `V = kleeVolume O > 0`, crude estimate `Vtilde ≥ V / 2`, and any Step 3 realization `ω_c`,
Algorithm 2 runs in expected time `≤ C_t(d) · (n + 1 / ε²) · log₂^{2d+1}(n)`. -/
theorem lem_kmp_time (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ (n : ℕ) (_hn : 2 ≤ n) (O : Fin n → Box d) (P : BoxClassPartition O)
        (ε Vtilde : ℝ) (_hε : 0 < ε) (_hVpos : 0 < kleeVolume O)
        (_hVt_ge : kleeVolume O / 2 ≤ Vtilde) (ω_c : CrudeSpace d n),
        let p : ℝ≥0 := Real.toNNReal (8 / (ε ^ 2 * Vtilde))
        let appDS := buildAppearsDS (orderedBoxes P)
        let inDS := buildInClassDS P
        (∫ ω_4, (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ) ∂(kmpStep4Measure P p)) ≤
          C_t * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) := by
  rcases lem_appears d with ⟨C_b1, C_q1, hCb1_pos, hCq1_pos, happears⟩
  rcases lem_in_class d with ⟨C_b4, _, hCb4_pos, _, hinClass⟩
  rcases lem_crude d with ⟨C_crude, hCcrude_pos, hcrude⟩
  rcases lem_p_sample d hd with ⟨C_s, hCs_pos, hps⟩
  let C_n : ℝ := (6 * (d : ℝ) + 1) + C_b1 + C_b4 + C_crude + C_s + 2
  let C_eps : ℝ := (C_s + (3 : ℝ) ^ d * C_q1) * (2 : ℝ) ^ (3 * d + 5)
  refine ⟨max C_n C_eps, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro n hn O P ε Vtilde hε hVpos hVt_ge ω_c
  dsimp only
  let p : ℝ≥0 := Real.toNNReal (8 / (ε ^ 2 * Vtilde))
  let appDS := buildAppearsDS (orderedBoxes P)
  let inDS := buildInClassDS P
  have hVt_pos : 0 < Vtilde := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; norm_num; exact_mod_cast hn
  have hpow_le : (Real.logb 2 n) ^ (d + 1) ≤ (Real.logb 2 n) ^ (2 * d + 1) :=
    pow_le_pow_right₀ hlog1 (by omega)
  have hpow_pos : (1 : ℝ) ≤ (Real.logb 2 n) ^ (2 * d + 1) := one_le_pow₀ hlog1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hds1 := happears n hn (orderedBoxes P)
  have hds4 := hinClass n hn O P
  have hcr := (hcrude n hn (orderedBoxes P)).1 ω_c
  -- Deterministic cost bounds (Steps 1, 2, 3, 5).
  have hstep1 : (kmpStep1Steps d n : ℝ) ≤
      (6 * (d : ℝ) + 1) * (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) := by
    have hclog : ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) ≤ 6 * Real.logb 2 n := by
      have hmono : Nat.clog 2 (n + 1) + 1 ≤ Nat.clog 2 (4 * n + 1) + 1 :=
        Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
      exact le_trans (by exact_mod_cast hmono) (clog_four_mul_add_one_le_six_logb hn)
    have hlog_pow : Real.logb 2 n ≤ (Real.logb 2 n) ^ (2 * d + 1) := by
      calc Real.logb 2 n = (Real.logb 2 n) ^ 1 := (pow_one _).symm
        _ ≤ (Real.logb 2 n) ^ (2 * d + 1) := pow_le_pow_right₀ hlog1 (by omega)
    have h1le : (1 : ℝ) ≤ (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) :=
      one_le_mul_of_one_le_of_one_le hn1 hpow_pos
    simp only [kmpStep1Steps, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hmul : (d : ℝ) * (n : ℝ) * ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) ≤
        (d : ℝ) * (n : ℝ) * (6 * (Real.logb 2 n) ^ (2 * d + 1)) :=
      mul_le_mul_of_nonneg_left (hclog.trans (by linarith)) (by positivity)
    push_cast at hmul
    linarith
  have hstep2_1 : (appDS.buildSteps : ℝ) ≤ C_b1 * (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) :=
    hds1.1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hstep2_4 : (inDS.buildSteps : ℝ) ≤ C_b4 * (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) :=
    hds4.1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hstep3 : ((algCrude (orderedBoxes P) appDS ω_c).2 : ℝ) ≤
      C_crude * (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) :=
    hcr.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hstep5 : (kmpStep5Steps n : ℝ) ≤ 2 * (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) := by
    simp only [kmpStep5Steps, Nat.cast_add, Nat.cast_one]
    have h1le : (1 : ℝ) ≤ (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) :=
      one_le_mul_of_one_le_of_one_le hn1 hpow_pos
    have hnle : (n : ℝ) ≤ (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) :=
      le_mul_of_one_le_right (by positivity) hpow_pos
    linarith
  -- Step 4 expected cost per class `t`.
  have hper_class : ∀ t : Fin P.numClasses,
      ∫ ω_4, ((classPSampleSteps P inDS t (ω_4 t) : ℝ) +
          ((∑ x ∈ classPSample P inDS t (ω_4 t), (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ))
        ∂(kmpStep4Measure P p) ≤
      C_s * ((P.classes t).card : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) +
        (C_s + (3 : ℝ) ^ d * C_q1) * (p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1) := by
    intro t
    have hmeas_app : Measurable fun ω : ClassSampleSpace d ↦
        ((∑ x ∈ classPSample P inDS t ω, (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ) :=
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
        (measurable_sum_classPSample P inDS t
          ((Measurable.of_discrete (f := Prod.snd)).comp
            (appDS.measurable_query (classEndIdx P t))))
    have happ_pt : ∀ ω : ClassSampleSpace d,
        ((∑ x ∈ classPSample P inDS t ω, (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ) ≤
          (ω.1 : ℝ) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) := fun ω ↦ by
      rw [Nat.cast_sum]
      calc ∑ x ∈ classPSample P inDS t ω, ((appDS.query x (classEndIdx P t)).2 : ℝ)
          ≤ ∑ _x ∈ classPSample P inDS t ω, (C_q1 * (Real.logb 2 n) ^ (d + 1)) :=
            Finset.sum_le_sum fun x _ ↦ (hds1.2 x (classEndIdx P t)).2
        _ = ((classPSample P inDS t ω).card : ℝ) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) := by simp
        _ ≤ (ω.1 : ℝ) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_classPSample_le P inDS t ω)
              (by positivity)
    have hint_app_s : Integrable (fun ω : ClassSampleSpace d ↦
        ((∑ x ∈ classPSample P inDS t ω, (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ))
        (classSampleMeasure P t p) :=
      ((integrable_fst_classSampleMeasure P t p).mul_const _).mono'
        hmeas_app.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact happ_pt ω)
    have hint_samp_s := integrable_classPSampleSteps hn P t p
    rw [kmpStep4Measure, integral_add
      (integrable_comp_eval (μ := fun s : Fin P.numClasses ↦ classSampleMeasure P s p) hint_samp_s)
      (integrable_comp_eval (μ := fun s : Fin P.numClasses ↦ classSampleMeasure P s p) hint_app_s),
      integral_comp_eval (μ := fun s : Fin P.numClasses ↦ classSampleMeasure P s p) (i := t)
        hint_samp_s.aestronglyMeasurable,
      integral_comp_eval (μ := fun s : Fin P.numClasses ↦ classSampleMeasure P s p) (i := t)
        hint_app_s.aestronglyMeasurable]
    have hsamp_le := (hps n hn O P t p).2
    have hlog_max_le : Real.logb 2 (max (P.classes t).card 2 : ℕ) ≤
      (Real.logb 2 n) ^ (2 * d + 1) := by
      have hcard_le_n : (P.classes t).card ≤ n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hmax_le_n : (max (P.classes t).card 2 : ℕ) ≤ n := max_le hcard_le_n hn
      have hlog_mono : Real.logb 2 (max (P.classes t).card 2 : ℕ) ≤ Real.logb 2 n :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast hmax_le_n)
      calc Real.logb 2 (max (P.classes t).card 2 : ℕ)
          ≤ Real.logb 2 n := hlog_mono
        _ = (Real.logb 2 n) ^ 1 := (pow_one _).symm
        _ ≤ (Real.logb 2 n) ^ (2 * d + 1) := pow_le_pow_right₀ hlog1 (by omega)
    have happ_int_le :
        (∫ ω, ((∑ x ∈ classPSample P inDS t ω, (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ)
          ∂(classSampleMeasure P t p)) ≤
        (3 : ℝ) ^ d * C_q1 * (p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1) := by
      calc _ ≤ ∫ ω, (ω.1 : ℝ) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) ∂(classSampleMeasure P t p) :=
              integral_mono hint_app_s ((integrable_fst_classSampleMeasure P t p).mul_const _)
                happ_pt
        _ = ((p : ℝ) * (volume (gridUnion P t)).toReal) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) := by
              rw [integral_mul_const, integral_fst_classSampleMeasure]
        _ ≤ ((p : ℝ) * ((3 : ℝ) ^ d * P.classVol t)) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (volume_gridUnion_le P t) p.coe_nonneg) (by positivity)
        _ = (3 : ℝ) ^ d * C_q1 * (p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1) := by ring
    have hmul_c : C_s * ((P.classes t).card : ℝ) * Real.logb 2 (max (P.classes t).card 2 : ℕ) ≤
        C_s * ((P.classes t).card : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) :=
      mul_le_mul_of_nonneg_left hlog_max_le (by positivity)
    linarith
  -- Sum Step 4 over all classes `t` and apply Lemma 5 (`lem_quotient`).
  have hstep4_int :
      (∫ ω_4, (kmpStep4Steps P appDS inDS ω_4 : ℝ) ∂(kmpStep4Measure P p)) ≤
        C_s * (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) +
          C_eps * (1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) := by
    have heq4 : (fun ω_4 : Step4Space d P.numClasses ↦ (kmpStep4Steps P appDS inDS ω_4 : ℝ)) =
        fun ω_4 ↦ ∑ t : Fin P.numClasses,
          ((classPSampleSteps P inDS t (ω_4 t) : ℝ) +
            ((∑ x ∈ classPSample P inDS t (ω_4 t),
              (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ)) := by
      funext ω_4; simp [kmpStep4Steps]
    rw [heq4, integral_finsetSum Finset.univ fun t _ ↦ by
      refine Integrable.add
        (integrable_comp_eval (μ := fun s : Fin P.numClasses ↦ classSampleMeasure P s p)
          (integrable_classPSampleSteps hn P t p)) ?_
      have hmeas_app : Measurable fun ω : ClassSampleSpace d ↦
          ((∑ x ∈ classPSample P inDS t ω, (appDS.query x (classEndIdx P t)).2 : ℕ) : ℝ) :=
        (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          (measurable_sum_classPSample P inDS t
            ((Measurable.of_discrete (f := Prod.snd)).comp
              (appDS.measurable_query (classEndIdx P t))))
      refine integrable_comp_eval (μ := fun s : Fin P.numClasses ↦ classSampleMeasure P s p)
        (((integrable_fst_classSampleMeasure P t p).mul_const
            (C_q1 * (Real.logb 2 n) ^ (d + 1))).mono' hmeas_app.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ ?_))
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_sum]
      calc ∑ x ∈ classPSample P inDS t ω, ((appDS.query x (classEndIdx P t)).2 : ℝ)
          ≤ ∑ _x ∈ classPSample P inDS t ω, (C_q1 * (Real.logb 2 n) ^ (d + 1)) :=
            Finset.sum_le_sum fun x _ ↦ (hds1.2 x (classEndIdx P t)).2
        _ = ((classPSample P inDS t ω).card : ℝ) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) := by simp
        _ ≤ (ω.1 : ℝ) * (C_q1 * (Real.logb 2 n) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_classPSample_le P inDS t ω)
              (by positivity)]
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hper_class t
    rw [Finset.sum_add_distrib] at hsum_le
    have hcard_sum : (∑ t : Fin P.numClasses,
          C_s * ((P.classes t).card : ℝ) * (Real.logb 2 n) ^ (2 * d + 1)) ≤
        C_s * (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) := by
      have hfactor : (∑ t : Fin P.numClasses,
            C_s * ((P.classes t).card : ℝ) * (Real.logb 2 n) ^ (2 * d + 1)) =
          C_s * (∑ t : Fin P.numClasses, ((P.classes t).card : ℝ)) *
            (Real.logb 2 n) ^ (2 * d + 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfactor]
      have hsum_nat : (∑ t : Fin P.numClasses, ((P.classes t).card : ℝ)) ≤ (n : ℝ) := by
        exact_mod_cast P.sum_card_classes_le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_nat hCs_pos.le)
        (by positivity)
    have hvol_sum : (∑ t : Fin P.numClasses,
          (C_s + (3 : ℝ) ^ d * C_q1) * (p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1)) ≤
        C_eps * (1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) := by
      have hfactor : (∑ t : Fin P.numClasses,
            (C_s + (3 : ℝ) ^ d * C_q1) * (p : ℝ) * P.classVol t * (Real.logb 2 n) ^ (d + 1)) =
          (C_s + (3 : ℝ) ^ d * C_q1) * ((p : ℝ) * (∑ t : Fin P.numClasses, P.classVol t)) *
            (Real.logb 2 n) ^ (d + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hfactor]
      have hp_le : (p : ℝ) ≤ 16 / (ε ^ 2 * kleeVolume O) := by
        rw [Real.coe_toNNReal _ (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hq := lem_quotient hn O P
      have hp_vol : (p : ℝ) * (∑ t : Fin P.numClasses, P.classVol t) ≤
          (2 : ℝ) ^ (3 * d + 5) * (1 / ε ^ 2) * (Real.logb 2 n) ^ d := by
        have hsum_nn : 0 ≤ ∑ t : Fin P.numClasses, P.classVol t :=
          Finset.sum_nonneg fun t _ ↦ P.classVol_nonneg t
        calc (p : ℝ) * (∑ t : Fin P.numClasses, P.classVol t)
            ≤ (16 / (ε ^ 2 * kleeVolume O)) *
                ((2 : ℝ) ^ (3 * d + 1) * (Real.logb 2 n) ^ d * kleeVolume O) :=
              mul_le_mul hp_le hq hsum_nn (by positivity)
          _ = (2 : ℝ) ^ (3 * d + 5) * (1 / ε ^ 2) * (Real.logb 2 n) ^ d := by
              have h16 : (16 : ℝ) * (2 : ℝ) ^ (3 * d + 1) = (2 : ℝ) ^ (3 * d + 5) := by
                have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
                rw [this, ← pow_add]; ring_nf
              have hVne : kleeVolume O ≠ 0 := hVpos.ne'
              field_simp
              exact h16
      have hpow_comb : (Real.logb 2 n) ^ d * (Real.logb 2 n) ^ (d + 1) =
          (Real.logb 2 n) ^ (2 * d + 1) := by
        rw [← pow_add]; congr 1; omega
      calc (C_s + (3 : ℝ) ^ d * C_q1) * ((p : ℝ) * (∑ t : Fin P.numClasses, P.classVol t)) *
              (Real.logb 2 n) ^ (d + 1)
          ≤ (C_s + (3 : ℝ) ^ d * C_q1) *
              ((2 : ℝ) ^ (3 * d + 5) * (1 / ε ^ 2) * (Real.logb 2 n) ^ d) *
              (Real.logb 2 n) ^ (d + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp_vol (by positivity)) (by positivity)
        _ = C_eps * (1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) := by
            dsimp only [C_eps]
            calc _ = (C_s + (3 : ℝ) ^ d * C_q1) * (2 : ℝ) ^ (3 * d + 5) * (1 / ε ^ 2) *
                  ((Real.logb 2 n) ^ d * (Real.logb 2 n) ^ (d + 1)) := by ring
              _ = _ := by rw [hpow_comb]
    linarith
  -- Combine all 5 steps.
  have hrew : (fun ω_4 : Step4Space d P.numClasses ↦ (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ)) =
      fun ω_4 ↦ ((kmpStep1Steps d n + appDS.buildSteps + inDS.buildSteps +
          (algCrude (orderedBoxes P) appDS ω_c).2 + kmpStep5Steps n : ℕ) : ℝ) +
        (kmpStep4Steps P appDS inDS ω_4 : ℝ) := by
    funext ω_4; unfold kmpAlgoSteps; push_cast; ring
  have hstep4_integrable : Integrable (fun ω_4 : Step4Space d P.numClasses ↦
      (kmpStep4Steps P appDS inDS ω_4 : ℝ)) (kmpStep4Measure P p) := by
    have hfull := integrable_kmpAlgoSteps hn P p ω_c
    rw [hrew] at hfull
    convert hfull.sub (integrable_const ((kmpStep1Steps d n + appDS.buildSteps +
      inDS.buildSteps + (algCrude (orderedBoxes P) appDS ω_c).2 + kmpStep5Steps n : ℕ) : ℝ))
      using 1
    funext ω_4
    simp only [Pi.sub_apply, add_sub_cancel_left]
  rw [hrew, integral_add (integrable_const _) hstep4_integrable, integral_const,
    probReal_univ, one_smul]
  push_cast
  have hcomb_n :
      (kmpStep1Steps d n : ℝ) + (appDS.buildSteps : ℝ) + (inDS.buildSteps : ℝ) +
        ((algCrude (orderedBoxes P) appDS ω_c).2 : ℝ) + (kmpStep5Steps n : ℝ) +
        C_s * (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) ≤
      C_n * (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) := by
    dsimp only [C_n]; linarith
  have hnn1 : 0 ≤ (n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1) := by positivity
  have hnn2 : 0 ≤ (1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) := by positivity
  calc _ ≤ C_n * ((n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1)) +
          C_eps * ((1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1)) := by linarith
    _ ≤ max C_n C_eps * ((n : ℝ) * (Real.logb 2 n) ^ (2 * d + 1)) +
          max C_n C_eps * ((1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn1)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn2)
    _ = max C_n C_eps * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) := by ring

end Papers.arxiv_2410_00996
