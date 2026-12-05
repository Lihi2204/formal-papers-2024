module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "Compact
   majority-minority districts almost never exist", arXiv:2408.05832,
   https://arxiv.org/abs/2408.05832. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Normed.Module.FilledHull
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.Isoperimetric
import TauCeti.Topology.JordanCurve.Length

/-!
# Planar Jordan Domains and Polsby-Popper Compactness

Planar geometric foundations on `EuclideanSpace ℝ (Fin 2)` for the formalization of
Alexeev-Mixon (`arXiv:2408.05832v1`) under standard Lean axioms:

* Isometric and measure-preserving transport between `EuclideanSpace ℝ (Fin 2)` and `ℂ`,
  establishing that every bounded subset `D` whose frontier `C = frontier D` is a rectifiable
  Jordan curve satisfies `filledHull C \ C ⊆ D ⊆ filledHull C` (unless `D ⊆ C`), null
  measurability, the planar isoperimetric inequality `4π area(D) ≤ length(∂D)^2`, and the
  diameter-perimeter inequality `2 diam(D) ≤ length(∂D)`.
* The Polsby-Popper compactness score `polsbyPopper`, together with nonnegativity, upper bound
  `polsbyPopper D ≤ 1`, positivity on positive-area Jordan domains, and scale invariance under
  positive Euclidean dilations.
* Connectedness of open disks punctured by finitely many pairwise-disjoint interior closed disks
  (`isConnected_ball_sdiff_closedBalls`).

## Main declarations

* `Papers.«arxiv-2408.05832».R2`: ambient Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.«arxiv-2408.05832».four_pi_mul_volume_real_le_length_sq`: planar isoperimetric
  inequality for bounded domains with rectifiable Jordan frontier.
* `Papers.«arxiv-2408.05832».two_mul_diam_le_length`: perimeter lower bound `2 diam(D) ≤
  length(∂D)` for bounded domains with rectifiable Jordan frontier.
* `Papers.«arxiv-2408.05832».polsbyPopper`, `Papers.«arxiv-2408.05832».polsbyPopper_nonneg`,
  `Papers.«arxiv-2408.05832».polsbyPopper_le_one`, `Papers.«arxiv-2408.05832».polsbyPopper_pos`,
  `Papers.«arxiv-2408.05832».polsbyPopper_smul`.
* `Papers.«arxiv-2408.05832».isConnected_ball_sdiff_closedBalls`.

## Source correspondence

* `main.tex` (`arXiv:2408.05832v1`):
  - Section 1 (`\mathrm{PP}(D)` display, lines 41-49): `polsbyPopper`, `polsbyPopper_nonneg`,
    `polsbyPopper_le_one`, `polsbyPopper_smul`.

See `README.md#formalization-notes` for the Jordan-curve boundary note on planar voting
districts.
-/

public section

namespace Papers.arxiv_2408_05832

open Bornology MeasureTheory Metric Set
open scoped ENNReal Pointwise

/-- Canonical planar Euclidean space `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Planar Jordan Domains and Isometric Transport to `ℂ` -/

private noncomputable def toComplex : R2 ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma toComplex_symm_measurePreserving :
    MeasurePreserving toComplex.symm volume volume :=
  Complex.orthonormalBasisOneI.measurePreserving_measurableEquiv

private lemma isBounded_image_toComplex_iff {s : Set R2} :
    IsBounded (toComplex '' s) ↔ IsBounded s := by
  simp only [Metric.isBounded_iff, Set.forall_mem_image, toComplex.dist_map]

private lemma toComplex_image_frontier (D : Set R2) :
    toComplex '' frontier D = frontier (toComplex '' D) :=
  toComplex.toHomeomorph.image_frontier D

private lemma toComplex_image_filledHull (K : Set R2) :
    toComplex '' TauCeti.filledHull K = TauCeti.filledHull (toComplex '' K) := by
  ext z
  rw [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hxK : x ∈ K
    · exact TauCeti.subset_filledHull ⟨x, hxK, rfl⟩
    · rw [TauCeti.mem_filledHull_iff] at hx ⊢
      have hxKc : x ∈ Kᶜ := hxK
      have hcomp : toComplex '' Kᶜ = (toComplex '' K)ᶜ :=
        toComplex.toHomeomorph.image_compl K
      have hcc : connectedComponentIn (toComplex '' K)ᶜ (toComplex x) =
          toComplex '' connectedComponentIn Kᶜ x := by
        rw [← hcomp]
        exact (toComplex.toHomeomorph.image_connectedComponentIn hxKc).symm
      rw [hcc]
      exact isBounded_image_toComplex_iff.2 hx
  · intro hz
    refine ⟨toComplex.symm z, ?_, toComplex.apply_symm_apply z⟩
    by_cases hzK : toComplex.symm z ∈ K
    · exact TauCeti.subset_filledHull hzK
    · rw [TauCeti.mem_filledHull_iff] at hz ⊢
      have hzKc : toComplex.symm z ∈ Kᶜ := hzK
      have hcomp : toComplex '' Kᶜ = (toComplex '' K)ᶜ :=
        toComplex.toHomeomorph.image_compl K
      have hcc : toComplex '' connectedComponentIn Kᶜ (toComplex.symm z) =
          connectedComponentIn (toComplex '' K)ᶜ z := by
        rw [← hcomp]
        simpa using toComplex.toHomeomorph.image_connectedComponentIn hzKc
      rw [← hcc] at hz
      exact isBounded_image_toComplex_iff.1 hz

/-- A planar set whose 1-dimensional Hausdorff measure is finite has 2-dimensional Lebesgue
measure zero. -/
theorem volume_eq_zero_of_hausdorffMeasure_one_ne_top {C : Set R2} (hfin : μH[1] C ≠ ∞) :
    volume C = 0 := by
  have h2 : μH[((2 : ℕ) : ℝ)] C = 0 := by
    rcases Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < ((2 : ℕ) : ℝ)) C with
      h0 | htop
    · exact h0
    · exact False.elim (hfin htop)
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    Measure.euclideanHausdorffMeasure_def 2, smul_apply, h2, smul_zero]

/-- For a bounded planar set `D : Set R2` whose frontier `C = frontier D` is a Jordan curve,
either `D ⊆ C` or `TauCeti.filledHull C \ C ⊆ D ⊆ TauCeti.filledHull C`. -/
theorem subset_frontier_or_filledHull_sdiff_subset {D : Set R2}
    (hbdd : IsBounded D) (hJ : TauCeti.IsJordanCurve (frontier D)) :
    D ⊆ frontier D ∨
      (TauCeti.filledHull (frontier D) \ frontier D ⊆ D ∧ D ⊆ TauCeti.filledHull (frontier D)) := by
  let D' : Set ℂ := toComplex '' D
  let C' : Set ℂ := frontier D'
  have hC' : C' = toComplex '' frontier D := (toComplex_image_frontier D).symm
  have hJ' : TauCeti.IsJordanCurve C' := by
    rw [hC']
    exact hJ.image_homeomorph toComplex.toHomeomorph
  have hbdd' : IsBounded D' := isBounded_image_toComplex_iff.2 hbdd
  have hD'_sub_filled : D' ⊆ TauCeti.filledHull C' :=
    TauCeti.subset_filledHull_of_frontier_subset hbdd' subset_rfl
  have hD_sub_filled : D ⊆ TauCeti.filledHull (frontier D) := by
    intro x hx
    have hx' : toComplex x ∈ TauCeti.filledHull C' := hD'_sub_filled ⟨x, hx, rfl⟩
    rw [hC', ← toComplex_image_filledHull] at hx'
    rcases hx' with ⟨y, hy, hyx⟩
    exact (toComplex.injective hyx) ▸ hy
  by_cases hne : (D' \ C').Nonempty
  · right
    refine ⟨?_, hD_sub_filled⟩
    obtain ⟨w, hwD, hwC⟩ := hne
    have hw_int : w ∈ interior D' := by
      rw [← self_sdiff_frontier]
      exact ⟨hwD, hwC⟩
    have hcomp : connectedComponentIn C'ᶜ w ⊆ interior D' := by
      have hU : IsOpen (interior D') := isOpen_interior
      have hV : IsOpen (closure D')ᶜ := isClosed_closure.isOpen_compl
      have hdisj : Disjoint (interior D') (closure D')ᶜ :=
        disjoint_compl_right.mono_left interior_subset_closure
      have hunion : connectedComponentIn C'ᶜ w ⊆ interior D' ∪ (closure D')ᶜ := by
        intro z hz
        have hzC : z ∉ frontier D' := connectedComponentIn_subset _ _ hz
        by_cases hzc : z ∈ closure D'
        · left
          by_contra hzi
          exact hzC ⟨hzc, hzi⟩
        · exact Or.inr hzc
      exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hdisj hunion
        ⟨w, mem_connectedComponentIn hwC, hw_int⟩
    have hfill_eq : TauCeti.filledHull C' \ C' = connectedComponentIn C'ᶜ w :=
      hJ'.filledHull_sdiff_eq_connectedComponentIn ⟨hD'_sub_filled hwD, hwC⟩
    intro x hx
    have hx' : toComplex x ∈ TauCeti.filledHull C' \ C' := by
      rw [hC', ← toComplex_image_filledHull]
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      exact hx.2 ((toComplex.injective hyx) ▸ hy)
    rw [hfill_eq] at hx'
    have hmem : toComplex x ∈ D' := interior_subset (hcomp hx')
    rcases hmem with ⟨y, hy, hyx⟩
    exact (toComplex.injective hyx) ▸ hy
  · left
    intro x hx
    by_contra hnx
    exact hne ⟨toComplex x, ⟨x, hx, rfl⟩, fun hxC ↦ hnx (by
      rw [hC'] at hxC
      rcases hxC with ⟨y, hy, hyx⟩
      exact (toComplex.injective hyx) ▸ hy)⟩

/-- Every bounded planar set `D : Set R2` with rectifiable Jordan frontier is null-measurable
with respect to Lebesgue measure. -/
theorem nullMeasurableSet_of_isJordanCurve_frontier {D : Set R2}
    (hbdd : IsBounded D) (hJ : TauCeti.IsJordanCurve (frontier D))
    (hfin : μH[1] (frontier D) ≠ ∞) : NullMeasurableSet D volume := by
  have hvol0 : volume (frontier D) = 0 := volume_eq_zero_of_hausdorffMeasure_one_ne_top hfin
  rcases subset_frontier_or_filledHull_sdiff_subset hbdd hJ with hsub | ⟨hlo, hhi⟩
  · exact NullMeasurableSet.of_null (measure_mono_null hsub hvol0)
  · have hopen : IsOpen (TauCeti.filledHull (frontier D) \ frontier D) := by
      have him : toComplex '' (TauCeti.filledHull (frontier D) \ frontier D) =
          TauCeti.filledHull (toComplex '' frontier D) \ (toComplex '' frontier D) := by
        rw [← toComplex_image_filledHull, Set.image_sdiff toComplex.injective]
      have hJc : TauCeti.IsJordanCurve (toComplex '' frontier D) :=
        hJ.image_homeomorph toComplex.toHomeomorph
      have ho' := hJc.isClosed.isOpen_filledHull_sdiff
      rw [← him] at ho'
      exact (toComplex.toHomeomorph.isOpen_image).1 ho'
    have hdiff : symmDiff D (TauCeti.filledHull (frontier D) \ frontier D) ⊆ frontier D := by
      intro x hx
      rcases hx with ⟨hxD, hxn⟩ | ⟨hxF, hxn⟩
      · by_contra hxfr
        exact hxn ⟨hhi hxD, hxfr⟩
      · exact False.elim (hxn (hlo hxF))
    exact hopen.measurableSet.nullMeasurableSet.congr
      (ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ hdiff (Or.inr hx)) hvol0,
        measure_mono_null (fun x hx ↦ hdiff (Or.inl hx)) hvol0⟩)

/-- For a bounded planar set `D : Set R2` with rectifiable Jordan frontier and positive area,
`volume D = volume (TauCeti.filledHull (frontier D) \ frontier D)`. -/
theorem volume_eq_filledHull_sdiff_of_pos {D : Set R2}
    (hbdd : IsBounded D) (hJ : TauCeti.IsJordanCurve (frontier D))
    (hfin : μH[1] (frontier D) ≠ ∞) (hpos : 0 < volume D) :
    volume D = volume (TauCeti.filledHull (frontier D) \ frontier D) := by
  have hvol0 : volume (frontier D) = 0 := volume_eq_zero_of_hausdorffMeasure_one_ne_top hfin
  rcases subset_frontier_or_filledHull_sdiff_subset hbdd hJ with hsub | ⟨hlo, hhi⟩
  · exact False.elim (hpos.ne' (measure_mono_null hsub hvol0))
  · refine le_antisymm ?_ (measure_mono hlo)
    calc volume D ≤ volume ((TauCeti.filledHull (frontier D) \ frontier D) ∪ frontier D) :=
          measure_mono fun x hx ↦ by
            by_cases h : x ∈ frontier D
            · exact Or.inr h
            · exact Or.inl ⟨hhi hx, h⟩
      _ ≤ volume (TauCeti.filledHull (frontier D) \ frontier D) + volume (frontier D) :=
          measure_union_le _ _
      _ = volume (TauCeti.filledHull (frontier D) \ frontier D) := by rw [hvol0, add_zero]

/-- **Planar isoperimetric inequality** for any bounded set `D : Set R2` with rectifiable Jordan
frontier: `4 * π * volume.real D ≤ (μH[1] (frontier D)).toReal ^ 2`. -/
theorem four_pi_mul_volume_real_le_length_sq {D : Set R2}
    (hbdd : IsBounded D) (hJ : TauCeti.IsJordanCurve (frontier D))
    (hfin : μH[1] (frontier D) ≠ ∞) :
    4 * Real.pi * volume.real D ≤ (μH[1] (frontier D)).toReal ^ 2 := by
  rcases eq_or_ne (volume D) 0 with h0 | hne0
  · simp only [measureReal_def, h0, ENNReal.toReal_zero, mul_zero]
    exact sq_nonneg _
  · have hpos : 0 < volume D := pos_iff_ne_zero.2 hne0
    have hvol : volume D = volume (TauCeti.filledHull (frontier D) \ frontier D) :=
      volume_eq_filledHull_sdiff_of_pos hbdd hJ hfin hpos
    have hJ' : TauCeti.IsJordanCurve (toComplex '' frontier D) :=
      hJ.image_homeomorph toComplex.toHomeomorph
    have hlen : μH[1] (toComplex '' frontier D) = μH[1] (frontier D) :=
      toComplex.isometry.hausdorffMeasure_image (Or.inl zero_le_one) _
    have hfin' : μHE[1] (toComplex '' frontier D) ≠ ∞ := by
      rw [Measure.euclideanHausdorffMeasure_one, hlen]
      exact hfin
    have hiso := hJ'.four_pi_mul_volume_real_filledHull_sdiff_le hfin'
    rw [Measure.euclideanHausdorffMeasure_one, hlen] at hiso
    have him_open : IsOpen (TauCeti.filledHull (toComplex '' frontier D) \
        (toComplex '' frontier D)) := hJ'.isClosed.isOpen_filledHull_sdiff
    have him_eq : toComplex '' (TauCeti.filledHull (frontier D) \ frontier D) =
        TauCeti.filledHull (toComplex '' frontier D) \ (toComplex '' frontier D) := by
      rw [← toComplex_image_filledHull, Set.image_sdiff toComplex.injective]
    have him : TauCeti.filledHull (toComplex '' frontier D) \ (toComplex '' frontier D) =
        toComplex.symm ⁻¹' (TauCeti.filledHull (frontier D) \ frontier D) := by
      rw [← him_eq]
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rwa [← hxz, toComplex.symm_apply_apply],
        fun hz ↦ ⟨toComplex.symm z, hz, toComplex.apply_symm_apply z⟩⟩
    have him_vol : volume (TauCeti.filledHull (toComplex '' frontier D) \
        (toComplex '' frontier D)) =
        volume (TauCeti.filledHull (frontier D) \ frontier D) := by
      rw [him]
      have hmeas : MeasurableSet (TauCeti.filledHull (frontier D) \ frontier D) := by
        have him2 : TauCeti.filledHull (frontier D) \ frontier D =
            toComplex ⁻¹' (TauCeti.filledHull (toComplex '' frontier D) \
              (toComplex '' frontier D)) := by
          rw [← him_eq, Set.preimage_image_eq _ toComplex.injective]
        rw [him2]
        exact him_open.measurableSet.preimage toComplex.continuous.measurable
      exact toComplex_symm_measurePreserving.measure_preimage hmeas.nullMeasurableSet
    simpa only [measureReal_def, hvol, ← him_vol] using hiso

/-- The length `(μH[1] (frontier D)).toReal` of the rectifiable Jordan frontier of a bounded set
`D` is at least `2 * Metric.diam D`. -/
theorem two_mul_diam_le_length {D : Set R2}
    (hbdd : IsBounded D) (hJ : TauCeti.IsJordanCurve (frontier D))
    (hfin : μH[1] (frontier D) ≠ ∞) :
    2 * Metric.diam D ≤ (μH[1] (frontier D)).toReal := by
  have hD_sub : D ⊆ TauCeti.filledHull (frontier D) := by
    rcases subset_frontier_or_filledHull_sdiff_subset hbdd hJ with hsub | ⟨_, hhi⟩
    · exact hsub.trans TauCeti.subset_filledHull
    · exact hhi
  have hdiam_le : Metric.diam D ≤ Metric.diam (frontier D) :=
    TauCeti.diam_le_diam_of_subset_filledHull hJ.isCompact.isBounded hD_sub
  have hed : 2 * ediam (frontier D) ≤ μH[1] (frontier D) :=
    hJ.two_mul_ediam_le_hausdorffMeasure
  have htoReal := ENNReal.toReal_mono hfin hed
  rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at htoReal
  have hdiam_eq : (ediam (frontier D)).toReal = Metric.diam (frontier D) := rfl
  linarith

/-- The 1-dimensional Hausdorff measure of a Jordan curve in `R2` is strictly positive and finite
when `μH[1] C ≠ ∞`. -/
theorem length_pos_of_isJordanCurve {C : Set R2}
    (hJ : TauCeti.IsJordanCurve C) (hfin : μH[1] C ≠ ∞) :
    0 < (μH[1] C).toReal :=
  ENNReal.toReal_pos hJ.hausdorffMeasure_pos.ne' hfin

/-! ### 2. Polsby-Popper Compactness Score -/

/-- The **Polsby-Popper score** of a planar region `D : Set R2`:
`4 * π * area(D) / length(∂D)^2`, where `area(D) = volume.real D` and
`length(∂D) = (μH[1] (frontier D)).toReal`. -/
noncomputable def polsbyPopper (D : Set R2) : ℝ :=
  4 * Real.pi * volume.real D / (μH[1] (frontier D)).toReal ^ 2

/-- Definitional formula for `polsbyPopper`. -/
theorem polsbyPopper_def (D : Set R2) :
    polsbyPopper D = 4 * Real.pi * volume.real D / (μH[1] (frontier D)).toReal ^ 2 := by
  rfl

/-- The Polsby-Popper score is always nonnegative. -/
theorem polsbyPopper_nonneg (D : Set R2) : 0 ≤ polsbyPopper D := by
  rw [polsbyPopper_def]
  exact div_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (sq_nonneg _)

/-- By the planar isoperimetric inequality, every bounded set `D : Set R2` with rectifiable
Jordan frontier has `polsbyPopper D ≤ 1`. -/
theorem polsbyPopper_le_one {D : Set R2}
    (hbdd : IsBounded D) (hJ : TauCeti.IsJordanCurve (frontier D))
    (hfin : μH[1] (frontier D) ≠ ∞) : polsbyPopper D ≤ 1 := by
  have hL : 0 < (μH[1] (frontier D)).toReal := length_pos_of_isJordanCurve hJ hfin
  rw [polsbyPopper_def, div_le_one (sq_pos_of_pos hL)]
  exact four_pi_mul_volume_real_le_length_sq hbdd hJ hfin

/-- A bounded set `D : Set R2` with rectifiable Jordan frontier and positive area has strictly
positive Polsby-Popper score. -/
theorem polsbyPopper_pos {D : Set R2}
    (hbdd : IsBounded D) (hJ : TauCeti.IsJordanCurve (frontier D))
    (hfin : μH[1] (frontier D) ≠ ∞) (hpos : 0 < volume D) :
    0 < polsbyPopper D := by
  have hL : 0 < (μH[1] (frontier D)).toReal := length_pos_of_isJordanCurve hJ hfin
  have hV : 0 < volume.real D := ENNReal.toReal_pos hpos.ne' hbdd.measure_lt_top.ne
  rw [polsbyPopper_def]
  exact div_pos (mul_pos (by positivity) hV) (sq_pos_of_pos hL)

/-- The Polsby-Popper score is invariant under positive Euclidean dilations. -/
theorem polsbyPopper_smul {r : ℝ} (hr : 0 < r) (D : Set R2) :
    polsbyPopper (r • D) = polsbyPopper D := by
  have hne : r ≠ 0 := hr.ne'
  have hvol : volume.real (r • D) = r ^ 2 * volume.real D := by
    rw [measureReal_def, Measure.addHaar_smul volume r D, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_pow,
      abs_of_pos hr, ← measureReal_def]
  have hfr : frontier (r • D) = r • frontier D :=
    (Homeomorph.smulOfNeZero r hne).image_frontier D |>.symm
  have hlen : (μH[1] (frontier (r • D))).toReal = r * (μH[1] (frontier D)).toReal := by
    rw [hfr, Measure.hausdorffMeasure_smul₀ zero_le_one hne (frontier D),
      NNReal.rpow_one, ENNReal.toReal_smul, NNReal.smul_def, coe_nnNorm,
      Real.norm_eq_abs, abs_of_pos hr, smul_eq_mul]
  rw [polsbyPopper_def, polsbyPopper_def, hvol, hlen]
  have hden : (r * (μH[1] (frontier D)).toReal) ^ 2 =
      r ^ 2 * (μH[1] (frontier D)).toReal ^ 2 := by ring
  rw [hden]
  by_cases hL0 : (μH[1] (frontier D)).toReal = 0
  · simp [hL0]
  · field_simp [hne, hL0]

/-! ### 3. Connectedness of Punctured Open Disks -/

/-- Removing finitely many pairwise-disjoint closed disks contained in an open disk
`Metric.ball 0 R` in `R2` leaves a connected open set. -/
theorem isConnected_ball_sdiff_closedBalls {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (Q : Finset R2)
    (hQ_sub : ∀ z ∈ Q, Metric.closedBall z ε ⊆ Metric.ball (0 : R2) R)
    (hQ_disj : (Q : Set R2).PairwiseDisjoint (fun z ↦ Metric.closedBall z ε)) :
    IsConnected (Metric.ball (0 : R2) R \ ⋃ z ∈ Q, Metric.closedBall z ε) := by
  classical
  let D : Set R2 := Metric.ball (0 : R2) R \ ⋃ z ∈ Q, Metric.closedBall z ε
  have hz_rad : ∀ z ∈ Q, ‖z‖ + ε < R := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      let w : R2 := toComplex.symm (ε : ℂ)
      have hw_norm : ‖w‖ = ε := by
        simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      have hw_mem : w ∈ Metric.closedBall (0 : R2) ε := by
        rw [Metric.mem_closedBall, dist_zero_right, hw_norm]
      have hw_ball := Metric.mem_ball.1 (hQ_sub 0 hz hw_mem)
      rw [dist_zero_right, hw_norm] at hw_ball
      simpa using hw_ball
    · have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      let w : R2 := (1 + ε / ‖z‖) • z
      have hw_sub : w - z = (ε / ‖z‖) • z := by
        dsimp [w]
        rw [add_smul, one_smul, add_sub_cancel_left]
      have hw_dist : dist w z = ε := by
        rw [dist_eq_norm, hw_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε hzn)]
        field_simp [hzn.ne']
      have hw_mem : w ∈ Metric.closedBall z ε := Metric.mem_closedBall.2 hw_dist.le
      have hw_ball := Metric.mem_ball.1 (hQ_sub z hz hw_mem)
      rw [dist_zero_right] at hw_ball
      have hw_norm : ‖w‖ = ‖z‖ + ε := by
        dsimp [w]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp [hzn.ne']
      linarith
  have hQ_sep : ∀ z₁ ∈ Q, ∀ z₂ ∈ Q, z₁ ≠ z₂ → 2 * ε < dist z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ hne
    by_contra hle
    rw [not_lt] at hle
    let m : R2 := (1 / 2 : ℝ) • (z₁ + z₂)
    have hm1 : dist m z₁ ≤ ε := by
      have hsub : m - z₁ = (1 / 2 : ℝ) • (z₂ - z₁) := by dsimp [m]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        ← dist_eq_norm, dist_comm]
      linarith
    have hm2 : dist m z₂ ≤ ε := by
      have hsub : m - z₂ = (1 / 2 : ℝ) • (z₁ - z₂) := by dsimp [m]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        ← dist_eq_norm]
      linarith
    exact Set.disjoint_left.1 (hQ_disj hz₁ hz₂ hne) (Metric.mem_closedBall.2 hm1)
      (Metric.mem_closedBall.2 hm2)
  have hD_ne : D.Nonempty := by
    let R₀ : ℝ := if hne : Q.Nonempty then Q.sup' hne (fun z ↦ ‖z‖ + ε) else 0
    have hR₀_nn : 0 ≤ R₀ := by
      dsimp [R₀]
      split_ifs with hne
      · obtain ⟨z₀, hz₀⟩ := hne
        exact le_trans (by positivity) (Finset.le_sup' (fun z ↦ ‖z‖ + ε) hz₀)
      · exact le_rfl
    have hR₀_lt : R₀ < R := by
      dsimp [R₀]
      split_ifs with hne
      · rw [Finset.sup'_lt_iff]
        exact hz_rad
      · exact hR
    let ρ : ℝ := (R₀ + R) / 2
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    have hρ_lt : ρ < R := by dsimp [ρ]; linarith
    let w : R2 := toComplex.symm (ρ : ℂ)
    have hw_norm : ‖w‖ = ρ := by
      simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
    refine ⟨w, Metric.mem_ball.2 (by rw [dist_zero_right, hw_norm]; exact hρ_lt), ?_⟩
    rw [Set.mem_iUnion₂]
    rintro ⟨z, hzQ, hwz⟩
    have hz_le : ‖z‖ + ε ≤ R₀ := by
      dsimp [R₀]
      split_ifs with hne
      · exact Finset.le_sup' (fun z ↦ ‖z‖ + ε) hzQ
      · exact False.elim (hne ⟨z, hzQ⟩)
    have hsub : ‖w‖ - ‖z‖ ≤ dist w z := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le w z
    dsimp [ρ] at hw_norm
    linarith [Metric.mem_closedBall.1 hwz]
  let δ₁ : ℝ := if hne : Q.Nonempty then Q.inf' hne (fun z ↦ R - (‖z‖ + ε)) else 1
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro z hz
      linarith [hz_rad z hz]
    · exact one_pos
  let pairs : Finset (R2 × R2) := (Q ×ˢ Q).filter (fun p ↦ p.1 ≠ p.2)
  let δ₂ : ℝ := if hp : pairs.Nonempty then pairs.inf' hp (fun p ↦ dist p.1 p.2 - 2 * ε) else 1
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]
    split_ifs with hp
    · rw [Finset.lt_inf'_iff]
      rintro ⟨z₁, z₂⟩ hp_mem
      rw [Finset.mem_filter, Finset.mem_product] at hp_mem
      linarith [hQ_sep z₁ hp_mem.1.1 z₂ hp_mem.1.2 hp_mem.2]
    · exact one_pos
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let r : ℝ := ε + δ / 2
  have hε_lt_r : ε < r := by dsimp [r]; linarith
  have hr_ball : ∀ z ∈ Q, Metric.ball z r ⊆ Metric.ball (0 : R2) R := by
    intro z hz x hx
    have hδ_le : δ ≤ R - (‖z‖ + ε) := by
      refine (min_le_left _ _).trans ?_
      dsimp [δ₁]
      split_ifs with hne
      · exact Finset.inf'_le _ hz
      · exact False.elim (hne ⟨z, hz⟩)
    have hx_dist : dist x z < r := Metric.mem_ball.1 hx
    have htri : dist x 0 ≤ dist x z + ‖z‖ := by
      simpa [dist_zero_right] using dist_triangle x z 0
    rw [Metric.mem_ball]
    dsimp [r] at hx_dist
    linarith
  have hr_disj : ∀ z₁ ∈ Q, ∀ z₂ ∈ Q, z₁ ≠ z₂ →
      Disjoint (Metric.ball z₁ r) (Metric.ball z₂ r) := by
    intro z₁ hz₁ z₂ hz₂ hne
    have hδ_le : δ ≤ dist z₁ z₂ - 2 * ε := by
      refine (min_le_right _ _).trans ?_
      have hp_mem : (z₁, z₂) ∈ pairs :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz₁, hz₂⟩, hne⟩
      dsimp [δ₂]
      split_ifs with hp
      · exact Finset.inf'_le _ hp_mem
      · exact False.elim (hp ⟨(z₁, z₂), hp_mem⟩)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 := Metric.mem_ball.1 hx₁
    have h2 := Metric.mem_ball.1 hx₂
    have htri : dist z₁ z₂ ≤ dist z₁ x + dist x z₂ := dist_triangle z₁ x z₂
    rw [dist_comm z₁ x] at htri
    dsimp [r] at h1 h2
    linarith
  let Ann : R2 → Set R2 := fun z ↦ Metric.ball z r \ Metric.closedBall z ε
  have hAnn_sub : ∀ z ∈ Q, Ann z ⊆ D := by
    intro z hz x hx
    refine ⟨hr_ball z hz hx.1, ?_⟩
    rw [Set.mem_iUnion₂]
    rintro ⟨z', hz', hxz'⟩
    by_cases hzz' : z = z'
    · subst hzz'
      exact hx.2 hxz'
    · have hball' : x ∈ Metric.ball z' r := Metric.closedBall_subset_ball hε_lt_r hxz'
      exact Set.disjoint_left.1 (hr_disj z hz z' hz' hzz') hx.1 hball'
  have hAnn_preconn : ∀ z : R2, IsPreconnected (Ann z) := by
    intro z
    let g : ℝ × ℝ → R2 :=
      fun p ↦ z + toComplex.symm ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
    have hg_cont : Continuous g := by
      refine continuous_const.add (toComplex.symm.continuous.comp ?_)
      exact Complex.continuous_ofReal.comp continuous_fst |>.mul
        (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp)
    have himg : g '' (Ioo ε r ×ˢ (univ : Set ℝ)) = Ann z := by
      ext x
      rw [Set.mem_image]
      constructor
      · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, _⟩, rfl⟩
        have hρ_pos : 0 < ρ := hε.trans hρ1
        have hdist : dist (g (ρ, θ)) z = ρ := by
          dsimp [g]
          rw [dist_self_add_left, toComplex.symm.norm_map, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨Metric.mem_ball.2 (by rw [hdist]; exact hρ2),
          fun hx ↦ absurd (by rw [← hdist]; exact Metric.mem_closedBall.1 hx) (not_le.2 hρ1)⟩
      · intro hx
        have h1 : dist x z < r := Metric.mem_ball.1 hx.1
        have h2 : ε < dist x z := not_le.1 (mt Metric.mem_closedBall.2 hx.2)
        let ρ : ℝ := dist x z
        let ζ : ℂ := toComplex (x - z)
        have hζ_norm : ‖ζ‖ = ρ := by
          dsimp [ζ, ρ]
          rw [toComplex.norm_map, dist_eq_norm]
        refine ⟨(ρ, ζ.arg), ⟨⟨h2, h1⟩, mem_univ _⟩, ?_⟩
        dsimp [g]
        rw [← hζ_norm, Complex.norm_mul_exp_arg_mul_I, toComplex.symm_apply_apply,
          add_sub_cancel]
    rw [← himg]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image g hg_cont.continuousOn
  have hD_open : IsOpen D :=
    Metric.isOpen_ball.sdiff (Q.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall)
  refine ⟨hD_ne, fun U V hU hV hDUV hDU hDV ↦ ?_⟩
  by_contra hUV
  rw [Set.not_nonempty_iff_eq_empty] at hUV
  let U₀ : Set R2 := U ∩ D
  let V₀ : Set R2 := V ∩ D
  have hU₀_open : IsOpen U₀ := hU.inter hD_open
  have hV₀_open : IsOpen V₀ := hV.inter hD_open
  have hdisj₀ : Disjoint U₀ V₀ := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    have hx_mem : x ∈ D ∩ (U ∩ V) := ⟨hxU.2, hxU.1, hxV.1⟩
    rw [hUV] at hx_mem
    exact hx_mem
  let Q₁ := Q.filter (fun z ↦ (Ann z ∩ U₀).Nonempty)
  let Q₂ := Q.filter (fun z ↦ ¬ (Ann z ∩ U₀).Nonempty)
  let U' : Set R2 := U₀ ∪ ⋃ z ∈ Q₁, Metric.ball z r
  let V' : Set R2 := V₀ ∪ ⋃ z ∈ Q₂, Metric.ball z r
  have hU'_open : IsOpen U' := hU₀_open.union (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hV'_open : IsOpen V' := hV₀_open.union (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hcov' : Metric.ball (0 : R2) R ⊆ U' ∪ V' := by
    intro x hxB
    by_cases hxD : x ∈ D
    · rcases hDUV hxD with hxU | hxV
      · exact Or.inl (Or.inl ⟨hxU, hxD⟩)
      · exact Or.inr (Or.inl ⟨hxV, hxD⟩)
    · have hxH : x ∈ ⋃ z ∈ Q, Metric.closedBall z ε := by
        by_contra hn
        exact hxD ⟨hxB, hn⟩
      obtain ⟨z, hzQ, hxz⟩ := Set.mem_iUnion₂.1 hxH
      have hxball : x ∈ Metric.ball z r := Metric.closedBall_subset_ball hε_lt_r hxz
      by_cases hzU : (Ann z ∩ U₀).Nonempty
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨hzQ, hzU⟩, hxball⟩))
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨hzQ, hzU⟩, hxball⟩))
  have hdisj' : Disjoint U' V' := by
    rw [Set.disjoint_left]
    rintro x (hxU₀ | hxQ₁) (hxV₀ | hxQ₂)
    · exact Set.disjoint_left.1 hdisj₀ hxU₀ hxV₀
    · obtain ⟨z, hzQ₂, hxz⟩ := Set.mem_iUnion₂.1 hxQ₂
      rw [Finset.mem_filter] at hzQ₂
      exact hzQ₂.2 ⟨x, ⟨hxz, fun hcb ↦ hxU₀.2.2 (Set.mem_iUnion₂.2 ⟨z, hzQ₂.1, hcb⟩)⟩, hxU₀⟩
    · obtain ⟨z, hzQ₁, hxz⟩ := Set.mem_iUnion₂.1 hxQ₁
      rw [Finset.mem_filter] at hzQ₁
      have hxAnn : x ∈ Ann z :=
        ⟨hxz, fun hcb ↦ hxV₀.2.2 (Set.mem_iUnion₂.2 ⟨z, hzQ₁.1, hcb⟩)⟩
      have hAnn_disj : ¬ (Ann z ∩ V₀).Nonempty := by
        intro hneV
        obtain ⟨y, hy⟩ := (hAnn_preconn z) U₀ V₀ hU₀_open hV₀_open
          (fun w hw ↦ (hDUV (hAnn_sub z hzQ₁.1 hw)).elim
            (fun hU ↦ Or.inl ⟨hU, hAnn_sub z hzQ₁.1 hw⟩)
            (fun hV ↦ Or.inr ⟨hV, hAnn_sub z hzQ₁.1 hw⟩))
          hzQ₁.2 hneV
        exact Set.disjoint_left.1 hdisj₀ hy.2.1 hy.2.2
      exact hAnn_disj ⟨x, hxAnn, hxV₀⟩
    · obtain ⟨z₁, hzQ₁, hxz₁⟩ := Set.mem_iUnion₂.1 hxQ₁
      obtain ⟨z₂, hzQ₂, hxz₂⟩ := Set.mem_iUnion₂.1 hxQ₂
      rw [Finset.mem_filter] at hzQ₁ hzQ₂
      have hne : z₁ ≠ z₂ := fun heq ↦ hzQ₂.2 (heq ▸ hzQ₁.2)
      exact Set.disjoint_left.1 (hr_disj z₁ hzQ₁.1 z₂ hzQ₂.1 hne) hxz₁ hxz₂
  have hBU' : (Metric.ball (0 : R2) R ∩ U').Nonempty := by
    obtain ⟨x, hxD, hxU⟩ := hDU
    exact ⟨x, hxD.1, Or.inl ⟨hxU, hxD⟩⟩
  have hBV' : (Metric.ball (0 : R2) R ∩ V').Nonempty := by
    obtain ⟨x, hxD, hxV⟩ := hDV
    exact ⟨x, hxD.1, Or.inl ⟨hxV, hxD⟩⟩
  obtain ⟨x, _, hxU', hxV'⟩ :=
    (convex_ball (0 : R2) R).isPreconnected U' V' hU'_open hV'_open hcov' hBU' hBV'
  exact Set.disjoint_left.1 hdisj' hxU' hxV'

end Papers.arxiv_2408_05832
