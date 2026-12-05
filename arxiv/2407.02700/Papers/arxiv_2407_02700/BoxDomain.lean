module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Nilton Rojas, Espinoza J. B.,
   Luis Huamanchumo, "A simple algorithm for output range analysis for deep neural networks",
   arXiv:2407.02700 (v1), https://arxiv.org/abs/2407.02700. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bounded Hypercube Domains and the Output Range Estimation Problem

This module formalizes the feasible input domain geometry and the output range estimation problem
for neural networks on `EuclideanSpace ℝ (Fin d)`:

1. **Hypercube feasibility boxes and polytope specialization**: `boxSet l u` representing
   $E = [l_1, u_1] \times \cdots \times [l_d, u_d] \subset \mathbb{R}^d$, its characterization as
   a linear inequality constraint `polytopeSet A b`, compactness, measurability, and the subspace
   carrier `BoxState l u := ↥(boxSet l u)` equipped with the restricted Lebesgue measure
   `volumeBox l u`.
2. **Global extrema and range estimation**: the global minimum and maximum sets `GlobalMinSet` and
   `GlobalMaxSet`, range enclosure predicate `IsRangeEstimate`, canonical output interval
   `rangeEstimationInterval`, and attainment for continuous mappings on compact boxes.

## Main declarations

* `Papers.«arxiv-2407.02700».boxSet`, `Papers.«arxiv-2407.02700».BoxState`,
  `Papers.«arxiv-2407.02700».volumeBox`, `Papers.«arxiv-2407.02700».polytopeSet`,
  `Papers.«arxiv-2407.02700».boxSet_eq_polytopeSet`.
* `Papers.«arxiv-2407.02700».volumeBox_univ`, `Papers.«arxiv-2407.02700».volumeBox_univ_pos`,
  `Papers.«arxiv-2407.02700».volumeBox_pos_of_isOpen_nonempty`.
* `Papers.«arxiv-2407.02700».IsGlobalMinOn`, `Papers.«arxiv-2407.02700».IsGlobalMaxOn`,
  `Papers.«arxiv-2407.02700».GlobalMinSet`, `Papers.«arxiv-2407.02700».GlobalMaxSet`,
  `Papers.«arxiv-2407.02700».IsRangeEstimate`,
  `Papers.«arxiv-2407.02700».rangeEstimationInterval`,
  `Papers.«arxiv-2407.02700».isRangeEstimate_rangeEstimationInterval_of_continuousOn`.

## Source correspondence

* `arXiv:2407.02700v1` (`main__1_.tex`):
  * Section `\label{problem}`, Definition `\label{main-problem}` (Range Estimation Problem) and
    Remark on hypercube constraints $E = [l_1, u_1] \times \cdots \times [l_d, u_d]$:
    `polytopeSet`, `boxSet`, `boxSet_eq_polytopeSet`, `IsRangeEstimate`,
    `rangeEstimationInterval`, `isRangeEstimate_rangeEstimationInterval_of_continuousOn`.
  * Section `\label{SA}` preamble (global minimization formulation and nonemptiness of
    $M_{\mathcal{F}}$): `GlobalMinSet`, `exists_globalMinOn_of_continuousOn`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2407_02700

/-! ### 1. Hypercube Domains and Polytope Constraints -/

section BoxGeometry

/-- A general polytopic constraint set `{x ∈ ℝ^d | A x ≤ b}` defined by a matrix `A` and
right-hand vector `b`. -/
def polytopeSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, ∑ j, A i j * x j ≤ b i}

/-- Definitional unfolding of `polytopeSet`. -/
theorem polytopeSet_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    polytopeSet A b = {x | ∀ i, ∑ j, A i j * x j ≤ b i} := rfl

/-- Membership characterization for `polytopeSet A b`. -/
@[simp, grind =]
theorem mem_polytopeSet_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ polytopeSet A b ↔ ∀ i, ∑ j, A i j * x j ≤ b i := Iff.rfl

/-- The hypercube feasibility domain `E = ∏ j, [l j, u j]` inside `EuclideanSpace ℝ (Fin d)`. -/
def boxSet {d : ℕ} (l u : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, x j ∈ Icc (l j) (u j)}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def {d : ℕ} (l u : Fin d → ℝ) :
    boxSet l u = {x | ∀ j, x j ∈ Icc (l j) (u j)} := rfl

/-- Membership characterization for `boxSet l u`. -/
@[simp, grind =]
theorem mem_boxSet_iff {d : ℕ} (l u : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ boxSet l u ↔ ∀ j, l j ≤ x j ∧ x j ≤ u j := Iff.rfl

/-- Every coordinate hypercube `boxSet l u` is an explicit instance of `polytopeSet` with
`2 * d` linear inequality constraints. -/
theorem boxSet_eq_polytopeSet {d : ℕ} (l u : Fin d → ℝ) :
    ∃ (A : Matrix (Fin (d + d)) (Fin d) ℝ) (b : Fin (d + d) → ℝ),
      boxSet l u = polytopeSet A b := by
  let A : Matrix (Fin (d + d)) (Fin d) ℝ :=
    Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ if i₁ = j then 1 else 0)
      (fun i₂ ↦ if i₂ = j then -1 else 0) i
  let b : Fin (d + d) → ℝ := Fin.addCases u (fun j ↦ -l j)
  refine ⟨A, b, ?_⟩
  ext x
  simp only [mem_boxSet_iff, mem_polytopeSet_iff]
  constructor
  · intro hx i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simp only [A, b, Matrix.of_apply, Fin.addCases_left, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact (hx i₁).2
    · simp only [A, b, Matrix.of_apply, Fin.addCases_right, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_le_neg_iff]
      exact (hx i₂).1
  · intro hx j
    have hupper := hx (Fin.castAdd d j)
    have hlower := hx (Fin.natAdd d j)
    simp only [A, b, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul,
      neg_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      neg_le_neg_iff] at hupper hlower
    exact ⟨hlower, hupper⟩

/-- Preimage characterization of `boxSet l u` as `WithLp.ofLp ⁻¹' Set.Icc l u`. -/
theorem boxSet_eq_preimage_Icc {d : ℕ} (l u : Fin d → ℝ) :
    boxSet l u = WithLp.ofLp ⁻¹' Icc l u := by
  ext x
  simp [Icc, Pi.le_def, forall_and]

/-- Every hypercube `boxSet l u` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_boxSet {d : ℕ} (l u : Fin d → ℝ) : IsClosed (boxSet l u) := by
  rw [boxSet_eq_preimage_Icc]
  exact isClosed_Icc.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))

/-- Every hypercube `boxSet l u` is Borel measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_boxSet {d : ℕ} (l u : Fin d → ℝ) : MeasurableSet (boxSet l u) :=
  (isClosed_boxSet l u).measurableSet

/-- Every hypercube `boxSet l u` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_boxSet {d : ℕ} (l u : Fin d → ℝ) : IsCompact (boxSet l u) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have he : boxSet l u = e ⁻¹' Icc l u := boxSet_eq_preimage_Icc l u
  rw [he, ← pi_univ_Icc, e.isCompact_preimage]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Nonemptiness of `boxSet l u` is equivalent to `l j ≤ u j` in every coordinate `j`. -/
theorem nonempty_boxSet_iff {d : ℕ} (l u : Fin d → ℝ) :
    (boxSet l u).Nonempty ↔ ∀ j, l j ≤ u j := by
  constructor
  · rintro ⟨x, hx⟩ j
    exact (hx j).1.trans (hx j).2
  · intro hlu
    exact ⟨WithLp.toLp 2 l, fun j ↦ ⟨le_rfl, hlu j⟩⟩

/-- Exact Lebesgue volume of the coordinate hypercube `boxSet l u`. -/
theorem volume_boxSet {d : ℕ} (l u : Fin d → ℝ) :
    volume (boxSet l u) = ∏ j, ENNReal.ofReal (u j - l j) := by
  rw [boxSet_eq_preimage_Icc,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]

/-- Every hypercube `boxSet l u` has finite Lebesgue measure. -/
theorem volume_boxSet_lt_top {d : ℕ} (l u : Fin d → ℝ) : volume (boxSet l u) < ⊤ := by
  rw [volume_boxSet]
  exact ENNReal.prod_lt_top (fun _ _ ↦ ENNReal.ofReal_lt_top)

/-- A nondegenerate hypercube (`l j < u j` for all `j`) has strictly positive Lebesgue volume. -/
theorem volume_boxSet_pos {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j) :
    0 < volume (boxSet l u) := by
  rw [volume_boxSet, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun j _ ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlu j))).ne'

end BoxGeometry

/-! ### 2. Subspace State Space and Restricted Lebesgue Measure -/

section BoxStateMeasure

/-- State space carrier `E = ↥(boxSet l u)` equipped with the subspace topology and Borel
σ-algebra. -/
abbrev BoxState {d : ℕ} (l u : Fin d → ℝ) := ↥(boxSet l u)

/-- Compactness of the constrained hypercube state space `BoxState l u`. -/
instance instCompactSpaceBoxState {d : ℕ} (l u : Fin d → ℝ) : CompactSpace (BoxState l u) :=
  isCompact_iff_compactSpace.mp (isCompact_boxSet l u)

/-- Nonemptiness of the subspace carrier `BoxState l u` when `l j ≤ u j` for all `j`. -/
theorem nonempty_boxState {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    Nonempty (BoxState l u) :=
  ((nonempty_boxSet_iff l u).mpr hlu).to_subtype

/-- Restricted Lebesgue reference measure on `BoxState l u`, obtained by pulling back `volume`
on `EuclideanSpace ℝ (Fin d)` along the subtype inclusion. -/
noncomputable def volumeBox {d : ℕ} (l u : Fin d → ℝ) : Measure (BoxState l u) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val

/-- Definitional unfolding of `volumeBox`. -/
theorem volumeBox_def {d : ℕ} (l u : Fin d → ℝ) :
    volumeBox l u = (volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val := rfl

/-- Evaluation of `volumeBox l u` on any subset `s : Set (BoxState l u)`. -/
@[simp, grind =]
theorem volumeBox_apply {d : ℕ} (l u : Fin d → ℝ) (s : Set (BoxState l u)) :
    volumeBox l u s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_boxSet l u)).comap_apply _ _

/-- Total Lebesgue volume of `BoxState l u`. -/
theorem volumeBox_univ {d : ℕ} (l u : Fin d → ℝ) :
    volumeBox l u Set.univ = ∏ j, ENNReal.ofReal (u j - l j) := by
  rw [volumeBox_apply, Subtype.coe_image_univ, volume_boxSet]

/-- For every box `[l, u]`, `volumeBox l u` is a finite measure. -/
instance instIsFiniteMeasureVolumeBox {d : ℕ} (l u : Fin d → ℝ) :
    IsFiniteMeasure (volumeBox l u) where
  measure_univ_lt_top := by
    rw [volumeBox_apply, Subtype.coe_image_univ]
    exact volume_boxSet_lt_top l u

/-- A non-degenerate hypercube (`l j < u j` for all coordinates `j`) has strictly positive
`volumeBox` measure. -/
theorem volumeBox_univ_pos {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j) :
    0 < volumeBox l u Set.univ := by
  rw [volumeBox_univ, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun j _ ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlu j))).ne'

/-- On a non-degenerate hypercube (`l j < u j` for all `j`), every nonempty open subset of
`BoxState l u` has strictly positive `volumeBox` measure. -/
theorem volumeBox_pos_of_isOpen_nonempty {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {U : Set (BoxState l u)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    0 < volumeBox l u U := by
  obtain ⟨x, hxU⟩ := hU_ne
  rw [isOpen_induced_iff] at hU_open
  obtain ⟨V, hV_open, hVU⟩ := hU_open
  have hxV : x.1 ∈ V := by
    have : x ∈ Subtype.val ⁻¹' V := hVU.symm ▸ hxU
    exact this
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV_open x.1 hxV
  let δ : ℝ := r / (2 * Real.sqrt ((d : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  let a : Fin d → ℝ := fun j ↦ max (l j) (x.1 j - δ)
  let b : Fin d → ℝ := fun j ↦ min (u j) (x.1 j + δ)
  have hab : ∀ j, a j < b j := fun j ↦ by
    have hxj := x.2 j
    refine max_lt (lt_min (hlu j) (by linarith [hxj.1]))
      (lt_min (by linarith [hxj.2]) (by linarith))
  have hsub : boxSet a b ⊆ Subtype.val '' U := by
    intro y hy
    have hy_box : y ∈ boxSet l u := fun j ↦
      ⟨(le_max_left _ _).trans (hy j).1, (hy j).2.trans (min_le_left _ _)⟩
    have hy_ball : y ∈ Metric.ball x.1 r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖y - x.1‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ j : Fin d, ‖y j - x.1 j‖ ^ 2
          _ ≤ ∑ _ : Fin d, δ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs]
              have hyj := hy j
              have hlo : x.1 j - δ ≤ y j := (le_max_right _ _).trans hyj.1
              have hhi : y j ≤ x.1 j + δ := hyj.2.trans (min_le_right _ _)
              have habs : |y j - x.1 j| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
              nlinarith [abs_nonneg (y j - x.1 j)]
          _ = (d : ℝ) * δ ^ 2 := by simp
      have hδ_sq : ((d : ℝ) + 1) * δ ^ 2 = r ^ 2 / 4 := by
        have hsqrt_sq : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 :=
          Real.sq_sqrt (by positivity)
        dsimp [δ]
        rw [div_pow, mul_pow, hsqrt_sq]
        have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hd1]
        norm_num
      have hlt_sq : ‖y - x.1‖ ^ 2 < r ^ 2 := by
        have hd_lt : (d : ℝ) * δ ^ 2 < ((d : ℝ) + 1) * δ ^ 2 := by
          nlinarith [sq_pos_of_pos hδ_pos]
        nlinarith [sq_pos_of_pos hr_pos]
      exact lt_of_pow_lt_pow_left₀ 2 hr_pos.le (by simpa using hlt_sq)
    refine ⟨⟨y, hy_box⟩, ?_, rfl⟩
    rw [← hVU]
    exact hr_ball hy_ball
  rw [volumeBox_apply]
  exact lt_of_lt_of_le (volume_boxSet_pos hab) (volume.mono hsub)

end BoxStateMeasure

/-! ### 3. Global Extrema and the Output Range Estimation Problem -/

section RangeEstimation

/-- `xmin` is a global minimizer of `F` on the subset `E`. -/
def IsGlobalMinOn {α : Type*} (F : α → ℝ) (E : Set α) (xmin : α) : Prop :=
  xmin ∈ E ∧ ∀ x ∈ E, F xmin ≤ F x

/-- Definitional unfolding of `IsGlobalMinOn`. -/
theorem isGlobalMinOn_def {α : Type*} (F : α → ℝ) (E : Set α) (xmin : α) :
    IsGlobalMinOn F E xmin = (xmin ∈ E ∧ ∀ x ∈ E, F xmin ≤ F x) := rfl

/-- Characterization of `IsGlobalMinOn F E xmin`. -/
@[simp, grind =]
theorem isGlobalMinOn_iff {α : Type*} (F : α → ℝ) (E : Set α) (xmin : α) :
    IsGlobalMinOn F E xmin ↔ xmin ∈ E ∧ ∀ x ∈ E, F xmin ≤ F x := Iff.rfl

/-- `xmax` is a global maximizer of `F` on the subset `E`. -/
def IsGlobalMaxOn {α : Type*} (F : α → ℝ) (E : Set α) (xmax : α) : Prop :=
  xmax ∈ E ∧ ∀ x ∈ E, F x ≤ F xmax

/-- Definitional unfolding of `IsGlobalMaxOn`. -/
theorem isGlobalMaxOn_def {α : Type*} (F : α → ℝ) (E : Set α) (xmax : α) :
    IsGlobalMaxOn F E xmax = (xmax ∈ E ∧ ∀ x ∈ E, F x ≤ F xmax) := rfl

/-- Characterization of `IsGlobalMaxOn F E xmax`. -/
@[simp, grind =]
theorem isGlobalMaxOn_iff {α : Type*} (F : α → ℝ) (E : Set α) (xmax : α) :
    IsGlobalMaxOn F E xmax ↔ xmax ∈ E ∧ ∀ x ∈ E, F x ≤ F xmax := Iff.rfl

/-- The set of global minimizers $M_{\mathcal{F}} = \{x_{\min} \in E \mid \forall x \in E,\,
\mathcal{F}(x_{\min}) \le \mathcal{F}(x)\}$. -/
def GlobalMinSet {α : Type*} (F : α → ℝ) (E : Set α) : Set α :=
  {xmin | IsGlobalMinOn F E xmin}

/-- Definitional unfolding of `GlobalMinSet`. -/
theorem globalMinSet_def {α : Type*} (F : α → ℝ) (E : Set α) :
    GlobalMinSet F E = {xmin | IsGlobalMinOn F E xmin} := rfl

/-- Membership characterization for `GlobalMinSet F E`. -/
@[simp, grind =]
theorem mem_globalMinSet_iff {α : Type*} (F : α → ℝ) (E : Set α) (xmin : α) :
    xmin ∈ GlobalMinSet F E ↔ IsGlobalMinOn F E xmin := Iff.rfl

/-- The set of global maximizers on $E$. -/
def GlobalMaxSet {α : Type*} (F : α → ℝ) (E : Set α) : Set α :=
  {xmax | IsGlobalMaxOn F E xmax}

/-- Definitional unfolding of `GlobalMaxSet`. -/
theorem globalMaxSet_def {α : Type*} (F : α → ℝ) (E : Set α) :
    GlobalMaxSet F E = {xmax | IsGlobalMaxOn F E xmax} := rfl

/-- Membership characterization for `GlobalMaxSet F E`. -/
@[simp, grind =]
theorem mem_globalMaxSet_iff {α : Type*} (F : α → ℝ) (E : Set α) (xmax : α) :
    xmax ∈ GlobalMaxSet F E ↔ IsGlobalMaxOn F E xmax := Iff.rfl

/-- Predicate stating that `[fmin, fmax]` solves the output range estimation problem for `F`
over `E`: every output `F x` for `x ∈ E` belongs to `[fmin, fmax]` and both endpoints are
attained on `E`. -/
def IsRangeEstimate {α : Type*} (F : α → ℝ) (E : Set α) (fmin fmax : ℝ) : Prop :=
  (∀ x ∈ E, F x ∈ Icc fmin fmax) ∧
    (∃ xmin ∈ E, F xmin = fmin) ∧ (∃ xmax ∈ E, F xmax = fmax)

/-- Definitional unfolding of `IsRangeEstimate`. -/
theorem isRangeEstimate_def {α : Type*} (F : α → ℝ) (E : Set α) (fmin fmax : ℝ) :
    IsRangeEstimate F E fmin fmax =
      ((∀ x ∈ E, F x ∈ Icc fmin fmax) ∧
        (∃ xmin ∈ E, F xmin = fmin) ∧ (∃ xmax ∈ E, F xmax = fmax)) := rfl

/-- Characterization of `IsRangeEstimate F E fmin fmax`. -/
@[simp, grind =]
theorem isRangeEstimate_iff {α : Type*} (F : α → ℝ) (E : Set α) (fmin fmax : ℝ) :
    IsRangeEstimate F E fmin fmax ↔
      (∀ x ∈ E, F x ∈ Icc fmin fmax) ∧
        (∃ xmin ∈ E, F xmin = fmin) ∧ (∃ xmax ∈ E, F xmax = fmax) := Iff.rfl

/-- Canonical output range interval `[sInf (F '' E), sSup (F '' E)]`. -/
noncomputable def rangeEstimationInterval {α : Type*} (F : α → ℝ) (E : Set α) : Set ℝ :=
  Icc (sInf (F '' E)) (sSup (F '' E))

/-- Definitional unfolding of `rangeEstimationInterval`. -/
theorem rangeEstimationInterval_def {α : Type*} (F : α → ℝ) (E : Set α) :
    rangeEstimationInterval F E = Icc (sInf (F '' E)) (sSup (F '' E)) := rfl

/-- Membership characterization for `rangeEstimationInterval F E`. -/
@[simp, grind =]
theorem mem_rangeEstimationInterval_iff {α : Type*} (F : α → ℝ) (E : Set α) (y : ℝ) :
    y ∈ rangeEstimationInterval F E ↔ sInf (F '' E) ≤ y ∧ y ≤ sSup (F '' E) := Iff.rfl

/-- Existence of global minimizers ($M_{\mathcal{F}} \neq \emptyset$) for any continuous function
`F` on a nonempty compact domain `E`. -/
theorem exists_globalMinOn_of_continuousOn {α : Type*} [TopologicalSpace α]
    {F : α → ℝ} {E : Set α} (hE_comp : IsCompact E) (hE_ne : E.Nonempty)
    (hF : ContinuousOn F E) :
    (GlobalMinSet F E).Nonempty := by
  obtain ⟨xmin, hxminE, hmin⟩ := hE_comp.exists_isMinOn hE_ne hF
  exact ⟨xmin, (mem_globalMinSet_iff F E xmin).mpr
    ((isGlobalMinOn_iff F E xmin).mpr ⟨hxminE, fun x hx ↦ hmin hx⟩)⟩

/-- Existence of global maximizers for any continuous function `F` on a nonempty compact domain
`E`. -/
theorem exists_globalMaxOn_of_continuousOn {α : Type*} [TopologicalSpace α]
    {F : α → ℝ} {E : Set α} (hE_comp : IsCompact E) (hE_ne : E.Nonempty)
    (hF : ContinuousOn F E) :
    (GlobalMaxSet F E).Nonempty := by
  obtain ⟨xmax, hxmaxE, hmax⟩ := hE_comp.exists_isMaxOn hE_ne hF
  exact ⟨xmax, (mem_globalMaxSet_iff F E xmax).mpr
    ((isGlobalMaxOn_iff F E xmax).mpr ⟨hxmaxE, fun x hx ↦ hmax hx⟩)⟩

/-- For any continuous function `F` on a nonempty compact domain `E`, the canonical interval
`rangeEstimationInterval F E = [sInf (F '' E), sSup (F '' E)]` solves the output range
estimation problem (`IsRangeEstimate`) and encloses `F '' E`. -/
theorem isRangeEstimate_rangeEstimationInterval_of_continuousOn {α : Type*} [TopologicalSpace α]
    {F : α → ℝ} {E : Set α} (hE_comp : IsCompact E) (hE_ne : E.Nonempty)
    (hF : ContinuousOn F E) :
    IsRangeEstimate F E (sInf (F '' E)) (sSup (F '' E)) ∧
      F '' E ⊆ rangeEstimationInterval F E := by
  have himg : IsCompact (F '' E) := hE_comp.image_of_continuousOn hF
  have himg_ne : (F '' E).Nonempty := hE_ne.image F
  have hmin_mem : sInf (F '' E) ∈ F '' E := himg.sInf_mem himg_ne
  have hmax_mem : sSup (F '' E) ∈ F '' E := himg.sSup_mem himg_ne
  have hbd_below : BddBelow (F '' E) := himg.bddBelow
  have hbd_above : BddAbove (F '' E) := himg.bddAbove
  have hencl : ∀ x ∈ E, F x ∈ Icc (sInf (F '' E)) (sSup (F '' E)) := fun x hx ↦
    ⟨csInf_le hbd_below (mem_image_of_mem F hx), le_csSup hbd_above (mem_image_of_mem F hx)⟩
  refine ⟨(isRangeEstimate_iff _ _ _ _).mpr ⟨hencl, ?_, ?_⟩, ?_⟩
  · obtain ⟨xmin, hxmin, hfx⟩ := hmin_mem
    exact ⟨xmin, hxmin, hfx⟩
  · obtain ⟨xmax, hxmax, hfx⟩ := hmax_mem
    exact ⟨xmax, hxmax, hfx⟩
  · rintro y ⟨x, hx, rfl⟩
    exact (mem_rangeEstimationInterval_iff F E _).mpr (hencl x hx)

/-- Hypercube specialization of `isRangeEstimate_rangeEstimationInterval_of_continuousOn` for
any continuous function `F : EuclideanSpace ℝ (Fin d) → ℝ` on `boxSet l u` with `l ≤ u`. -/
theorem isRangeEstimate_boxSet_of_continuous {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    IsRangeEstimate F (boxSet l u) (sInf (F '' boxSet l u)) (sSup (F '' boxSet l u)) :=
  (isRangeEstimate_rangeEstimationInterval_of_continuousOn (isCompact_boxSet l u)
    ((nonempty_boxSet_iff l u).mpr hlu) hF.continuousOn).1

end RangeEstimation

end Papers.arxiv_2407_02700
