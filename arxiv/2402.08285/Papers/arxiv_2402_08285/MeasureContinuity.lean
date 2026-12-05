module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Nagy, Petra Laketa, "Theoretical
   properties of angular halfspace depth", arXiv:2402.08285v1, https://arxiv.org/abs/2402.08285v1,
   DOI: https://doi.org/10.3150/24-bej1756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08285.Desiderata
public import Papers.arxiv_2402_08285.Gnomonic
public import Papers.arxiv_2402_08285.MedianContinuity

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Median Discontinuity Example and Uniform Continuity in Measure

Formalization of Example 3 (`arxiv.tex:508-510`), Section 4.2 Theorem 10, its non-smooth
counterexample (`arxiv.tex:525`), and
Appendix A.11 of Stanislav Nagy and Petra Laketa, *Theoretical properties of angular halfspace
depth* (`arXiv:2402.08285v1`).

## Main declarations

1. **Non-uniqueness median discontinuity example (`arxiv.tex:508-510`)**:
   `lineToFin1`, `twoIntervalRealMeasure`, `twoIntervalLineMeasure`, `twoIntervalSphereMeasure`,
   `isSmoothSphereMeasure_twoIntervalSphereMeasure`, `tendsto_twoIntervalSphereMeasure`,
   `angularHalfspaceMedian_twoIntervalSphereMeasure_half`,
   `angularHalfspaceMedian_twoIntervalSphereMeasure_perturbed`,
   `not_tendsto_hausdorffDist_angularHalfspaceMedian_twoInterval`,
   `exampleThree_literal_formula_disproof`, and `exampleThree_literal_formula_nonvacuous`.
2. **Uniform continuity in measure and non-smooth
   counterexample (`arxiv.tex:525`)**:
   `tendsto_iSup_abs_angularHalfspaceDepth_sub_of_isSmooth`, `capAngleMeasure`,
   `sphericalCapArcMeasure`, and `not_tendsto_iSup_abs_angularHalfspaceDepth_sub_dirac`.

## Source correspondence

* `arxiv.tex`:
  - Section 4.1: Example 3 (lines 508–510).
  - Section 4.2: Theorem 10
    (`\label{theorem: uniform continuity}`, lines 520–523) and non-smooth counterexample
    (line 525).
  - Appendix A.11: proof of Theorem 10 (lines 809–818).

## Formalization notes

See `Papers/arxiv_2402_08285/README.md` (`## Formalization Notes`) for Example 3
(`arxiv.tex:508-510`): the literal formula `(n - 4ε)/(n + 2ε)` has a missing overall minus
sign and `n`-shift (`exampleThree_literal_formula_disproof`); the true unique median of `Q_n` on
`ℝ` is `-(n + 4ε)/(n + 2ε) ∈ (-2, -1)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_08285

open ProbabilityTheory
open PaperLib.ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Sph (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private lemma compactSpace_unitSphere' (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : CompactSpace (Sph E) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)

private lemma nonempty_unitSphere' (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Nonempty (Sph E) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

private lemma measurableSet_sphereEquator' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (u : E) :
    MeasurableSet (TauCeti.sphereEquator u) := by
  have heq : TauCeti.sphereEquator u = {x : Sph E | ⟪(x : E), u⟫ = 0} := by
    ext x; exact TauCeti.mem_sphereEquator
  rw [heq]
  exact (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet

private lemma measurableSet_closedHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (x v : E) :
    MeasurableSet (Metric.closedHalfspace x v) := by
  rw [Metric.closedHalfspace_def]
  exact (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet

private lemma abs_angularHalfspaceDepth_sub_bddAbove {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (P Q : Measure (Sph E))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : BddAbove (Set.range fun x : Sph E ↦
      |angularHalfspaceDepth P x - angularHalfspaceDepth Q x|) :=
  ⟨2, Set.forall_mem_range.2 fun x ↦ by
    have := angularHalfspaceDepth_nonneg P x
    have := angularHalfspaceDepth_le_one P x
    have := angularHalfspaceDepth_nonneg Q x
    have := angularHalfspaceDepth_le_one Q x
    rw [abs_le]; constructor <;> linarith⟩

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-! ### 1. Example 3: Non-Uniqueness Median Discontinuity via Gnomonic Projection -/

section MedianDiscontinuityExample

/-- Canonical homeomorphism identifying `ℝ` with `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def lineToFin1 : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i; rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  continuous_invFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

@[simp]
theorem lineToFin1_apply (t : ℝ) (i : Fin 1) : lineToFin1 t i = t := (rfl)

@[simp]
theorem lineToFin1_symm_apply (z : EuclideanSpace ℝ (Fin 1)) : lineToFin1.symm z = z 0 := (rfl)

/-- Two-interval mixture measure on `ℝ` assigning weight `w` uniformly to `[-2, -1]` and
weight `1 - w` uniformly to `[1, 2]`. -/
noncomputable def twoIntervalRealMeasure (w : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • volume.restrict (Set.Icc (-2 : ℝ) (-1)) +
    ENNReal.ofReal (1 - w) • volume.restrict (Set.Icc (1 : ℝ) 2)

theorem twoIntervalRealMeasure_def (w : ℝ) :
    twoIntervalRealMeasure w = ENNReal.ofReal w • volume.restrict (Set.Icc (-2 : ℝ) (-1)) +
        ENNReal.ofReal (1 - w) • volume.restrict (Set.Icc (1 : ℝ) 2) := (rfl)

/-- Two-interval mixture measure on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def twoIntervalLineMeasure (w : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (twoIntervalRealMeasure w).map lineToFin1

theorem twoIntervalLineMeasure_def (w : ℝ) :
    twoIntervalLineMeasure w = (twoIntervalRealMeasure w).map lineToFin1 := (rfl)

/-- Pushforward of `twoIntervalLineMeasure w` to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`
under the inverse gnomonic projection `gnomonicPlusInv 2`. -/
noncomputable def twoIntervalSphereMeasure (w : ℝ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (twoIntervalLineMeasure w).map (gnomonicPlusInv 2)

theorem twoIntervalSphereMeasure_def (w : ℝ) :
    twoIntervalSphereMeasure w = (twoIntervalLineMeasure w).map (gnomonicPlusInv 2) := (rfl)

private lemma isProbabilityMeasure_twoIntervalRealMeasure {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoIntervalRealMeasure w) where
  measure_univ := by
    rw [twoIntervalRealMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Icc, Real.volume_Icc]
    norm_num
    rw [← ENNReal.ofReal_add hw.1 (sub_nonneg.2 hw.2), add_sub_cancel, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_twoIntervalLineMeasure {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoIntervalLineMeasure w) :=
  have := isProbabilityMeasure_twoIntervalRealMeasure hw
  isProbabilityMeasure_map_of_measurable lineToFin1.measurable

private lemma isProbabilityMeasure_twoIntervalSphereMeasure {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (twoIntervalSphereMeasure w) :=
  have := isProbabilityMeasure_twoIntervalLineMeasure hw
  isProbabilityMeasure_map_of_measurable (measurable_gnomonicPlusInv 2)

private lemma volume_restrict_Icc_real_Iic {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    (volume.restrict (Set.Icc a b)).real (Set.Iic t) = min (max t a) b - a := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic]
  by_cases hta : t < a
  · have hinter : Set.Iic t ∩ Set.Icc a b = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hxt hxa; linarith
    rw [hinter, measure_empty, ENNReal.toReal_zero, max_eq_right hta.le, min_eq_left hab, sub_self]
  · push Not at hta
    have hinter : Set.Iic t ∩ Set.Icc a b = Set.Icc a (min t b) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto
    rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 (le_min hta hab)),
      max_eq_left hta]

private lemma twoIntervalRealMeasure_real_Iic {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (twoIntervalRealMeasure w).real (Set.Iic t) =
      w * (min (max t (-2)) (-1) + 2) + (1 - w) * (min (max t 1) 2 - 1) := by
  have hfin : ∀ a b : ℝ, (volume.restrict (Set.Icc a b)) (Set.Iic t) ≠ ∞ := fun a b ↦ by
    rw [Measure.restrict_apply measurableSet_Iic]
    exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono Set.inter_subset_right)
  rw [measureReal_def, twoIntervalRealMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 hw.2)]
  change w * (volume.restrict (Set.Icc (-2 : ℝ) (-1))).real (Set.Iic t) +
    (1 - w) * (volume.restrict (Set.Icc (1 : ℝ) 2)).real (Set.Iic t) = _
  rw [volume_restrict_Icc_real_Iic (by norm_num) t,
    volume_restrict_Icc_real_Iic (by norm_num) t]; ring

private lemma twoIntervalRealMeasure_real_Iic_le_neg_one {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : t ≤ -1) :
    (twoIntervalRealMeasure w).real (Set.Iic t) = w * (min (max t (-2)) (-1) + 2) := by
  rw [twoIntervalRealMeasure_real_Iic hw t, max_eq_right (by linarith : t ≤ 1)]; norm_num

private lemma twoIntervalRealMeasure_real_Iic_ge_neg_one {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : -1 ≤ t) :
    (twoIntervalRealMeasure w).real (Set.Iic t) = w + (1 - w) * (min (max t 1) 2 - 1) := by
  rw [twoIntervalRealMeasure_real_Iic hw t, max_eq_left (by linarith : (-2 : ℝ) ≤ t),
    min_eq_right ht]; ring

private lemma twoIntervalRealMeasure_singleton (w t : ℝ) : twoIntervalRealMeasure w {t} = 0 := by
  rw [twoIntervalRealMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.restrict_apply (measurableSet_singleton t),
    Measure.restrict_apply (measurableSet_singleton t),
    measure_mono_null Set.inter_subset_left Real.volume_singleton,
    measure_mono_null Set.inter_subset_left Real.volume_singleton]
  simp

private lemma twoIntervalRealMeasure_real_Ici {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (twoIntervalRealMeasure w).real (Set.Ici t) =
      1 - (twoIntervalRealMeasure w).real (Set.Iic t) := by
  have := isProbabilityMeasure_twoIntervalRealMeasure hw
  have hc := measureReal_add_measureReal_compl (μ := twoIntervalRealMeasure w)
    measurableSet_Iic (s := Set.Iic t)
  rw [Set.compl_Iic, probReal_univ] at hc
  have heq : Set.Ici t = Set.Ioi t ∪ {t} := by ext x; simp [le_iff_lt_or_eq, or_comm]
  have hsing : (twoIntervalRealMeasure w).real {t} = 0 := by
    rw [measureReal_def, twoIntervalRealMeasure_singleton w t, ENNReal.toReal_zero]
  rw [heq, measureReal_union (Set.disjoint_singleton_right.2 (Set.notMem_Ioi.2 le_rfl))
    (measurableSet_singleton t), hsing, add_zero]
  linarith

private lemma halfspaceDepth_twoIntervalLineMeasure {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    halfspaceDepth (twoIntervalLineMeasure w) (lineToFin1 t) =
      min ((twoIntervalRealMeasure w).real (Set.Iic t))
        (1 - (twoIntervalRealMeasure w).real (Set.Iic t)) := by
  have := nonempty_unitSphere' (Euc 1)
  rw [halfspaceDepth_eq_iInf_closedHalfspace_sphere]
  let u₁ : Sph (Euc 1) := ⟨lineToFin1 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  let u₂ : Sph (Euc 1) := ⟨lineToFin1 (-1), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  have hval₁ : (twoIntervalLineMeasure w).real
      (Metric.closedHalfspace (lineToFin1 t) (u₁ : Euc 1)) =
      1 - (twoIntervalRealMeasure w).real (Set.Iic t) := by
    rw [measureReal_def, twoIntervalLineMeasure_def,
      Measure.map_apply lineToFin1.measurable (measurableSet_closedHalfspace _ _)]
    have hpre : lineToFin1 ⁻¹' Metric.closedHalfspace (lineToFin1 t) (u₁ : Euc 1) = Set.Ici t := by
      ext s; simp [Metric.mem_closedHalfspace, PiLp.inner_apply, u₁]
    rw [hpre, ← measureReal_def, twoIntervalRealMeasure_real_Ici hw t]
  have hval₂ : (twoIntervalLineMeasure w).real
      (Metric.closedHalfspace (lineToFin1 t) (u₂ : Euc 1)) =
      (twoIntervalRealMeasure w).real (Set.Iic t) := by
    rw [measureReal_def, twoIntervalLineMeasure_def,
      Measure.map_apply lineToFin1.measurable (measurableSet_closedHalfspace _ _)]
    have hpre : lineToFin1 ⁻¹' Metric.closedHalfspace (lineToFin1 t) (u₂ : Euc 1) = Set.Iic t := by
      ext s; simp [Metric.mem_closedHalfspace, PiLp.inner_apply, u₂]
    rw [hpre, ← measureReal_def]
  have hbdd : BddBelow (Set.range fun u : Sph (Euc 1) ↦
      (twoIntervalLineMeasure w).real (Metric.closedHalfspace (lineToFin1 t) (u : Euc 1))) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  refine le_antisymm (le_min (hval₂ ▸ ciInf_le hbdd u₂) (hval₁ ▸ ciInf_le hbdd u₁))
    (le_ciInf fun u ↦ ?_)
  have hu_norm := norm_eq_of_mem_sphere u; rw [EuclideanSpace.norm_eq] at hu_norm
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
    sq_abs, Finset.sum_singleton, Real.sqrt_sq_eq_abs] at hu_norm
  rcases abs_eq (zero_le_one' ℝ) |>.1 hu_norm with hu_pos | hu_neg
  · have hu_eq : u = u₁ := by ext i; fin_cases i; exact hu_pos
    rw [hu_eq, hval₁]; exact min_le_right _ _
  · have hu_eq : u = u₂ := by ext i; fin_cases i; exact hu_neg
    rw [hu_eq, hval₂]; exact min_le_left _ _

/-- **Example 3 (smoothness of `twoIntervalSphereMeasure w`)**: for every `w ∈ [0, 1]`,
`twoIntervalSphereMeasure w` is smooth on `S¹`. -/
theorem isSmoothSphereMeasure_twoIntervalSphereMeasure {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    IsSmoothSphereMeasure (twoIntervalSphereMeasure w) := by
  let _ := hw; rw [isSmoothSphereMeasure_iff]; intro u
  rw [twoIntervalSphereMeasure_def, twoIntervalLineMeasure_def,
    Measure.map_apply (measurable_gnomonicPlusInv 2) (measurableSet_sphereEquator' _),
    Measure.map_apply lineToFin1.measurable
      ((measurableSet_sphereEquator' _).preimage (measurable_gnomonicPlusInv 2))]
  let E_set : Set ℝ := lineToFin1 ⁻¹'
    ((gnomonicPlusInv 2) ⁻¹' TauCeti.sphereEquator (u : Euc 2))
  have hE_eq : E_set = {t : ℝ | t * (u : Euc 2) 0 + (u : Euc 2) 1 = 0} := by
    ext t; simp only [E_set, Set.mem_preimage, TauCeti.mem_sphereEquator,
      coe_gnomonicPlusInv_apply, real_inner_smul_left, mul_eq_zero, inv_eq_zero]
    have hsqrt_ne : Real.sqrt (‖lineToFin1 t‖ ^ 2 + 1) ≠ 0 :=
      (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos)).ne'
    simp only [hsqrt_ne, false_or]
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [appendCoord_apply, RCLike.inner_apply, mul_comm]
  by_cases hu0 : (u : Euc 2) 0 = 0
  · have hu1_ne : (u : Euc 2) 1 ≠ 0 := fun hu1 ↦ by
      have hnorm := norm_eq_of_mem_sphere u
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hnorm; simp [hu0, hu1] at hnorm
    have hE_empty : E_set = ∅ := by rw [hE_eq]; ext t; simp [hu0, hu1_ne]
    change twoIntervalRealMeasure w E_set = 0; rw [hE_empty, measure_empty]
  · have hE_sub : E_set ⊆ {-((u : Euc 2) 1 / (u : Euc 2) 0)} := fun t ht ↦ by
      change t ∈ E_set at ht; rw [hE_eq, Set.mem_ofPred_eq] at ht
      rw [Set.mem_singleton_iff]; field_simp [hu0] at ht ⊢; linarith
    change twoIntervalRealMeasure w E_set = 0
    exact measure_mono_null hE_sub (twoIntervalRealMeasure_singleton w _)

/-- **Example 3 (weak convergence)**: for `ε ∈ (0, 1 / 4)` and `w n = 1 / 2 + ε / (n + 1)`,
`twoIntervalSphereMeasure (w n)` converges weakly to `twoIntervalSphereMeasure (1 / 2)`. -/
theorem tendsto_twoIntervalSphereMeasure {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    let w : ℕ → ℝ := fun n ↦ 1 / 2 + ε / ((n : ℝ) + 1)
    ∃ (hprob : ∀ n, IsProbabilityMeasure (twoIntervalSphereMeasure (w n)))
      (hprob₀ : IsProbabilityMeasure (twoIntervalSphereMeasure (1 / 2))), Tendsto
        (fun n ↦ @Measure.toProbabilityMeasure _ _ (twoIntervalSphereMeasure (w n)) (hprob n))
        atTop
        (𝓝 (@Measure.toProbabilityMeasure _ _ (twoIntervalSphereMeasure (1 / 2)) hprob₀)) := by
  intro w
  have hw : ∀ n, w n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have h1 : 0 < ε / ((n : ℝ) + 1) := div_pos hε.1 (by positivity)
    have h2 : ε / ((n : ℝ) + 1) ≤ ε :=
      div_le_self hε.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith [hε.2]⟩
  have hw₀ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun n ↦ isProbabilityMeasure_twoIntervalSphereMeasure (hw n),
    isProbabilityMeasure_twoIntervalSphereMeasure hw₀, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  let g : ℝ → ℝ := fun t ↦ f (gnomonicPlusInv 2 (lineToFin1 t))
  have hg_cont : Continuous g :=
    f.continuous.comp ((continuous_gnomonicPlusInv 2).comp lineToFin1.continuous)
  have hint_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∫ x, f x ∂(twoIntervalSphereMeasure r) = r * (∫ t in Set.Icc (-2 : ℝ) (-1), g t) +
          (1 - r) * (∫ t in Set.Icc (1 : ℝ) 2, g t) := by
    intro r hr
    have hmap2 : (∫ x, f (gnomonicPlusInv 2 x) ∂(twoIntervalLineMeasure r)) =
        ∫ t, g t ∂(twoIntervalRealMeasure r) := by
      rw [twoIntervalLineMeasure_def]; exact integral_map lineToFin1.measurable.aemeasurable
        (f.continuous.comp (continuous_gnomonicPlusInv 2)).aestronglyMeasurable
    rw [twoIntervalSphereMeasure_def,
      integral_map (measurable_gnomonicPlusInv 2).aemeasurable f.continuous.aestronglyMeasurable]
    change ∫ x, f (gnomonicPlusInv 2 x) ∂(twoIntervalLineMeasure r) = _
    rw [hmap2, twoIntervalRealMeasure_def, integral_add_measure
      (hg_cont.integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top)
      (hg_cont.integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hr.1, ENNReal.toReal_ofReal (sub_nonneg.2 hr.2)]
  have hw_lim : Tendsto w atTop (𝓝 (1 / 2 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ε / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [w] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h1
  simp only [Measure.coe_toProbabilityMeasure]
  rw [hint_eq (1 / 2) hw₀]; simp_rw [fun n ↦ hint_eq (w n) (hw n)]
  exact (hw_lim.mul_const _).add ((tendsto_const_nhds.sub hw_lim).mul_const _)

private lemma twoIntervalSphereMeasure_eq_zero_of_disjoint (w : ℝ)
    {S : Set (Sph (Euc 2))} (hS : MeasurableSet S)
    (hdisj : Disjoint (spherePlus 2) S) : twoIntervalSphereMeasure w S = 0 := by
  rw [twoIntervalSphereMeasure_def, Measure.map_apply (measurable_gnomonicPlusInv 2) hS]
  have hpre : (gnomonicPlusInv 2) ⁻¹' S = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
    Set.disjoint_left.1 hdisj (gnomonicPlusInv_mem_spherePlus 2 z) hz
  rw [hpre, measure_empty]

private lemma angularHalfspaceDepth_twoIntervalSphereMeasure_of_not_mem_spherePlus
    {w : ℝ} {x : Sph (Euc 2)} (hx : x ∉ spherePlus 2) :
    angularHalfspaceDepth (twoIntervalSphereMeasure w) x = 0 := by
  refine le_antisymm ?_ (angularHalfspaceDepth_nonneg _ _)
  let H := Metric.closedHemisphere ((-eLast 2 : Sph (Euc 2)) : Euc 2)
  have hx_neg : x ∈ H := by
    rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_right, neg_nonneg]
    by_contra hpos; push Not at hpos; exact hx (mem_spherePlus.2 hpos)
  have hdisj : Disjoint (spherePlus 2) H := Set.disjoint_left.2 fun y hy1 hy2 ↦ by
    have := mem_spherePlus.1 hy1
    rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_right, neg_nonneg] at hy2; linarith
  have hzero_mass : (twoIntervalSphereMeasure w).real H = 0 := by
    rw [measureReal_def, twoIntervalSphereMeasure_eq_zero_of_disjoint w
      (Metric.isClosed_closedHemisphere _).measurableSet hdisj, ENNReal.toReal_zero]
  exact hzero_mass ▸ angularHalfspaceDepth_le_measureReal_closedHemisphere _ hx_neg

private lemma angularHalfspaceDepth_twoIntervalSphereMeasure_gnomonicPlusInv
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    angularHalfspaceDepth (twoIntervalSphereMeasure w) (gnomonicPlusInv 2 (lineToFin1 t)) =
      min ((twoIntervalRealMeasure w).real (Set.Iic t))
        (1 - (twoIntervalRealMeasure w).real (Set.Iic t)) := by
  have := isProbabilityMeasure_twoIntervalSphereMeasure hw
  have := isProbabilityMeasure_twoIntervalLineMeasure hw
  let P := twoIntervalSphereMeasure w
  have hzero : P (sphereZero 2) = 0 := twoIntervalSphereMeasure_eq_zero_of_disjoint w
    (measurableSet_sphereZero 2) (disjoint_spherePlus_sphereZero 2)
  have hminus : P (sphereMinus 2) = 0 := twoIntervalSphereMeasure_eq_zero_of_disjoint w
    (measurableSet_sphereMinus 2) (disjoint_spherePlus_sphereMinus 2)
  have hpos_eq : gnomonicPosMeasure 2 P = twoIntervalLineMeasure w := by
    ext B hB; rw [gnomonicPosMeasure_apply 2 P hB]
    change P (spherePlus 2 ∩ gnomonic 2 ⁻¹' B) = twoIntervalLineMeasure w B
    dsimp [P]; rw [twoIntervalSphereMeasure_def, Measure.map_apply (measurable_gnomonicPlusInv 2)
      ((measurableSet_spherePlus 2).inter (hB.preimage (measurable_gnomonic 2)))]
    have hpre : (gnomonicPlusInv 2) ⁻¹' (spherePlus 2 ∩ gnomonic 2 ⁻¹' B) = B := by
      ext z; simp [gnomonicPlusInv_mem_spherePlus 2 z]
    rw [hpre]
  have hneg_eq : gnomonicNegMeasure 2 P = 0 := by
    ext B hB; rw [gnomonicNegMeasure_apply 2 P hB]
    exact measure_mono_null (fun y hy ↦ hy.1) hminus
  have hsigned_eq : gnomonicSignedMeasure 2 P = (twoIntervalLineMeasure w).toSignedMeasure := by
    have h1 :
        (gnomonicPosMeasure 2 P).toSignedMeasure = (twoIntervalLineMeasure w).toSignedMeasure := by
      congr 1
    have h2 : (gnomonicNegMeasure 2 P).toSignedMeasure = 0 := by
      rw [← Measure.toSignedMeasure_zero (α := Euc (2 - 1))]; congr 1
    rw [gnomonicSignedMeasure_def, h1, h2, sub_zero]
  have hth1 := angularHalfspaceDepth_eq_gnomonic_signedHalfspaceDepth 2 le_rfl P hzero
    (fun u ↦ measure_mono_null Set.inter_subset_right hminus)
    (gnomonicPlusInv_mem_spherePlus 2 (lineToFin1 t))
  rw [hth1, measureReal_def, hminus, ENNReal.toReal_zero, zero_add, hsigned_eq,
    gnomonic_gnomonicPlusInv,
    ← halfspaceDepth_eq_signedHalfspaceDepth (twoIntervalLineMeasure w),
    halfspaceDepth_twoIntervalLineMeasure hw t]

private lemma angularHalfspaceMaxDepth_twoIntervalSphereMeasure_eq_half
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℝ}
    (ht₀ : angularHalfspaceDepth (twoIntervalSphereMeasure w)
      (gnomonicPlusInv 2 (lineToFin1 t₀)) = 1 / 2) :
    angularHalfspaceMaxDepth (twoIntervalSphereMeasure w) = 1 / 2 := by
  have := isProbabilityMeasure_twoIntervalSphereMeasure hw
  have := nonempty_unitSphere' (Euc 2)
  rw [angularHalfspaceMaxDepth_def]
  refine le_antisymm (ciSup_le fun x ↦ ?_) (ht₀ ▸ le_ciSup ⟨1, Set.forall_mem_range.2
      fun x ↦ angularHalfspaceDepth_le_one _ x⟩ (gnomonicPlusInv 2 (lineToFin1 t₀)))
  by_cases hx : x ∈ spherePlus 2
  · rw [← gnomonicPlusInv_gnomonic hx]
    have heq_t : gnomonic 2 x = lineToFin1 (gnomonic 2 x 0) := by ext i; fin_cases i; rfl
    rw [heq_t, angularHalfspaceDepth_twoIntervalSphereMeasure_gnomonicPlusInv hw]
    linarith [min_le_left ((twoIntervalRealMeasure w).real (Set.Iic (gnomonic 2 x 0)))
      (1 - (twoIntervalRealMeasure w).real (Set.Iic (gnomonic 2 x 0))),
      min_le_right ((twoIntervalRealMeasure w).real (Set.Iic (gnomonic 2 x 0)))
      (1 - (twoIntervalRealMeasure w).real (Set.Iic (gnomonic 2 x 0)))]
  · rw [angularHalfspaceDepth_twoIntervalSphereMeasure_of_not_mem_spherePlus hx]; norm_num

private lemma mem_spherePlus_of_angularHalfspaceDepth_eq_half
    {w : ℝ} {x : Sph (Euc 2)}
    (hx : angularHalfspaceDepth (twoIntervalSphereMeasure w) x = 1 / 2) :
    x ∈ spherePlus 2 := by
  by_contra hnot
  rw [angularHalfspaceDepth_twoIntervalSphereMeasure_of_not_mem_spherePlus hnot] at hx
  norm_num at hx

/-- **Example 3 (unperturbed median interval)**: for `w = 1 / 2`, the angular halfspace median
of `twoIntervalSphereMeasure (1 / 2)` is the gnomonic image of `[-1, 1]`. -/
theorem angularHalfspaceMedian_twoIntervalSphereMeasure_half :
    angularHalfspaceMedian (twoIntervalSphereMeasure (1 / 2)) =
      gnomonicPlusInv 2 '' {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  have hw : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (twoIntervalRealMeasure (1 / 2)).real (Set.Iic t) = 1 / 2 := fun t ht ↦ by
    rw [twoIntervalRealMeasure_real_Iic_ge_neg_one hw ht.1, max_eq_right ht.2]; norm_num
  have ht₀ : angularHalfspaceDepth (twoIntervalSphereMeasure (1 / 2))
      (gnomonicPlusInv 2 (lineToFin1 0)) = 1 / 2 := by
    rw [angularHalfspaceDepth_twoIntervalSphereMeasure_gnomonicPlusInv hw 0,
      hmid 0 ⟨by norm_num, by norm_num⟩]; norm_num
  ext x; rw [mem_angularHalfspaceMedian,
    angularHalfspaceMaxDepth_twoIntervalSphereMeasure_eq_half hw ht₀]
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
  · have hsp := mem_spherePlus_of_angularHalfspaceDepth_eq_half hx
    have heq_t : gnomonic 2 x = lineToFin1 (gnomonic 2 x 0) := by ext i; fin_cases i; rfl
    have hx' := hx; rw [← gnomonicPlusInv_gnomonic hsp, heq_t,
      angularHalfspaceDepth_twoIntervalSphereMeasure_gnomonicPlusInv hw] at hx'
    refine ⟨gnomonic 2 x, ⟨?_, ?_⟩, gnomonicPlusInv_gnomonic hsp⟩
    · by_contra hlt; push Not at hlt
      rw [twoIntervalRealMeasure_real_Iic_le_neg_one hw hlt.le] at hx'
      have hmin1 : min (max (gnomonic 2 x 0) (-2)) (-1) < -1 := by
        rw [min_lt_iff]; left; rw [max_lt_iff]; exact ⟨hlt, by norm_num⟩
      linarith [min_le_left ((1 / 2 : ℝ) * (min (max (gnomonic 2 x 0) (-2)) (-1) + 2))
        (1 - (1 / 2 : ℝ) * (min (max (gnomonic 2 x 0) (-2)) (-1) + 2))]
    · by_contra hgt; push Not at hgt
      rw [twoIntervalRealMeasure_real_Iic_ge_neg_one hw (by linarith)] at hx'
      have hmin2 : 1 < min (max (gnomonic 2 x 0) 1) 2 := by
        rw [max_eq_left hgt.le, lt_min_iff]; exact ⟨hgt, by norm_num⟩
      linarith [min_le_right (1 / 2 + (1 - 1 / 2) * (min (max (gnomonic 2 x 0) 1) 2 - 1))
        (1 - (1 / 2 + (1 - 1 / 2) * (min (max (gnomonic 2 x 0) 1) 2 - 1)))]
  · have heq_t : z = lineToFin1 (z 0) := by ext i; fin_cases i; rfl
    rw [← hzx, heq_t, angularHalfspaceDepth_twoIntervalSphereMeasure_gnomonicPlusInv hw,
      hmid (z 0) hz]; norm_num

/-- **Example 3 (perturbed singleton median with sign correction `-(n + 1 + 4ε)/(n + 1 + 2ε)`)**:
for `ε ∈ (0, 1 / 4)` and `w = 1 / 2 + ε / (n + 1)`, `angularHalfspaceMedian` is a singleton
in `gnomonicPlusInv 2 '' (-2, -1)`. -/
theorem angularHalfspaceMedian_twoIntervalSphereMeasure_perturbed
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) (n : ℕ) :
    angularHalfspaceMedian (twoIntervalSphereMeasure (1 / 2 + ε / ((n : ℝ) + 1))) =
      {gnomonicPlusInv 2 (WithLp.toLp 2 fun _ : Fin 1 ↦
        -(((n : ℝ) + 1 + 4 * ε) / ((n : ℝ) + 1 + 2 * ε)))} := by
  let w : ℝ := 1 / 2 + ε / ((n : ℝ) + 1)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hw_gt : 1 / 2 < w := by dsimp [w]; linarith [div_pos hε.1 hn_pos]
  have hw_lt : w < 3 / 4 := by
    have hle : ε / ((n : ℝ) + 1) ≤ ε := div_le_self hε.1.le (by linarith)
    dsimp [w]; linarith [hε.2]
  have hw : w ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let t₀ : ℝ := -(((n : ℝ) + 1 + 4 * ε) / ((n : ℝ) + 1 + 2 * ε))
  have ht₀_gt : -2 < t₀ := by
    dsimp [t₀]; rw [neg_lt_neg_iff, div_lt_iff₀ (by linarith [hε.1])]; linarith [hε.1]
  have ht₀_lt : t₀ < -1 := by
    dsimp [t₀]; rw [lt_neg, neg_neg, lt_div_iff₀ (by linarith [hε.1])]; linarith [hε.1]
  have hwt₀ : w * (t₀ + 2) = 1 / 2 := by
    dsimp [w, t₀]; have hd1 : (n : ℝ) + 1 ≠ 0 := hn_pos.ne'
    have hd2 : (n : ℝ) + 1 + 2 * ε ≠ 0 := by linarith [hε.1]
    field_simp [hd1, hd2]; ring
  have hdepth_t₀ : angularHalfspaceDepth (twoIntervalSphereMeasure w)
      (gnomonicPlusInv 2 (lineToFin1 t₀)) = 1 / 2 := by
    rw [angularHalfspaceDepth_twoIntervalSphereMeasure_gnomonicPlusInv hw t₀,
      twoIntervalRealMeasure_real_Iic_le_neg_one hw ht₀_lt.le,
      max_eq_left ht₀_gt.le, min_eq_left ht₀_lt.le, hwt₀]; norm_num
  ext x; rw [mem_angularHalfspaceMedian,
    angularHalfspaceMaxDepth_twoIntervalSphereMeasure_eq_half hw hdepth_t₀, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hxeq ↦ hxeq ▸ hdepth_t₀⟩
  have hsp := mem_spherePlus_of_angularHalfspaceDepth_eq_half hx
  have heq_t : gnomonic 2 x = lineToFin1 (gnomonic 2 x 0) := by ext i; fin_cases i; rfl
  have hx' := hx; rw [← gnomonicPlusInv_gnomonic hsp, heq_t,
    angularHalfspaceDepth_twoIntervalSphereMeasure_gnomonicPlusInv hw] at hx'
  have ht_eq : gnomonic 2 x 0 = t₀ := by
    rcases lt_trichotomy (gnomonic 2 x 0) t₀ with hlt | heq | hgt
    · rw [twoIntervalRealMeasure_real_Iic_le_neg_one hw (by linarith)] at hx'
      have hmin1 : min (max (gnomonic 2 x 0) (-2)) (-1) + 2 < t₀ + 2 := by
        have := min_le_left (max (gnomonic 2 x 0) (-2)) (-1); have := max_lt hlt ht₀_gt; linarith
      nlinarith [min_le_left (w * (min (max (gnomonic 2 x 0) (-2)) (-1) + 2))
        (1 - w * (min (max (gnomonic 2 x 0) (-2)) (-1) + 2))]
    · exact heq
    · by_cases hle1 : gnomonic 2 x 0 ≤ -1
      · rw [twoIntervalRealMeasure_real_Iic_le_neg_one hw hle1] at hx'
        have hmin_lt : t₀ < min (max (gnomonic 2 x 0) (-2)) (-1) :=
          lt_min (lt_of_lt_of_le hgt (le_max_left (gnomonic 2 x 0) (-2))) ht₀_lt
        nlinarith [min_le_right (w * (min (max (gnomonic 2 x 0) (-2)) (-1) + 2))
          (1 - w * (min (max (gnomonic 2 x 0) (-2)) (-1) + 2))]
      · push Not at hle1; rw [twoIntervalRealMeasure_real_Iic_ge_neg_one hw hle1.le] at hx'
        have hmin2 : 0 ≤ min (max (gnomonic 2 x 0) 1) 2 - 1 := by
          have := le_min (le_max_right (gnomonic 2 x 0) 1) (by norm_num : (1 : ℝ) ≤ 2); linarith
        nlinarith [min_le_right (w + (1 - w) * (min (max (gnomonic 2 x 0) 1) 2 - 1))
          (1 - (w + (1 - w) * (min (max (gnomonic 2 x 0) 1) 2 - 1)))]
  rw [← gnomonicPlusInv_gnomonic hsp, heq_t, ht_eq]; rfl

/-- **Example 3 (Hausdorff discontinuity of `angularHalfspaceMedian`)**: along the weak
convergence `twoIntervalSphereMeasure (1 / 2 + ε / (n + 1)) → twoIntervalSphereMeasure (1 / 2)`,
the Hausdorff distance between the median sets does not converge to `0`. -/
theorem not_tendsto_hausdorffDist_angularHalfspaceMedian_twoInterval
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ¬ Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (angularHalfspaceMedian
        (twoIntervalSphereMeasure (1 / 2 + ε / ((n : ℝ) + 1))))
      (angularHalfspaceMedian (twoIntervalSphereMeasure (1 / 2)))) atTop (𝓝 0) := by
  intro ht
  have := isProbabilityMeasure_twoIntervalSphereMeasure (w := 1 / 2) ⟨by norm_num, by norm_num⟩
  let x₁ : Sph (Euc 2) := gnomonicPlusInv 2 (lineToFin1 1)
  have hx₁_mem : x₁ ∈ angularHalfspaceMedian (twoIntervalSphereMeasure (1 / 2)) := by
    rw [angularHalfspaceMedian_twoIntervalSphereMeasure_half]
    exact ⟨lineToFin1 1, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hlower : ∀ n : ℕ, 1 / Real.sqrt 2 ≤ Metric.hausdorffDist (angularHalfspaceMedian
        (twoIntervalSphereMeasure (1 / 2 + ε / ((n : ℝ) + 1))))
      (angularHalfspaceMedian (twoIntervalSphereMeasure (1 / 2))) := by
    intro n
    let yn : Sph (Euc 2) := gnomonicPlusInv 2
      (WithLp.toLp 2 fun _ : Fin 1 ↦ -(((n : ℝ) + 1 + 4 * ε) / ((n : ℝ) + 1 + 2 * ε)))
    have hmed_n := angularHalfspaceMedian_twoIntervalSphereMeasure_perturbed hε n
    have hinf := Metric.infDist_le_hausdorffDist_of_mem hx₁_mem
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨x₁, hx₁_mem⟩
        (hmed_n.symm ▸ Set.singleton_nonempty yn)
        (isCompact_angularHalfspaceMedian _).isBounded
        (hmed_n ▸ isCompact_singleton).isBounded)
    rw [Metric.hausdorffDist_comm, hmed_n, Metric.infDist_singleton, ← hmed_n] at hinf
    have hx₁_0 : (x₁ : Euc 2) 0 = 1 / Real.sqrt 2 := by
      simp only [x₁, coe_gnomonicPlusInv_apply, PiLp.smul_apply, smul_eq_mul,
        appendCoord_apply, lineToFin1_apply]
      have hnorm : ‖lineToFin1 1‖ ^ 2 + 1 = 2 := by rw [EuclideanSpace.norm_eq]; simp; norm_num
      rw [hnorm, inv_mul_eq_div]; norm_num
    have hyn_0 : (yn : Euc 2) 0 ≤ 0 := by
      simp only [yn, coe_gnomonicPlusInv_apply, PiLp.smul_apply, smul_eq_mul, appendCoord_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Real.sqrt_nonneg _))
        (neg_nonpos.2 (div_nonneg (by linarith [hε.1]) (by linarith [hε.1])))
    have hle_norm : 1 / Real.sqrt 2 ≤ dist x₁ yn := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have h0 := PiLp.norm_apply_le ((x₁ : Euc 2) - (yn : Euc 2)) 0
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at h0
      rw [hx₁_0, abs_of_nonneg (by linarith [div_pos one_pos hsqrt_pos])] at h0; linarith
    linarith
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 ht (1 / Real.sqrt 2) (by positivity)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hn; linarith [hlower n]

/-- **Disproof and repair of the literal Example 3 formula (`arxiv.tex:509`)**:
for any `1 ≤ n` and `ε ∈ (0, 1 / 4)`, the paper's stated median formula
`yPaper = (n - 4ε) / (n + 2ε)` is positive (hence outside `[-2, -1]`), has halfspace depth
`1 / 2 - ε / n < 1 / 2`, and its gnomonic image is not in `angularHalfspaceMedian`, whereas the
sharp repaired value `yRepair = -(n + 4ε) / (n + 2ε)` lies in `(-2, -1)` and gives the unique
median. -/
theorem exampleThree_literal_formula_disproof {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    let w : ℝ := 1 / 2 + ε / (n : ℝ)
    let yPaper : ℝ := ((n : ℝ) - 4 * ε) / ((n : ℝ) + 2 * ε)
    let yRepair : ℝ := -(((n : ℝ) + 4 * ε) / ((n : ℝ) + 2 * ε))
    yPaper ∉ Set.Icc (-2 : ℝ) (-1) ∧ 0 < yPaper ∧
      PaperLib.ProbabilityTheory.halfspaceDepth (twoIntervalLineMeasure w) (lineToFin1 yPaper) =
        1 / 2 - ε / (n : ℝ) ∧
      gnomonicPlusInv 2 (lineToFin1 yPaper) ∉
        ProbabilityTheory.angularHalfspaceMedian (twoIntervalSphereMeasure w) ∧
      yRepair ∈ Set.Ioo (-2 : ℝ) (-1) ∧
      ProbabilityTheory.angularHalfspaceMedian (twoIntervalSphereMeasure w) =
        {gnomonicPlusInv 2 (lineToFin1 yRepair)} := by
  intro w yPaper yRepair
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hm : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  have hw : w ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : 0 < ε / (n : ℝ) := div_pos hε.1 (by linarith)
    have h2 : ε / (n : ℝ) ≤ ε := div_le_self hε.1.le hn1
    exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith [hε.2]⟩
  have hmed : angularHalfspaceMedian (twoIntervalSphereMeasure w) =
      {gnomonicPlusInv 2 (lineToFin1 yRepair)} := by
    have h := angularHalfspaceMedian_twoIntervalSphereMeasure_perturbed hε (n - 1)
    change angularHalfspaceMedian (twoIntervalSphereMeasure (1 / 2 + ε / (((n - 1 : ℕ) : ℝ) + 1))) =
      {gnomonicPlusInv 2 (lineToFin1 (-((((n - 1 : ℕ) : ℝ) + 1 + 4 * ε) /
        (((n - 1 : ℕ) : ℝ) + 1 + 2 * ε))))} at h
    simpa only [hm] using h
  have hyP_pos : 0 < yPaper := div_pos (by linarith [hε.2]) (by linarith [hε.1])
  have hyP_lt_one : yPaper < 1 := (div_lt_one (by linarith [hε.1])).2 (by linarith [hε.1])
  have hyP_not_mem : yPaper ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [h.2]
  have hdepth_yP : halfspaceDepth (twoIntervalLineMeasure w) (lineToFin1 yPaper) =
      1 / 2 - ε / (n : ℝ) := by
    rw [halfspaceDepth_twoIntervalLineMeasure hw yPaper,
      twoIntervalRealMeasure_real_Iic_ge_neg_one hw (by linarith),
      max_eq_right hyP_lt_one.le, min_eq_left (by norm_num : (1 : ℝ) ≤ 2), sub_self, mul_zero,
      add_zero]
    have hw_half : 1 - w ≤ w := by
      dsimp [w]; linarith [div_pos hε.1 (by linarith : (0 : ℝ) < (n : ℝ))]
    rw [min_eq_right hw_half]; dsimp [w]; ring
  have hyR_gt : -2 < yRepair := by
    dsimp [yRepair]; rw [neg_lt_neg_iff, div_lt_iff₀ (by linarith [hε.1])]; linarith [hε.1]
  have hyR_lt : yRepair < -1 := by
    dsimp [yRepair]; rw [lt_neg, neg_neg, lt_div_iff₀ (by linarith [hε.1])]; linarith [hε.1]
  have hnot_med : gnomonicPlusInv 2 (lineToFin1 yPaper) ∉
      angularHalfspaceMedian (twoIntervalSphereMeasure w) := by
    rw [hmed, Set.mem_singleton_iff]; intro heq
    have h0 := congrArg (fun p : Sph (Euc 2) ↦ (gnomonic 2 p) 0) heq
    rw [gnomonic_gnomonicPlusInv, gnomonic_gnomonicPlusInv] at h0
    simp only [lineToFin1_apply] at h0; linarith
  exact ⟨hyP_not_mem, hyP_pos, hdepth_yP, hnot_med, ⟨hyR_gt, hyR_lt⟩, hmed⟩

/-- Standing-hypothesis non-vacuity for `exampleThree_literal_formula_disproof`:
valid probability-measure instances exist at `n = 1`, `ε = 1 / 8`. -/
theorem exampleThree_literal_formula_nonvacuous :
    ∃ (n : ℕ) (ε : ℝ), 1 ≤ n ∧ ε ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
      IsProbabilityMeasure (twoIntervalLineMeasure (1 / 2 + ε / (n : ℝ))) ∧
      IsProbabilityMeasure (twoIntervalSphereMeasure (1 / 2 + ε / (n : ℝ))) := by
  have hw : (1 / 2 + (1 / 8 : ℝ) / ((1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    norm_num
  exact ⟨1, 1 / 8, le_rfl, ⟨by norm_num, by norm_num⟩,
    isProbabilityMeasure_twoIntervalLineMeasure hw,
    isProbabilityMeasure_twoIntervalSphereMeasure hw⟩

end MedianDiscontinuityExample

/-! ### 2. Theorem 10: Uniform Continuity in Measure and Non-Smooth Counterexample -/

section UniformContinuityInMeasure

/-- **Theorem 10**: if `P₀` is smooth and `P n → P₀`
weakly on `Metric.sphere (0 : E) 1`, then `angularHalfspaceDepth (P n)` converges uniformly to
`angularHalfspaceDepth P₀` on the sphere. -/
theorem tendsto_iSup_abs_angularHalfspaceDepth_sub_of_isSmooth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {P : ℕ → ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    {P₀ : ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    (hP₀ : IsSmoothSphereMeasure (P₀ : Measure (Metric.sphere (0 : E) 1)))
    (hP : Tendsto P atTop (𝓝 P₀)) :
    Tendsto (fun n ↦ ⨆ x : Metric.sphere (0 : E) 1,
        |angularHalfspaceDepth (P n : Measure (Metric.sphere (0 : E) 1)) x -
          angularHalfspaceDepth (P₀ : Measure (Metric.sphere (0 : E) 1)) x|)
      atTop (𝓝 0) := by
  let S := Metric.sphere (0 : E) 1; have := compactSpace_unitSphere' E
  have := nonempty_unitSphere' E
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / 4; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcover : ∀ x₀ : S, ∃ (U : Set S) (V : Set (ProbabilityMeasure S)),
      IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ P₀ ∈ V ∧
      ∀ y ∈ U, ∀ Q ∈ V, |angularHalfspaceDepth (Q : Measure S) y -
          angularHalfspaceDepth (P₀ : Measure S) y| < 2 * δ := by
    intro x₀
    have hnhds : ∀ᶠ p : S × ProbabilityMeasure S in 𝓝 (x₀, P₀),
        |angularHalfspaceDepth (p.2 : Measure S) p.1 -
          angularHalfspaceDepth (P₀ : Measure S) x₀| < δ :=
      (continuousAt_angularHalfspaceDepth_prod_of_isSmooth hP₀ x₀).tendsto
        (Metric.ball_mem_nhds _ hδ)
    rw [nhds_prod_eq] at hnhds
    obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := Filter.eventually_prod_iff.1 hnhds
    obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := mem_nhds_iff.1 hU₀
    obtain ⟨V, hV_sub, hV_open, hP₀V⟩ := mem_nhds_iff.1 hV₀
    refine ⟨U, V, hU_open, hV_open, hx₀U, hP₀V, fun y hy Q hQ ↦ ?_⟩
    have h1 := hsub (hU_sub hy) (hV_sub hQ); have h2 := hsub (hU_sub hy) (hV_sub hP₀V)
    calc |angularHalfspaceDepth (Q : Measure S) y - angularHalfspaceDepth (P₀ : Measure S) y|
        ≤ |angularHalfspaceDepth (Q : Measure S) y -
            angularHalfspaceDepth (P₀ : Measure S) x₀| +
          |angularHalfspaceDepth (P₀ : Measure S) x₀ -
            angularHalfspaceDepth (P₀ : Measure S) y| := abs_sub_le _ _ _
      _ < δ + δ := by
          rw [abs_sub_comm (angularHalfspaceDepth _ x₀)]; exact add_lt_add h1 h2
      _ = 2 * δ := by ring
  choose U V hU_open hV_open hx₀U hP₀V hUV using hcover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx₀U x⟩)
  have hW_nhds : (⋂ x₀ ∈ t, V x₀) ∈ 𝓝 P₀ :=
    (isOpen_biInter_finset fun x₀ _ ↦ hV_open x₀).mem_nhds (Set.mem_iInter₂.2 fun x₀ _ ↦ hP₀V x₀)
  filter_upwards [hP hW_nhds] with n hn
  have hsup_nonneg : 0 ≤ ⨆ x : S,
      |angularHalfspaceDepth (P n : Measure S) x - angularHalfspaceDepth (P₀ : Measure S) x| :=
    le_ciSup_of_le (abs_angularHalfspaceDepth_sub_bddAbove (P n : Measure S) (P₀ : Measure S))
      (Classical.arbitrary S) (abs_nonneg _)
  have hsup_le : (⨆ x : S, |angularHalfspaceDepth (P n : Measure S) x -
        angularHalfspaceDepth (P₀ : Measure S) x|) ≤ 2 * δ := by
    refine ciSup_le fun y ↦ ?_
    obtain ⟨x₀, hx₀t, hyU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact le_of_lt (hUV x₀ y hyU (P n) (Set.mem_iInter₂.1 hn x₀ hx₀t))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]; dsimp [δ] at hsup_le; linarith

/-- Uniform angular distribution on `[-1 / (n + 2), 1 / (n + 2)]` parametrizing the spherical cap
arc of radius `1 / (n + 2)` around `eLast 2`. -/
noncomputable def capAngleMeasure (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((2 * (1 / ((n : ℝ) + 2)))⁻¹) •
    volume.restrict (Set.Icc (-(1 / ((n : ℝ) + 2))) (1 / ((n : ℝ) + 2)))

theorem capAngleMeasure_def (n : ℕ) :
    capAngleMeasure n = ENNReal.ofReal ((2 * (1 / ((n : ℝ) + 2)))⁻¹) •
        volume.restrict (Set.Icc (-(1 / ((n : ℝ) + 2))) (1 / ((n : ℝ) + 2))) := (rfl)

/-- Uniform probability measure on the spherical cap of geodesic radius `1 / (n + 2)` around
`eLast 2` on `S¹` (`EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def sphericalCapArcMeasure (n : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (capAngleMeasure n).map (TauCeti.greatCircle (eLast 2)
    ⟨EuclideanSpace.single 0 1, by simp⟩ (by simp [coe_eLast, EuclideanSpace.inner_single_left]))

theorem sphericalCapArcMeasure_def (n : ℕ) :
    sphericalCapArcMeasure n = (capAngleMeasure n).map (TauCeti.greatCircle (eLast 2)
        ⟨EuclideanSpace.single 0 1, by simp⟩
        (by simp [coe_eLast, EuclideanSpace.inner_single_left])) := (rfl)

private lemma continuous_greatCircle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : Sph E) (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    Continuous (TauCeti.greatCircle p q hpq) := by
  refine Continuous.subtype_mk ?_ _
  have heq : (fun θ : ℝ ↦ (TauCeti.greatCircle p q hpq θ : E)) =
      fun θ ↦ Real.cos θ • (p : E) + Real.sin θ • (q : E) := by
    funext θ; simp [TauCeti.greatCircle_def]
  rw [heq]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma capAngleMeasure_univ (n : ℕ) : capAngleMeasure n Set.univ = 1 := by
  let r : ℝ := 1 / ((n : ℝ) + 2); have hr : 0 < r := by dsimp [r]; positivity
  rw [capAngleMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have hlen : r - -r = 2 * r := by ring
  change ENNReal.ofReal ((2 * r)⁻¹) * ENNReal.ofReal (r - -r) = 1
  rw [hlen, ← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

scoped instance instIsProbabilityMeasureCapAngleMeasure (n : ℕ) :
    IsProbabilityMeasure (capAngleMeasure n) := ⟨capAngleMeasure_univ n⟩

scoped instance instIsProbabilityMeasureSphericalCapArcMeasure (n : ℕ) :
    IsProbabilityMeasure (sphericalCapArcMeasure n) := by
  rw [sphericalCapArcMeasure_def]
  exact isProbabilityMeasure_map_of_measurable (continuous_greatCircle _ _ _).measurable

private lemma capAngleMeasure_real_Icc (n : ℕ) {a b : ℝ}
    (ha : -(1 / ((n : ℝ) + 2)) ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / ((n : ℝ) + 2)) :
    (capAngleMeasure n).real (Set.Icc a b) = (b - a) / (2 * (1 / ((n : ℝ) + 2))) := by
  let r : ℝ := 1 / ((n : ℝ) + 2); have hr : 0 < r := by dsimp [r]; positivity
  rw [measureReal_def, capAngleMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc a b ∩ Set.Icc (-r) r = Set.Icc a b :=
    Set.inter_eq_left.2 (Set.Icc_subset_Icc ha hb)
  change ((ENNReal.ofReal ((2 * r)⁻¹)) * volume (Set.Icc a b ∩ Set.Icc (-r) r)).toReal = _
  rw [hinter, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (sub_nonneg.2 hab)]; ring

/-- **Non-smooth counterexample to Theorem 10 (`arxiv.tex:525`)**: on `S¹`, the spherical cap
measures `sphericalCapArcMeasure n` converge weakly to `Measure.dirac (eLast 2)`, with
`angularHalfspaceDepth (Measure.dirac (eLast 2)) (eLast 2) = 1` and
`angularHalfspaceDepth (sphericalCapArcMeasure n) (eLast 2) = 1 / 2` for all `n`, so uniform
convergence of `angularHalfspaceDepth` fails. -/
theorem not_tendsto_iSup_abs_angularHalfspaceDepth_sub_dirac :
    let P₀ : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (Measure.dirac (eLast 2)).toProbabilityMeasure
    let P : ℕ → ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      fun n ↦ (sphericalCapArcMeasure n).toProbabilityMeasure
    Tendsto P atTop (𝓝 P₀) ∧ angularHalfspaceDepth (P₀ : Measure _) (eLast 2) = 1 ∧
      (∀ n : ℕ, angularHalfspaceDepth (P n : Measure _) (eLast 2) = 1 / 2) ∧
      ¬ Tendsto (fun n : ℕ ↦ ⨆ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          |angularHalfspaceDepth (P n : Measure _) x -
            angularHalfspaceDepth (P₀ : Measure _) x|)
        atTop (𝓝 0) := by
  intro P₀ P
  let q₀ : Sph (Euc 2) := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hpq : ⟪(eLast 2 : Euc 2), (q₀ : Euc 2)⟫ = 0 := by
    simp [q₀, coe_eLast, EuclideanSpace.inner_single_left]
  let γ : ℝ → Sph (Euc 2) := TauCeti.greatCircle (eLast 2) q₀ hpq
  have hγ_cont : Continuous γ := continuous_greatCircle _ _ _
  have hγ_inner : ∀ (θ : ℝ) (u : Sph (Euc 2)),
      ⟪(γ θ : Euc 2), (u : Euc 2)⟫ = Real.cos θ * (u : Euc 2) 1 + Real.sin θ * (u : Euc 2) 0 := by
    intro θ u
    simp only [γ, TauCeti.greatCircle_def, inner_add_left, real_inner_smul_left, inner_eLast_left]
    simp [q₀, EuclideanSpace.inner_single_left]
  have hweak : Tendsto P atTop (𝓝 P₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1
      (f.continuous.comp hγ_cont).continuousAt (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    let r : ℝ := 1 / ((n : ℝ) + 2); have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_lt_δ : r < δ := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      have hd_pos : 0 < (n : ℝ) + 2 := by positivity
      have hN' : 1 < δ * (N : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hδ_pos).1 hN
      dsimp [r]; rw [div_lt_iff₀ hd_pos]; nlinarith
    have hP_int : ∫ x, f x ∂(P n : Measure _) = ∫ θ, f (γ θ) ∂(capAngleMeasure n) := by
      change ∫ x, f x ∂(sphericalCapArcMeasure n) = _; rw [sphericalCapArcMeasure_def]
      exact integral_map hγ_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable
    have hP₀_int : ∫ x, f x ∂(P₀ : Measure _) = f (γ 0) := by
      change ∫ x, f x ∂(Measure.dirac (eLast 2)) = _
      rw [integral_dirac, show γ 0 = eLast 2 from TauCeti.greatCircle_zero _ _ _]
    have hint_f : Integrable (fun θ : ℝ ↦ f (γ θ)) (capAngleMeasure n) :=
      Integrable.of_bound (f.continuous.comp hγ_cont).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun θ ↦ f.norm_coe_le_norm (γ θ))
    rw [hP_int, hP₀_int, Real.dist_eq, show (∫ θ, f (γ θ) ∂(capAngleMeasure n)) - f (γ 0) =
        ∫ θ, (f (γ θ) - f (γ 0)) ∂(capAngleMeasure n) by
        rw [integral_sub hint_f (integrable_const _), integral_const, probReal_univ, one_smul]]
    have hae : ∀ᵐ θ ∂(capAngleMeasure n), |f (γ θ) - f (γ 0)| ≤ ε / 2 := by
      have hsupp : ∀ᵐ θ ∂(capAngleMeasure n), θ ∈ Set.Icc (-r) r := by
        rw [ae_iff, capAngleMeasure_def, smul_apply, Measure.restrict_apply' measurableSet_Icc]
        have hinter : {θ | θ ∉ Set.Icc (-r) r} ∩ Set.Icc (-r) r = ∅ := by ext θ; simp
        rw [hinter, measure_empty, smul_zero]
      filter_upwards [hsupp] with θ hθ
      have hdist0 : dist θ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact le_of_lt (by simpa [Real.dist_eq] using hδ hdist0)
    calc |∫ θ, (f (γ θ) - f (γ 0)) ∂(capAngleMeasure n)|
        ≤ ∫ θ, |f (γ θ) - f (γ 0)| ∂(capAngleMeasure n) := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, (ε / 2) ∂(capAngleMeasure n) :=
          integral_mono_ae (hint_f.sub (integrable_const _)).abs (integrable_const _) hae
      _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
      _ < ε := by linarith
  have hdepth₀ : angularHalfspaceDepth (P₀ : Measure _) (eLast 2) = 1 := by
    refine le_antisymm (angularHalfspaceDepth_le_one _ _) ?_
    rw [le_angularHalfspaceDepth_iff]; intro u hu
    change (Measure.dirac (eLast 2)).real (Metric.closedHemisphere (u : _)) ≥ 1
    rw [measureReal_def, Measure.dirac_apply' _ (Metric.isClosed_closedHemisphere _).measurableSet,
      Set.indicator_of_mem hu, Pi.one_apply, ENNReal.toReal_one]
  have hdepth_n : ∀ n : ℕ, angularHalfspaceDepth (P n : Measure _) (eLast 2) = 1 / 2 := by
    intro n; let r : ℝ := 1 / ((n : ℝ) + 2); have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_lt_pi2 : r < Real.pi / 2 := by
      have hr_le : r ≤ 1 / 2 := by
        dsimp [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [Real.pi_gt_three]
    have hhalf : (r - 0) / (2 * r) = 1 / 2 := by
      rw [sub_zero, div_mul_cancel_right₀ hr_pos.ne' 2, one_div]
    have hhalf_neg : (0 - -r) / (2 * r) = 1 / 2 := by
      rw [zero_sub, neg_neg, div_mul_cancel_right₀ hr_pos.ne' 2, one_div]
    refine le_antisymm ?_ ?_
    · have hpq_mem : eLast 2 ∈ Metric.closedHemisphere (q₀ : Euc 2) :=
        Metric.mem_closedHemisphere.2 hpq.ge
      have hq_mass : (P n : Measure _).real (Metric.closedHemisphere (q₀ : Euc 2)) ≤ 1 / 2 := by
        change (sphericalCapArcMeasure n).real (Metric.closedHemisphere (q₀ : Euc 2)) ≤ 1 / 2
        rw [measureReal_def, sphericalCapArcMeasure_def,
          Measure.map_apply hγ_cont.measurable (Metric.isClosed_closedHemisphere _).measurableSet,
          ← measureReal_def]
        have hsub : γ ⁻¹' Metric.closedHemisphere (q₀ : Euc 2) ∩ Set.Icc (-r) r ⊆ Set.Icc 0 r := by
          intro θ ⟨hθH, hθI⟩
          rw [Set.mem_preimage, Metric.mem_closedHemisphere, hγ_inner] at hθH
          simp only [q₀, PiLp.ofLp_single, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true,
            Pi.single_eq_of_ne, Pi.single_eq_same, mul_zero, zero_add, mul_one] at hθH
          refine ⟨?_, hθI.2⟩; by_contra hneg; push Not at hneg
          linarith [Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [hθI.1])]
        have heq_r : (capAngleMeasure n).real (γ ⁻¹' Metric.closedHemisphere (q₀ : Euc 2)) =
            (capAngleMeasure n).real
              (γ ⁻¹' Metric.closedHemisphere (q₀ : Euc 2) ∩ Set.Icc (-r) r) := by
          rw [measureReal_def, measureReal_def, capAngleMeasure_def, smul_apply, smul_apply,
            Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc,
            Set.inter_assoc, Set.inter_self]
        have hle1 := heq_r ▸ measureReal_mono (μ := capAngleMeasure n) hsub
        rwa [capAngleMeasure_real_Icc n (by linarith) hr_pos.le le_rfl, hhalf] at hle1
      exact le_trans (angularHalfspaceDepth_le_measureReal_closedHemisphere _ hpq_mem) hq_mass
    · rw [le_angularHalfspaceDepth_iff]; intro u hu
      have hu1 : 0 ≤ (u : Euc 2) 1 := by
        have := Metric.mem_closedHemisphere.1 hu; rwa [inner_eLast_left] at this
      change 1 / 2 ≤ (sphericalCapArcMeasure n).real (Metric.closedHemisphere (u : Euc 2))
      rw [measureReal_def, sphericalCapArcMeasure_def,
        Measure.map_apply hγ_cont.measurable (Metric.isClosed_closedHemisphere _).measurableSet,
        ← measureReal_def]
      by_cases hu0 : 0 ≤ (u : Euc 2) 0
      · have hsub : Set.Icc 0 r ⊆ γ ⁻¹' Metric.closedHemisphere (u : Euc 2) := by
          intro θ hθ; rw [Set.mem_preimage, Metric.mem_closedHemisphere, hγ_inner]
          exact add_nonneg
            (mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hu1)
            (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])) hu0)
        have hle := measureReal_mono (μ := capAngleMeasure n) hsub
        rwa [capAngleMeasure_real_Icc n (by linarith) hr_pos.le le_rfl, hhalf] at hle
      · push Not at hu0
        have hsub : Set.Icc (-r) 0 ⊆ γ ⁻¹' Metric.closedHemisphere (u : Euc 2) := by
          intro θ hθ; rw [Set.mem_preimage, Metric.mem_closedHemisphere, hγ_inner]
          exact add_nonneg
            (mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hu1)
            (mul_nonneg_of_nonpos_of_nonpos
              (Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 (by linarith [hθ.1])) hu0.le)
        have hle := measureReal_mono (μ := capAngleMeasure n) hsub
        rwa [capAngleMeasure_real_Icc n le_rfl (by linarith) (by linarith), hhalf_neg] at hle
  refine ⟨hweak, hdepth₀, hdepth_n, fun ht ↦ ?_⟩
  have hlower : ∀ n : ℕ, 1 / 2 ≤ ⨆ x : Sph (Euc 2), |angularHalfspaceDepth (P n : Measure _) x -
        angularHalfspaceDepth (P₀ : Measure _) x| := by
    intro n
    have hle := le_ciSup
      (abs_angularHalfspaceDepth_sub_bddAbove (P n : Measure _) (P₀ : Measure _)) (eLast 2)
    rw [hdepth_n n, hdepth₀] at hle; norm_num at hle; exact hle
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 ht (1 / 2) (by norm_num)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (by norm_num) (hlower n))] at hn
  linarith [hlower n]

end UniformContinuityInMeasure

end Papers.arxiv_2402_08285
