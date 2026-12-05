module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2402_18323.MeasurableSignals

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Metric and Polish Space Structure on Measurable Control Signals

This module formalizes the $L^1$-type metric on $\mathcal{U}_M$, sharpness counterexamples for the
duration weight and Polishness hypotheses on $U$, and the Polish space theorem for $\mathcal{U}_M$
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2402.18323».MeasurableSignal.paperRawSignalDist`,
  `Papers.«arxiv-2402.18323».not_triangle_paperRawSignalDist`: unweighted formula and counterexample
  on $U = [0, 3]$ showing triangle-inequality failure when $\mathrm{diam}(U) > 2$.
- `Papers.«arxiv-2402.18323».MeasurableSignal.durationWeight`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.instMetricSpaceMeasurableSignal`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.dist_eq_paperRawSignalDist_of_diam_le_two`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.isometry_const_one`: sharp repaired metric on
  $\mathcal{U}_M$ agreeing with `paperRawSignalDist` when $\mathrm{diam}(U) \le 2$.
- `Papers.«arxiv-2402.18323».MeasurableSignal.instCompleteSpaceMeasurableSignal`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.instSeparableSpaceMeasurableSignal`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.polishSpace_measurableSignal`: completeness,
  separability, and Polishness of $\mathcal{U}_M$.
- `Papers.«arxiv-2402.18323».RationalUnitInterval`,
  `Papers.«arxiv-2402.18323».not_completeSpace_measurableSignal_rationalUnitInterval`,
  `Papers.«arxiv-2402.18323».DiscreteReal`,
  `Papers.«arxiv-2402.18323».not_separableSpace_measurableSignal_discreteReal`: counterexamples
  showing completeness and separability of $\mathcal{U}_M$ require those hypotheses on $U$.

## Source correspondence

- `main.tex` (`arXiv:2402.18323v1`):
  - Definition `\label{def:MetricOnU}` (lines 635–641): `MeasurableSignal.paperRawSignalDist`,
    `not_triangle_paperRawSignalDist`, `MeasurableSignal.durationWeight`,
    `MeasurableSignal.instMetricSpaceMeasurableSignal`,
    `MeasurableSignal.dist_eq_paperRawSignalDist_of_diam_le_two`.
  - Proposition `\label{prop:UPolish}` (lines 666–682):
    `not_completeSpace_measurableSignal_rationalUnitInterval`,
    `not_separableSpace_measurableSignal_discreteReal`,
    `MeasurableSignal.instCompleteSpaceMeasurableSignal`,
    `MeasurableSignal.instSeparableSpaceMeasurableSignal`,
    `MeasurableSignal.polishSpace_measurableSignal`.

## Formalization notes

1. In `\label{def:MetricOnU}`, unweighted $|T_1 - T_2|$ violates the triangle inequality when
   $\mathrm{diam}(U) > 2$ (`not_triangle_paperRawSignalDist`); weighting by
   $\max(1, \mathrm{diam}(U)/2)$ (`MeasurableSignal.durationWeight`) yields a metric agreeing with
   `paperRawSignalDist` whenever $\mathrm{diam}(U) \le 2$.
2. In `\label{prop:UPolish}`, boundedness of $d_U$ alone does not make $\mathcal{U}_M$ Polish:
   completeness fails for $[0, 1] \cap \mathbb{Q}$ and separability fails for $\mathbb{R}$ with the
   $\{0, 1\}$ discrete metric. When $(U, d_U)$ is a bounded Polish metric space, $\mathcal{U}_M$ is
   Polish.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_18323

namespace MeasurableSignal

/-! ### 1. $L^1$-type metric on $\mathcal{U}_M$ -/

/-- Literal unweighted distance formula
$\int_0^{\min(T_1, T_2)} d_U(\bar u_1(t), \bar u_2(t))\,dt + |T_1 - T_2|$. -/
noncomputable def paperRawSignalDist {U : Type*} [MetricSpace U]
    (u₁ u₂ : MeasurableSignal U) : ℝ :=
  (∫ t in Set.Ico (0 : ℝ) ((min u₁.duration u₂.duration : ℝ≥0) : ℝ),
    dist ((u₁.toAEEqFun : ℝ → U) t) ((u₂.toAEEqFun : ℝ → U) t)) +
    |(u₁.duration : ℝ) - u₂.duration|

/-- Duration penalty weight $\max(1, \mathrm{diam}(U) / 2)$, the sharp constant ensuring the
triangle inequality across signals of differing durations. -/
noncomputable def durationWeight (U : Type*) [MetricSpace U] : ℝ :=
  max 1 (Metric.diam (Set.univ : Set U) / 2)

theorem one_le_durationWeight (U : Type*) [MetricSpace U] : 1 ≤ durationWeight U :=
  le_max_left 1 _

theorem durationWeight_pos (U : Type*) [MetricSpace U] : 0 < durationWeight U :=
  lt_of_lt_of_le zero_lt_one (one_le_durationWeight U)

theorem diam_le_two_mul_durationWeight (U : Type*) [MetricSpace U] :
    Metric.diam (Set.univ : Set U) ≤ 2 * durationWeight U := by
  dsimp only [durationWeight]
  linarith [le_max_right (1 : ℝ) (Metric.diam (Set.univ : Set U) / 2)]

theorem durationWeight_eq_one_of_diam_le_two {U : Type*} [MetricSpace U]
    (h : Metric.diam (Set.univ : Set U) ≤ 2) : durationWeight U = 1 :=
  max_eq_left (by linarith)

section Metric

variable {U : Type*} [MetricSpace U] [BoundedSpace U]

private lemma integrableOn_dist_of_meas {f g : ℝ → U} {a b : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ico a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ico a b))) :
    IntegrableOn (fun t ↦ dist (f t) (g t)) (Set.Ico a b) volume :=
  (integrableOn_const (C := Metric.diam (Set.univ : Set U)) measure_Ico_lt_top.ne).mono'
    (hf.dist hg) (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _))

/-- Pointwise distance between two measurable signals is integrable on any subinterval of their
common domain $[0, \min(|\bar u_1|, |\bar u_2|))$. -/
theorem integrableOn_dist_toAEEqFun (u₁ u₂ : MeasurableSignal U) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ ((min u₁.duration u₂.duration : ℝ≥0) : ℝ)) :
    IntegrableOn (fun t ↦ dist ((u₁.toAEEqFun : ℝ → U) t) ((u₂.toAEEqFun : ℝ → U) t))
      (Set.Ico a b) volume := by
  rcases le_or_gt b a with hba | _
  · simp [Set.Ico_eq_empty_of_le hba]
  · exact integrableOn_dist_of_meas
      (u₁.toAEEqFun.aestronglyMeasurable.mono_measure (Measure.restrict_mono
        (Set.Ico_subset_Ico ha (hb.trans (NNReal.coe_le_coe.2 (min_le_left _ _)))) le_rfl))
      (u₂.toAEEqFun.aestronglyMeasurable.mono_measure (Measure.restrict_mono
        (Set.Ico_subset_Ico ha (hb.trans (NNReal.coe_le_coe.2 (min_le_right _ _)))) le_rfl))

omit [BoundedSpace U] in
noncomputable instance instDistMeasurableSignal : Dist (MeasurableSignal U) where
  dist u₁ u₂ :=
    (∫ t in Set.Ico (0 : ℝ) ((min u₁.duration u₂.duration : ℝ≥0) : ℝ),
      dist ((u₁.toAEEqFun : ℝ → U) t) ((u₂.toAEEqFun : ℝ → U) t)) +
      durationWeight U * |(u₁.duration : ℝ) - u₂.duration|

omit [BoundedSpace U] in
theorem dist_eq (u₁ u₂ : MeasurableSignal U) :
    dist u₁ u₂ =
      (∫ t in Set.Ico (0 : ℝ) ((min u₁.duration u₂.duration : ℝ≥0) : ℝ),
        dist ((u₁.toAEEqFun : ℝ → U) t) ((u₂.toAEEqFun : ℝ → U) t)) +
        durationWeight U * |(u₁.duration : ℝ) - u₂.duration| := rfl

omit [BoundedSpace U] in
/-- Whenever $\mathrm{diam}(U) \le 2$, the metric on `MeasurableSignal U` agrees identically with
`paperRawSignalDist`. -/
theorem dist_eq_paperRawSignalDist_of_diam_le_two
    (h : Metric.diam (Set.univ : Set U) ≤ 2) (u₁ u₂ : MeasurableSignal U) :
    dist u₁ u₂ = paperRawSignalDist u₁ u₂ := by
  simp [dist_eq, paperRawSignalDist, durationWeight_eq_one_of_diam_le_two h]

omit [BoundedSpace U] in
/-- Distance from `u` to a signal built via `mkOfAEStronglyMeasurable`. -/
theorem dist_mkOfAEStronglyMeasurable (u : MeasurableSignal U) (T : ℝ≥0) (f : ℝ → U)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T))) :
    dist u (mkOfAEStronglyMeasurable T f hf) =
      (∫ t in Set.Ico (0 : ℝ) ((min u.duration T : ℝ≥0) : ℝ),
        dist ((u.toAEEqFun : ℝ → U) t) (f t)) +
      durationWeight U * |(u.duration : ℝ) - T| := by
  rw [dist_eq]; set w := mkOfAEStronglyMeasurable T f hf
  have hwd : w.duration = T := duration_mkOfAEStronglyMeasurable T f hf
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) ((min u.duration w.duration : ℝ≥0) : ℝ)),
      dist ((u.toAEEqFun : ℝ → U) t) ((w.toAEEqFun : ℝ → U) t) =
        dist ((u.toAEEqFun : ℝ → U) t) (f t) := by
    rw [ae_restrict_iff' measurableSet_Ico]
    filter_upwards [coeFn_mkOfAEStronglyMeasurable T f hf] with t ht ht_mem
    rw [ht (Set.Ico_subset_Ico_right
      (by rw [← hwd]; exact NNReal.coe_le_coe.2 (min_le_right _ _)) ht_mem)]
  rw [integral_congr_ae hae, hwd]

noncomputable instance instMetricSpaceMeasurableSignal : MetricSpace (MeasurableSignal U) where
  dist_self u := by simp [dist_eq]
  dist_comm u₁ u₂ := by
    simp only [dist_eq, min_comm u₁.duration u₂.duration, dist_comm, abs_sub_comm]
  dist_triangle u₁ u₂ u₃ := by
    simp only [dist_eq]
    set M₁₃ : ℝ := ((min u₁.duration u₃.duration : ℝ≥0) : ℝ)
    set M₁₂ : ℝ := ((min u₁.duration u₂.duration : ℝ≥0) : ℝ)
    set M₂₃ : ℝ := ((min u₂.duration u₃.duration : ℝ≥0) : ℝ)
    rcases le_or_gt M₁₃ (u₂.duration : ℝ) with hM | hM
    · have h12 : M₁₃ ≤ M₁₂ := by
        simp only [M₁₃, M₁₂, NNReal.coe_min]; exact le_min (min_le_left _ _) hM
      have h23 : M₁₃ ≤ M₂₃ := by
        simp only [M₁₃, M₂₃, NNReal.coe_min]; exact le_min hM (min_le_right _ _)
      have h12f := integrableOn_dist_toAEEqFun u₁ u₂ le_rfl le_rfl
      have h23f := integrableOn_dist_toAEEqFun u₂ u₃ le_rfl le_rfl
      have h12' := h12f.mono_set (Set.Ico_subset_Ico_right h12)
      have h23' := h23f.mono_set (Set.Ico_subset_Ico_right h23)
      have h_int : (∫ t in Set.Ico (0 : ℝ) M₁₃, dist ((u₁.toAEEqFun : ℝ → U) t)
            ((u₃.toAEEqFun : ℝ → U) t)) ≤
          (∫ t in Set.Ico (0 : ℝ) M₁₂, dist ((u₁.toAEEqFun : ℝ → U) t)
            ((u₂.toAEEqFun : ℝ → U) t)) +
          (∫ t in Set.Ico (0 : ℝ) M₂₃, dist ((u₂.toAEEqFun : ℝ → U) t)
            ((u₃.toAEEqFun : ℝ → U) t)) :=
        ((setIntegral_mono (integrableOn_dist_toAEEqFun u₁ u₃ le_rfl le_rfl)
          (h12'.add h23') fun _ ↦ dist_triangle _ _ _).trans_eq (integral_add h12' h23')).trans
          (add_le_add (setIntegral_mono_set h12f (Eventually.of_forall fun _ ↦ dist_nonneg)
            (Eventually.of_forall (Set.Ico_subset_Ico_right h12)))
            (setIntegral_mono_set h23f (Eventually.of_forall fun _ ↦ dist_nonneg)
              (Eventually.of_forall (Set.Ico_subset_Ico_right h23))))
      linarith [mul_le_mul_of_nonneg_left
        (abs_sub_le (u₁.duration : ℝ) (u₂.duration : ℝ) (u₃.duration : ℝ))
        (durationWeight_pos U).le]
    · have hT2_lt1 : u₂.duration < u₁.duration := by
        exact_mod_cast hM.trans_le (by simp only [M₁₃, NNReal.coe_min]; exact min_le_left _ _)
      have hT2_lt3 : u₂.duration < u₃.duration := by
        exact_mod_cast hM.trans_le (by simp only [M₁₃, NNReal.coe_min]; exact min_le_right _ _)
      have hM12 : M₁₂ = (u₂.duration : ℝ) := by simp [M₁₂, hT2_lt1.le]
      have hM23 : M₂₃ = (u₂.duration : ℝ) := by simp [M₂₃, hT2_lt3.le]
      have h13l := integrableOn_dist_toAEEqFun u₁ u₃ le_rfl hM.le
      have h13r := integrableOn_dist_toAEEqFun u₁ u₃ (NNReal.coe_nonneg u₂.duration) le_rfl
      have h12 := integrableOn_dist_toAEEqFun u₁ u₂ le_rfl hM12.ge
      have h23 := integrableOn_dist_toAEEqFun u₂ u₃ le_rfl hM23.ge
      rw [hM12, hM23]
      have hleft := (setIntegral_mono h13l (h12.add h23) fun _ ↦ dist_triangle _ _ _).trans_eq
        (integral_add h12 h23)
      have hright : (∫ t in Set.Ico (u₂.duration : ℝ) M₁₃, dist ((u₁.toAEEqFun : ℝ → U) t)
            ((u₃.toAEEqFun : ℝ → U) t)) ≤ 2 * durationWeight U * (M₁₃ - (u₂.duration : ℝ)) := by
        refine (setIntegral_mono h13r (integrableOn_const measure_Ico_lt_top.ne) fun _ ↦
          (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _)).trans
            (diam_le_two_mul_durationWeight U)).trans_eq ?_
        rw [setIntegral_const, Real.volume_real_Ico_of_le hM.le, smul_eq_mul, mul_comm]
      have hsplit : (∫ t in Set.Ico (0 : ℝ) M₁₃,
            dist ((u₁.toAEEqFun : ℝ → U) t) ((u₃.toAEEqFun : ℝ → U) t)) =
          (∫ t in Set.Ico (0 : ℝ) (u₂.duration : ℝ),
            dist ((u₁.toAEEqFun : ℝ → U) t) ((u₃.toAEEqFun : ℝ → U) t)) +
          (∫ t in Set.Ico (u₂.duration : ℝ) M₁₃,
            dist ((u₁.toAEEqFun : ℝ → U) t) ((u₃.toAEEqFun : ℝ → U) t)) := by
        rw [(Set.Ico_union_Ico_eq_Ico (NNReal.coe_nonneg u₂.duration) hM.le).symm,
          setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico h13l h13r]
      have h_id : 2 * (M₁₃ - (u₂.duration : ℝ)) + |(u₁.duration : ℝ) - u₃.duration| =
          |(u₁.duration : ℝ) - u₂.duration| + |(u₂.duration : ℝ) - u₃.duration| := by
        rw [abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hT2_lt1)),
          abs_of_neg (sub_neg.2 (NNReal.coe_lt_coe.2 hT2_lt3))]
        simp only [M₁₃, NNReal.coe_min]
        rcases le_total (u₁.duration : ℝ) (u₃.duration : ℝ) with hle | hle
        · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle)]; ring
        · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]; ring
      linarith [hsplit, hleft, hright, show
        2 * durationWeight U * (M₁₃ - (u₂.duration : ℝ)) +
          durationWeight U * |(u₁.duration : ℝ) - u₃.duration| =
          durationWeight U * |(u₁.duration : ℝ) - u₂.duration| +
          durationWeight U * |(u₂.duration : ℝ) - u₃.duration| by
        linear_combination durationWeight U * h_id]
  eq_of_dist_eq_zero {u₁ u₂} h0 := by
    simp only [dist_eq] at h0
    have hint_nn : 0 ≤ ∫ t in Set.Ico (0 : ℝ) ((min u₁.duration u₂.duration : ℝ≥0) : ℝ),
        dist ((u₁.toAEEqFun : ℝ → U) t) ((u₂.toAEEqFun : ℝ → U) t) :=
      setIntegral_nonneg measurableSet_Ico fun _ _ ↦ dist_nonneg
    have hdur_nn : 0 ≤ durationWeight U * |(u₁.duration : ℝ) - u₂.duration| :=
      mul_nonneg (durationWeight_pos U).le (abs_nonneg _)
    have hd : u₁.duration = u₂.duration := NNReal.eq (sub_eq_zero.1 (abs_eq_zero.1
      ((mul_eq_zero.1 (by linarith)).resolve_left (durationWeight_pos U).ne')))
    have hint0 : (∫ t in Set.Ico (0 : ℝ) (u₁.duration : ℝ),
        dist ((u₁.toAEEqFun : ℝ → U) t) ((u₂.toAEEqFun : ℝ → U) t)) = 0 := by
      have hmin : ((min u₁.duration u₂.duration : ℝ≥0) : ℝ) = u₁.duration := by simp [hd]
      linarith [hmin ▸ h0]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ dist_nonneg)
      (integrableOn_dist_toAEEqFun u₁ u₂ le_rfl (by simp [hd]))).1 hint0
    exact ext_iff.2 ⟨hd, by filter_upwards [hae] with t ht using dist_eq_zero.1 ht⟩

omit [BoundedSpace U] in
/-- Distance between two constant signals of equal duration `T` is `T * dist u₁ u₂`. -/
theorem dist_const_const (u₁ u₂ : U) (T : ℝ≥0) :
    dist (const u₁ T) (const u₂ T) = (T : ℝ) * dist u₁ u₂ := by
  simp only [dist_eq, duration_const, min_self, sub_self, abs_zero, mul_zero, add_zero]
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) T),
      dist (((const u₁ T).toAEEqFun : ℝ → U) t) (((const u₂ T).toAEEqFun : ℝ → U) t) =
        dist u₁ u₂ := by
    rw [ae_restrict_iff' measurableSet_Ico]
    filter_upwards [coeFn_const u₁ T, coeFn_const u₂ T] with t ht1 ht2 hm; rw [ht1 hm, ht2 hm]
  rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ico_of_le (NNReal.coe_nonneg T),
    sub_zero, smul_eq_mul]

/-- The map $u \mapsto \mathrm{const}(u, 1)$ is an isometric embedding of $U$ into
`MeasurableSignal U`. -/
theorem isometry_const_one : Isometry (fun u : U ↦ const u 1) :=
  Isometry.of_dist_eq fun u₁ u₂ ↦ by rw [dist_const_const, NNReal.coe_one, one_mul]

/-! ### 2. Completeness of $\mathcal{U}_M$ -/

omit [BoundedSpace U] in
private lemma dist_duration_le_dist (u₁ u₂ : MeasurableSignal U) :
    dist u₁.duration u₂.duration ≤ dist u₁ u₂ := by
  rw [NNReal.dist_eq, dist_eq]
  have hint : 0 ≤ ∫ t in Set.Ico (0 : ℝ) ((min u₁.duration u₂.duration : ℝ≥0) : ℝ),
      dist ((u₁.toAEEqFun : ℝ → U) t) ((u₂.toAEEqFun : ℝ → U) t) :=
    setIntegral_nonneg measurableSet_Ico fun _ _ ↦ dist_nonneg
  nlinarith [one_le_durationWeight U, abs_nonneg ((u₁.duration : ℝ) - u₂.duration)]

private lemma exists_fast_cauchy_subseq {u : ℕ → MeasurableSignal U} (hu : CauchySeq u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, dist (u (φ k)) (u (φ (k + 1))) < (1 / 2 : ℝ) ^ k := by
  choose N hN using fun k : ℕ ↦ Metric.cauchySeq_iff.1 hu ((1 / 2 : ℝ) ^ k) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev ↦ max (prev + 1) (N (k + 1)))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_max_left _ _), fun k ↦ ?_⟩
  have hk : N k ≤ φ k := by cases k <;> [exact le_rfl; exact le_max_right _ _]
  exact hN k (φ k) hk (φ (k + 1)) (hk.trans (le_trans (Nat.le_succ _) (le_max_left _ _)))

omit [BoundedSpace U] in
private noncomputable def extendByConst [Nonempty U] (u : MeasurableSignal U) : ℝ → U := by
  classical
  exact (Set.Iio (u.duration : ℝ)).piecewise (u.toAEEqFun : ℝ → U) (fun _ ↦ Classical.arbitrary U)

omit [BoundedSpace U] in
private lemma aestronglyMeasurable_extendByConst [Nonempty U] (u : MeasurableSignal U) (T : ℝ≥0) :
    AEStronglyMeasurable (extendByConst u) (volume.restrict (Set.Ico (0 : ℝ) T)) := by
  classical
  refine AEStronglyMeasurable.piecewise measurableSet_Iio.nullMeasurableSet ?_
    aestronglyMeasurable_const
  rw [Measure.restrict_restrict measurableSet_Iio]
  exact u.toAEEqFun.aestronglyMeasurable.mono_measure (Measure.restrict_mono
    (s := Set.Iio (u.duration : ℝ) ∩ Set.Ico 0 T) (s' := Set.Ico 0 u.duration)
    (fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩) le_rfl)

/-- When $U$ is a nonempty complete bounded metric space, `MeasurableSignal U` is complete. -/
noncomputable instance instCompleteSpaceMeasurableSignal [CompleteSpace U] [Nonempty U] :
    CompleteSpace (MeasurableSignal U) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hdur_cauchy : CauchySeq (fun n ↦ (u n).duration) :=
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      exact ⟨N, fun m hm n hn ↦ (dist_duration_le_dist (u m) (u n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hdur_cauchy
  by_cases hT0 : T = 0
  · subst hT0; refine ⟨empty, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    have hT' : Tendsto (fun n ↦ durationWeight U * ((u n).duration : ℝ)) atTop (𝓝 0) := by
      simpa using ((NNReal.continuous_coe.tendsto 0).comp hT).const_mul (durationWeight U)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hT') ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (durationWeight_pos U).le
      (NNReal.coe_nonneg _))] at hlt
    simpa [dist_eq, abs_of_nonneg (NNReal.coe_nonneg _)] using hlt
  · obtain ⟨φ, hφ_mono, hφ_dist⟩ := exists_fast_cauchy_subseq hu
    let v : ℕ → MeasurableSignal U := u ∘ φ
    have hv_dur : Tendsto (fun k ↦ ((v k).duration : ℝ)) atTop (𝓝 (T : ℝ)) :=
      (NNReal.continuous_coe.tendsto T).comp (hT.comp hφ_mono.tendsto_atTop)
    let g : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ by
      classical
      exact ENNReal.ofReal
        ((Set.Iio ((min (v k).duration (v (k + 1)).duration : ℝ≥0) : ℝ)).piecewise
          (fun s ↦ dist (((v k).toAEEqFun : ℝ → U) s) (((v (k + 1)).toAEEqFun : ℝ → U) s))
          (fun _ ↦ 0) t)
    have hg_meas : ∀ k, AEMeasurable (g k) (volume.restrict (Set.Ico (0 : ℝ) T)) := fun k ↦ by
      classical
      refine ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (AEStronglyMeasurable.piecewise measurableSet_Iio.nullMeasurableSet ?_
          aestronglyMeasurable_const).aemeasurable
      rw [Measure.restrict_restrict measurableSet_Iio]
      exact (integrableOn_dist_toAEEqFun (v k) (v (k + 1)) le_rfl le_rfl).aestronglyMeasurable
        |>.mono_measure (Measure.restrict_mono
          (s := Set.Iio ((min (v k).duration (v (k + 1)).duration : ℝ≥0) : ℝ) ∩ Set.Ico 0 T)
          (s' := Set.Ico 0 ((min (v k).duration (v (k + 1)).duration : ℝ≥0) : ℝ))
          (fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩) le_rfl)
    have hg_int : ∀ k, ∫⁻ t in Set.Ico (0 : ℝ) T, g k t ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro k
      set M : ℝ := ((min (v k).duration (v (k + 1)).duration : ℝ≥0) : ℝ)
      have hpw : ∀ t, g k t = (Set.Iio M).indicator (fun s ↦ ENNReal.ofReal
          (dist (((v k).toAEEqFun : ℝ → U) s) (((v (k + 1)).toAEEqFun : ℝ → U) s))) t := fun t ↦ by
        classical
        by_cases ht : t ∈ Set.Iio M
        · dsimp only [g]; rw [Set.piecewise_eq_of_mem _ _ _ ht, Set.indicator_of_mem ht]
        · dsimp only [g]; rw [Set.piecewise_eq_of_notMem _ _ _ ht, Set.indicator_of_notMem ht,
            ENNReal.ofReal_zero]
      have hle_M : ∫⁻ t in Set.Ico (0 : ℝ) T, g k t ≤ ∫⁻ t in Set.Ico (0 : ℝ) M, ENNReal.ofReal
          (dist (((v k).toAEEqFun : ℝ → U) t) (((v (k + 1)).toAEEqFun : ℝ → U) t)) := by
        simp_rw [hpw]; rw [lintegral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio]
        exact lintegral_mono_set fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩
      have heq := (ofReal_integral_eq_lintegral_ofReal
        (integrableOn_dist_toAEEqFun (v k) (v (k + 1)) le_rfl le_rfl)
        (Eventually.of_forall fun _ ↦ dist_nonneg)).symm
      have hint_le : (∫ t in Set.Ico (0 : ℝ) M, dist (((v k).toAEEqFun : ℝ → U) t)
            (((v (k + 1)).toAEEqFun : ℝ → U) t)) ≤ dist (v k) (v (k + 1)) := by
        rw [dist_eq]; linarith [mul_nonneg (durationWeight_pos U).le
          (abs_nonneg (((v k).duration : ℝ) - (v (k + 1)).duration))]
      exact hle_M.trans (heq.le.trans (ENNReal.ofReal_le_ofReal (hint_le.trans (hφ_dist k).le)))
    have htsum_lt_top : ∫⁻ t in Set.Ico (0 : ℝ) T, ∑' k, g k t < ∞ := by
      rw [lintegral_tsum hg_meas]
      calc ∑' k, ∫⁻ t in Set.Ico (0 : ℝ) T, g k t
          ≤ ∑' k, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := tsum_le_tsum hg_int
        _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
                (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
        _ < ∞ := ENNReal.ofReal_lt_top
    have hae_fin := ae_lt_top' (AEMeasurable.tsum hg_meas) htsum_lt_top.ne
    let h : ℕ → ℝ → U := fun k ↦ extendByConst (v k)
    let f : ℝ → U := fun t ↦ limUnder atTop (fun k ↦ h k t)
    have hae_tendsto : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) T),
        Tendsto (fun k ↦ h k t) atTop (𝓝 (f t)) := by
      rw [ae_restrict_iff' measurableSet_Ico] at hae_fin ⊢
      filter_upwards [hae_fin] with t ht_fin ht_mem
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hv_dur) ((T : ℝ) - t)
        (sub_pos.2 (Set.mem_Ico.1 ht_mem).2)
      have hK_lt : ∀ k ≥ K, t < ((v k).duration : ℝ) := fun k hk ↦ by
        have hdk := hK k hk; rw [Real.dist_eq] at hdk; linarith [(abs_lt.1 hdk).1]
      have hsum : Summable (fun k ↦ (g (k + K) t).toReal) :=
        ENNReal.summable_toReal (ne_top_of_le_ne_top (ht_fin ht_mem).ne
          (tsum_comp_le_tsum_of_injective (add_left_injective K) (fun k ↦ g k t)))
      have hcauchy : CauchySeq (fun k ↦ h (k + K) t) := by
        refine cauchySeq_of_dist_le_of_summable (fun k ↦ (g (k + K) t).toReal) (fun k ↦ ?_) hsum
        have hk1 := hK_lt (k + K) (Nat.le_add_left K k)
        have hk2 := hK_lt (k + K + 1) (by omega)
        have hmin :
            t ∈ Set.Iio ((min (v (k + K)).duration (v (k + K + 1)).duration : ℝ≥0) : ℝ) := by
          rw [Set.mem_Iio, NNReal.coe_min]; exact lt_min hk1 hk2
        have hh1 : h (k + K) t = ((v (k + K)).toAEEqFun : ℝ → U) t := by
          simp [h, extendByConst, hk1]
        have hh2 : h (k + 1 + K) t = ((v (k + K + 1)).toAEEqFun : ℝ → U) t := by
          rw [show k + 1 + K = k + K + 1 by omega]; simp [h, extendByConst, hk2]
        rw [hh1, hh2]; classical
        simp only [g, Set.piecewise, hmin, ↓reduceIte, ENNReal.toReal_ofReal dist_nonneg, le_rfl]
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
      exact tendsto_nhds_limUnder ⟨y, (tendsto_add_atTop_iff_nat K).1 hy⟩
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ aestronglyMeasurable_extendByConst (v k) T)
        hae_tendsto
    refine ⟨mkOfAEStronglyMeasurable T f hf_meas,
      tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop ?_⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    have hdom' : Tendsto (fun k ↦ ∫ t in Set.Ico (0 : ℝ) T, dist (h k t) (f t))
        atTop (𝓝 (∫ _ in Set.Ico (0 : ℝ) T, (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ Metric.diam (Set.univ : Set U))
        (fun k ↦ (aestronglyMeasurable_extendByConst (v k) T).dist hf_meas)
        (integrableOn_const measure_Ico_lt_top.ne) (fun _ ↦ Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
          exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _))
        (by filter_upwards [hae_tendsto] with _ ht using tendsto_iff_dist_tendsto_zero.1 ht)
    have hdom : Tendsto (fun k ↦ ∫ t in Set.Ico (0 : ℝ) T, dist (h k t) (f t)) atTop (𝓝 0) := by
      simpa using hdom'
    have hdur_lim :
        Tendsto (fun k ↦ durationWeight U * |((v k).duration : ℝ) - T|) atTop (𝓝 0) := by
      simpa [Real.dist_eq] using
        (tendsto_iff_dist_tendsto_zero.1 hv_dur).const_mul (durationWeight U)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 (by simpa using hdom.add hdur_lim)) ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdist_le : dist (v k) (mkOfAEStronglyMeasurable T f hf_meas) ≤
        (∫ t in Set.Ico (0 : ℝ) T, dist (h k t) (f t)) +
        durationWeight U * |((v k).duration : ℝ) - T| := by
      rw [dist_mkOfAEStronglyMeasurable]; gcongr
      have hae_eq : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) ((min (v k).duration T : ℝ≥0) : ℝ)),
          dist (((v k).toAEEqFun : ℝ → U) t) (f t) = dist (h k t) (f t) := by
        rw [ae_restrict_iff' measurableSet_Ico]
        exact Eventually.of_forall fun t ht ↦ by
          simp [h, extendByConst,
            (Set.mem_Ico.1 ht).2.trans_le (NNReal.coe_le_coe.2 (min_le_left _ _))]
      rw [integral_congr_ae hae_eq]
      exact setIntegral_mono_set
        (integrableOn_dist_of_meas (aestronglyMeasurable_extendByConst (v k) T) hf_meas)
        (Eventually.of_forall fun _ ↦ dist_nonneg)
        (Eventually.of_forall (Set.Ico_subset_Ico_right (NNReal.coe_le_coe.2 (min_le_right _ _))))
    have hlt := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
      (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ dist_nonneg)
      (mul_nonneg (durationWeight_pos U).le (abs_nonneg _)))] at hlt
    exact hdist_le.trans_lt hlt

/-! ### 3. Separability and Polish space structure of $\mathcal{U}_M$ -/

omit [MetricSpace U] [BoundedSpace U] in
private noncomputable def stepFun {D : Type*} (val : D → U) (d₀ : D) :
    List (ℚ × ℚ × D) → ℝ → U
  | [] => fun _ ↦ val d₀
  | (a, b, d) :: rest => by
      classical
      exact (Set.Ico (a : ℝ) (b : ℝ)).piecewise (fun _ ↦ val d) (stepFun val d₀ rest)

omit [BoundedSpace U] in
private lemma aestronglyMeasurable_stepFun {D : Type*} (val : D → U) (d₀ : D)
    (L : List (ℚ × ℚ × D)) (μ : Measure ℝ) : AEStronglyMeasurable (stepFun val d₀ L) μ := by
  induction L with
  | nil => exact aestronglyMeasurable_const
  | cons hd tl ih =>
    rcases hd with ⟨a, b, d⟩; classical
    exact AEStronglyMeasurable.piecewise measurableSet_Ico.nullMeasurableSet
      (aestronglyMeasurable_const (b := val d)) (ih.mono_measure Measure.restrict_le_self)

omit [MetricSpace U] [BoundedSpace U] in
private lemma stepFun_eq_of_mem {D : Type*} (val : D → U) (d₀ : D) (L : List (ℚ × ℚ × D))
    {t : ℝ} {y : D} (hex : ∃ p ∈ L, t ∈ Set.Ico (p.1 : ℝ) (p.2.1 : ℝ))
    (huniq : ∀ p ∈ L, t ∈ Set.Ico (p.1 : ℝ) (p.2.1 : ℝ) → p.2.2 = y) :
    stepFun val d₀ L t = val y := by
  induction L with
  | nil => rcases hex with ⟨_, hm, _⟩; exact False.elim (List.not_mem_nil hm)
  | cons hd tl ih =>
    rcases hd with ⟨a, b, d⟩; classical
    simp only [stepFun, Set.piecewise]; split_ifs with ht
    · rw [show d = y from huniq (a, b, d) List.mem_cons_self ht]
    · refine ih ?_ fun p hp htp ↦ huniq p (List.mem_cons_of_mem _ hp) htp
      rcases hex with ⟨p, hp, htp⟩
      rcases List.mem_cons.1 hp with rfl | hptl
      · exact False.elim (ht htp)
      · exact ⟨p, hptl, htp⟩

private lemma approx_measurableSet_by_ratIco {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A ≠ ∞) {δ : ℝ} (hδ : 0 < δ) :
    ∃ I : List (ℚ × ℚ),
      volume (symmDiff A (⋃ p ∈ I, Set.Ico (p.1 : ℝ) (p.2 : ℝ))) < ENNReal.ofReal δ := by
  classical
  have hδ2_pos : 0 < δ / 2 := half_pos hδ
  have hδ2 : ENNReal.ofReal (δ / 2) ≠ 0 := (ENNReal.ofReal_pos.2 hδ2_pos).ne'
  obtain ⟨V, hAV, hV_open, hV_lt⟩ := Set.exists_isOpen_lt_add A hA_fin hδ2
  have hV_fin : volume V ≠ ∞ :=
    ne_top_of_lt (hV_lt.trans (ENNReal.add_lt_top.2 ⟨hA_fin.lt_top, ENNReal.ofReal_lt_top⟩))
  have hVA : volume (V \ A) < ENNReal.ofReal (δ / 2) := by
    rw [measure_sdiff hAV hA.nullMeasurableSet hA_fin]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hAV) (by rwa [add_comm])
  let P : Set (ℚ × ℚ) := {p | Set.Ico (p.1 : ℝ) (p.2 : ℝ) ⊆ V}
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (ℚ × ℚ)
  let W : ℕ → Set ℝ := fun n ↦
    ⋃ k < n, if e k ∈ P then Set.Ico ((e k).1 : ℝ) ((e k).2 : ℝ) else ∅
  have hW_sub : ∀ n, W n ⊆ V := fun n x hx ↦ by
    simp only [W, Set.mem_iUnion] at hx; rcases hx with ⟨k, _, hxk⟩
    by_cases hk : e k ∈ P <;> simp only [hk, ↓reduceIte] at hxk
    · exact hk hxk
    · exact False.elim hxk
  have hW_meas : ∀ n, MeasurableSet (W n) := fun n ↦
    MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ by
      split_ifs <;> [exact measurableSet_Ico; exact MeasurableSet.empty]
  have hW_mono : Monotone W := fun _ _ hmn _ hx ↦ by
    simp only [W, Set.mem_iUnion] at hx ⊢; rcases hx with ⟨k, hkm, hxk⟩
    exact ⟨k, lt_of_lt_of_le hkm hmn, hxk⟩
  have hW_union : (⋃ n, W n) = V := by
    refine Set.Subset.antisymm (Set.iUnion_subset hW_sub) fun x hxV ↦ ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hV_open x hxV
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x hr_pos)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x hr_pos)
    have hp : (a, b) ∈ P := fun y hy ↦ hr_sub (Metric.mem_ball.2 (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    obtain ⟨k, hk⟩ := he_surj (a, b)
    refine Set.mem_iUnion.2 ⟨k + 1, Set.mem_iUnion₂.2 ⟨k, Nat.lt_succ_self k, ?_⟩⟩
    rw [hk, ite_eq_left_iff.2 fun h ↦ False.elim (h hp)]; exact ⟨ha2.le, hb1⟩
  have hVW_exists : ∃ n : ℕ, volume (V \ W n) < ENNReal.ofReal (δ / 2) := by
    by_cases hV0 : volume V = 0
    · exact ⟨0, lt_of_le_of_lt (measure_mono sdiff_subset) (hV0 ▸ ENNReal.ofReal_pos.2 hδ2_pos)⟩
    · have htend : Tendsto (fun n ↦ volume (W n)) atTop (𝓝 (volume V)) := by
        rw [← hW_union]; exact tendsto_measure_iUnion_atTop hW_mono
      obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_nhds
        (ENNReal.sub_lt_self hV_fin hV0 hδ2))).exists
      refine ⟨n, ?_⟩
      rw [measure_sdiff (hW_sub n) (hW_meas n).nullMeasurableSet
        (ne_top_of_le_ne_top hV_fin (measure_mono (hW_sub n)))]
      refine ENNReal.sub_lt_of_lt_add (measure_mono (hW_sub n)) ?_
      rw [add_comm]
      exact lt_of_le_of_lt le_tsub_add (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hn)
  obtain ⟨n, hn⟩ := hVW_exists
  let I : List (ℚ × ℚ) := ((List.range n).map e).filter (fun p ↦ decide (p ∈ P))
  have hI_eq : (⋃ p ∈ I, Set.Ico (p.1 : ℝ) (p.2 : ℝ)) = W n := by
    ext x; simp only [I, W, Set.mem_iUnion, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨⟨k, hkn, rfl⟩, hpP⟩, hx⟩; exact ⟨k, hkn, by simp only [hpP, ↓reduceIte]; exact hx⟩
    · rintro ⟨k, hkn, hx⟩
      by_cases hk : e k ∈ P <;> simp only [hk, ↓reduceIte] at hx
      · exact ⟨e k, ⟨⟨k, hkn, rfl⟩, hk⟩, hx⟩
      · exact False.elim hx
  refine ⟨I, ?_⟩; rw [hI_eq]
  have hsub : symmDiff A (W n) ⊆ (V \ A) ∪ (V \ W n) := fun _ hx ↦ by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨hAV h1, h2⟩
    · exact Or.inl ⟨hW_sub n h1, h2⟩
  calc volume (symmDiff A (W n)) ≤ volume ((V \ A) ∪ (V \ W n)) := measure_mono hsub
    _ ≤ volume (V \ A) + volume (V \ W n) := measure_union_le _ _
    _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hVA hn
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add hδ2_pos.le hδ2_pos.le, add_halves]

/-- When $U$ is a nonempty separable bounded metric space, `MeasurableSignal U` is separable. -/
noncomputable instance instSeparableSpaceMeasurableSignal [SeparableSpace U] [Nonempty U] :
    SeparableSpace (MeasurableSignal U) := by
  classical
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense U
  have hD_ne : Nonempty D := by
    obtain ⟨u₀⟩ := ‹Nonempty U›
    obtain ⟨d, _, hd⟩ := Metric.dense_iff.1 hD_dense u₀ 1 zero_lt_one; exact ⟨⟨d, hd⟩⟩
  have : Countable D := hD_count.to_subtype
  let mkRat : ℚ × D × List (ℚ × ℚ × D) → MeasurableSignal U := fun ⟨q, d₀, L⟩ ↦
    mkOfAEStronglyMeasurable (Real.toNNReal (q : ℝ)) (stepFun Subtype.val d₀ L)
      (aestronglyMeasurable_stepFun Subtype.val d₀ L _)
  refine ⟨⟨Set.range mkRat, Set.countable_range mkRat, Metric.dense_iff.2 fun u ε hε ↦ ?_⟩⟩
  by_cases hdur0 : u.duration = 0
  · obtain ⟨d₀⟩ := hD_ne; refine ⟨mkRat (0, d₀, []), ?_, ⟨(0, d₀, []), rfl⟩⟩
    rw [Metric.mem_ball, eq_empty_of_duration_eq_zero hdur0,
      eq_empty_of_duration_eq_zero (show (mkRat (0, d₀, [])).duration = 0 by simp [mkRat]),
      dist_self]; exact hε
  · have hdur_pos : 0 < (u.duration : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hdur0)
    have hw := durationWeight_pos U
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show max 0 ((u.duration : ℝ) - ε / (4 * durationWeight U)) < (u.duration : ℝ) from
        max_lt hdur_pos (sub_lt_self _ (div_pos hε (by linarith))))
    let qNN : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hqNN_coe : (qNN : ℝ) = (q : ℝ) :=
      Real.coe_toNNReal (q : ℝ) ((le_max_left 0 _).trans hq1.le)
    have hq_le_u : qNN ≤ u.duration := by exact_mod_cast (hqNN_coe.symm ▸ hq2.le)
    have hdur_err : durationWeight U * |(u.duration : ℝ) - (qNN : ℝ)| < ε / 4 := by
      rw [hqNN_coe, abs_of_nonneg (sub_nonneg.2 hq2.le)]
      calc durationWeight U * ((u.duration : ℝ) - (q : ℝ))
          < durationWeight U * (ε / (4 * durationWeight U)) :=
            mul_lt_mul_of_pos_left (by linarith [(le_max_right 0 _).trans_lt hq1]) hw
        _ = ε / 4 := by field_simp [hw.ne']
    have hu_meas : AEStronglyMeasurable (u.toAEEqFun : ℝ → U)
        (volume.restrict (Set.Ico (0 : ℝ) (qNN : ℝ))) :=
      u.toAEEqFun.aestronglyMeasurable.mono_measure (Measure.restrict_mono
        (Set.Ico_subset_Ico_right (NNReal.coe_le_coe.2 hq_le_u)) le_rfl)
    let g : ℝ → U := hu_meas.mk (u.toAEEqFun : ℝ → U)
    have hg_meas : StronglyMeasurable g := hu_meas.stronglyMeasurable_mk
    let s : ℕ → SimpleFunc ℝ U := hg_meas.approx
    have hs_tend' : Tendsto (fun n ↦ ∫ t in Set.Ico (0 : ℝ) (qNN : ℝ), dist (g t) (s n t))
        atTop (𝓝 (∫ _ in Set.Ico (0 : ℝ) (qNN : ℝ), (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ Metric.diam (Set.univ : Set U))
        (fun n ↦ hg_meas.aestronglyMeasurable.dist (s n).stronglyMeasurable.aestronglyMeasurable)
        (integrableOn_const measure_Ico_lt_top.ne) (fun _ ↦ Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
          exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _))
        (Eventually.of_forall fun t ↦ by
          simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.1 (hg_meas.tendsto_approx t))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (by simpa using hs_tend')) (ε / 4) (by linarith)
    have hstep2 : (∫ t in Set.Ico (0 : ℝ) (qNN : ℝ),
        dist ((u.toAEEqFun : ℝ → U) t) (s N t)) < ε / 4 := by
      rw [integral_congr_ae (by filter_upwards [hu_meas.ae_eq_mk] with t ht; rw [ht])]
      have hlt := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ico
        fun _ _ ↦ dist_nonneg)] at hlt
    have hq_pos1 : 0 < (qNN : ℝ) + 1 := by positivity
    have htoD_ex : ∀ y : U, ∃ d : D, dist y d.1 < ε / (4 * ((qNN : ℝ) + 1)) := fun y ↦ by
      obtain ⟨d, hdist, hdD⟩ := Metric.dense_iff.1 hD_dense y (ε / (4 * ((qNN : ℝ) + 1)))
        (div_pos hε (by positivity))
      exact ⟨⟨d, hdD⟩, by simpa [Metric.mem_ball, dist_comm] using hdist⟩
    choose toD htoD using htoD_ex
    let sD : SimpleFunc ℝ D := (s N).map toD; let sU : SimpleFunc ℝ U := sD.map Subtype.val
    have hstep3 : (∫ t in Set.Ico (0 : ℝ) (qNN : ℝ), dist (s N t) (sU t)) < ε / 4 := by
      have hint3 := integrableOn_dist_of_meas (a := 0) (b := (qNN : ℝ))
        (s N).stronglyMeasurable.aestronglyMeasurable sU.stronglyMeasurable.aestronglyMeasurable
      calc _ ≤ ∫ _ in Set.Ico (0 : ℝ) (qNN : ℝ), (ε / (4 * ((qNN : ℝ) + 1))) :=
            setIntegral_mono hint3 (integrableOn_const measure_Ico_lt_top.ne)
              fun t ↦ (htoD (s N t)).le
        _ = (qNN : ℝ) * (ε / (4 * ((qNN : ℝ) + 1))) := by
            rw [setIntegral_const, Real.volume_real_Ico_of_le (NNReal.coe_nonneg _), sub_zero,
              smul_eq_mul]
        _ < ((qNN : ℝ) + 1) * (ε / (4 * ((qNN : ℝ) + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity))
        _ = ε / 4 := by field_simp [hq_pos1.ne']
    let F : Finset D := sD.range; let M : ℝ := Metric.diam (Set.univ : Set U) + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
    let δ : ℝ := ε / (4 * ((F.card : ℝ) + 1) * M)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    choose I_of hI_of using fun y : D ↦
      approx_measurableSet_by_ratIco ((sD.measurableSet_fiber y).inter measurableSet_Ico)
        (ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono Set.inter_subset_right)) hδ_pos
    let L : List (ℚ × ℚ × D) := F.toList.flatMap fun y ↦ (I_of y).map fun p ↦ (p.1, p.2, y)
    obtain ⟨d₀⟩ := hD_ne
    let E : Set ℝ := ⋃ y ∈ F, symmDiff (sD ⁻¹' {y} ∩ Set.Ico (0 : ℝ) (qNN : ℝ))
        (⋃ p ∈ I_of y, Set.Ico (p.1 : ℝ) (p.2 : ℝ))
    have hE_meas : MeasurableSet E := Finset.measurableSet_biUnion F fun y _ ↦
      ((sD.measurableSet_fiber y).inter measurableSet_Ico).symmDiff
        (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_Ico)
    have hagree : ∀ t ∈ Set.Ico (0 : ℝ) (qNN : ℝ), t ∉ E →
        stepFun Subtype.val d₀ L t = sU t := fun t ht_Ico htE ↦ by
      have hnot_s : ∀ y ∈ F, t ∈ (sD ⁻¹' {y} ∩ Set.Ico (0 : ℝ) (qNN : ℝ)) ↔
          t ∈ ⋃ p ∈ I_of y, Set.Ico (p.1 : ℝ) (p.2 : ℝ) := fun y hyF ↦ by
        have hnot : t ∉ symmDiff (sD ⁻¹' {y} ∩ Set.Ico (0 : ℝ) (qNN : ℝ))
            (⋃ p ∈ I_of y, Set.Ico (p.1 : ℝ) (p.2 : ℝ)) := fun h ↦ htE (Set.mem_biUnion hyF h)
        exact ⟨fun h1 ↦ by_contra fun h2 ↦ hnot (Or.inl ⟨h1, h2⟩),
          fun h2 ↦ by_contra fun h1 ↦ hnot (Or.inr ⟨h2, h1⟩)⟩
      obtain ⟨p₀, hp₀, htp₀⟩ :=
        Set.mem_iUnion₂.1 ((hnot_s (sD t) (sD.mem_range_self t)).1 ⟨rfl, ht_Ico⟩)
      refine stepFun_eq_of_mem Subtype.val d₀ L ?_ ?_
      · refine ⟨(p₀.1, p₀.2, sD t), ?_, htp₀⟩
        simp only [L, List.mem_flatMap, Finset.mem_toList, List.mem_map]
        exact ⟨sD t, sD.mem_range_self t, p₀, hp₀, rfl⟩
      · intro p hp htp
        simp only [L, List.mem_flatMap, Finset.mem_toList, List.mem_map] at hp
        rcases hp with ⟨y, hyF, p', hp', rfl⟩
        exact ((hnot_s y hyF).2 (Set.mem_iUnion₂.2 ⟨p', hp', htp⟩)).1.symm
    have hE_vol : volume E ≤ ENNReal.ofReal ((F.card : ℝ) * δ) :=
      calc volume E ≤ ∑ y ∈ F, volume (symmDiff (sD ⁻¹' {y} ∩ Set.Ico (0 : ℝ) (qNN : ℝ))
            (⋃ p ∈ I_of y, Set.Ico (p.1 : ℝ) (p.2 : ℝ))) := measure_biUnion_finset_le F _
        _ ≤ ∑ _y ∈ F, ENNReal.ofReal δ := Finset.sum_le_sum fun y _ ↦ (hI_of y).le
        _ = ENNReal.ofReal ((F.card : ℝ) * δ) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
    have hstep4 : (∫ t in Set.Ico (0 : ℝ) (qNN : ℝ),
        dist (sU t) (stepFun Subtype.val d₀ L t)) < ε / 4 := by
      have hint4 := integrableOn_dist_of_meas (a := 0) (b := (qNN : ℝ))
        sU.stronglyMeasurable.aestronglyMeasurable (aestronglyMeasurable_stepFun Subtype.val d₀ L _)
      have hvol_real : (volume E).toReal ≤ (F.card : ℝ) * δ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_vol
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      calc _ ≤ ∫ t in Set.Ico (0 : ℝ) (qNN : ℝ), E.indicator (fun _ ↦ M) t :=
            setIntegral_mono_on hint4
              ((integrableOn_const measure_Ico_lt_top.ne).indicator hE_meas) measurableSet_Ico
              fun t ht ↦ by
                by_cases htE : t ∈ E
                · rw [Set.indicator_of_mem htE]
                  have hd := Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ
                    (mem_univ (sU t)) (mem_univ (stepFun Subtype.val d₀ L t))
                  dsimp only [M]; linarith
                · rw [Set.indicator_of_notMem htE, hagree t ht htE, dist_self]
        _ ≤ ∫ t, E.indicator (fun _ ↦ M) t := setIntegral_le_integral
            ((integrableOn_const
              (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE_vol)).integrable_indicator hE_meas)
            (Eventually.of_forall fun t ↦ Set.indicator_nonneg (fun _ _ ↦ hM_pos.le) t)
        _ = (volume E).toReal * M := by
            rw [integral_indicator hE_meas, setIntegral_const, Measure.real_def, smul_eq_mul]
        _ ≤ ((F.card : ℝ) * δ) * M := mul_le_mul_of_nonneg_right hvol_real hM_pos.le
        _ < (((F.card : ℝ) + 1) * δ) * M :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one _) hδ_pos) hM_pos
        _ = ε / 4 := by
            dsimp only [δ]; have hF1 : (F.card : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hF1, hM_pos.ne']
    refine ⟨mkRat (q, d₀, L), ?_, ⟨(q, d₀, L), rfl⟩⟩
    rw [Metric.mem_ball, dist_comm, show mkRat (q, d₀, L) =
      mkOfAEStronglyMeasurable qNN (stepFun Subtype.val d₀ L)
        (aestronglyMeasurable_stepFun Subtype.val d₀ L _) from rfl,
      dist_mkOfAEStronglyMeasurable, min_eq_right hq_le_u]
    have h_us := integrableOn_dist_of_meas hu_meas (s N).stronglyMeasurable.aestronglyMeasurable
    have h_ss := integrableOn_dist_of_meas (a := 0) (b := (qNN : ℝ))
      (s N).stronglyMeasurable.aestronglyMeasurable sU.stronglyMeasurable.aestronglyMeasurable
    have h_sl := integrableOn_dist_of_meas (a := 0) (b := (qNN : ℝ))
      sU.stronglyMeasurable.aestronglyMeasurable (aestronglyMeasurable_stepFun Subtype.val d₀ L _)
    have h_ul := integrableOn_dist_of_meas hu_meas (aestronglyMeasurable_stepFun Subtype.val d₀ L _)
    have h_tri1 : (∫ t in Set.Ico (0 : ℝ) (qNN : ℝ),
        dist ((u.toAEEqFun : ℝ → U) t) (stepFun Subtype.val d₀ L t)) ≤
        (∫ t in Set.Ico (0 : ℝ) (qNN : ℝ), dist ((u.toAEEqFun : ℝ → U) t) (sU t)) +
        (∫ t in Set.Ico (0 : ℝ) (qNN : ℝ), dist (sU t) (stepFun Subtype.val d₀ L t)) :=
      (setIntegral_mono h_ul ((integrableOn_dist_of_meas hu_meas
        sU.stronglyMeasurable.aestronglyMeasurable).add h_sl) fun _ ↦ dist_triangle _ _ _).trans_eq
        (integral_add (integrableOn_dist_of_meas hu_meas sU.stronglyMeasurable.aestronglyMeasurable)
          h_sl)
    have h_tri2 : (∫ t in Set.Ico (0 : ℝ) (qNN : ℝ), dist ((u.toAEEqFun : ℝ → U) t) (sU t)) ≤
        (∫ t in Set.Ico (0 : ℝ) (qNN : ℝ), dist ((u.toAEEqFun : ℝ → U) t) (s N t)) +
        (∫ t in Set.Ico (0 : ℝ) (qNN : ℝ), dist (s N t) (sU t)) :=
      (setIntegral_mono (integrableOn_dist_of_meas hu_meas
        sU.stronglyMeasurable.aestronglyMeasurable) (h_us.add h_ss)
        fun _ ↦ dist_triangle _ _ _).trans_eq (integral_add h_us h_ss)
    linarith

/-- Proposition (`prop:UPolish`, sharp form): when $(U, d_U)$ is a nonempty bounded Polish metric
space (complete and separable), $\mathcal{U}_M$ is a Polish space. -/
theorem polishSpace_measurableSignal [CompleteSpace U] [SeparableSpace U] [Nonempty U] :
    PolishSpace (MeasurableSignal U) := by
  have : SecondCountableTopology (MeasurableSignal U) :=
    UniformSpace.secondCountable_of_separable (MeasurableSignal U)
  infer_instance

end Metric

end MeasurableSignal

/-! ### 4. Sharpness counterexamples (source discrepancies) -/

/-- On the bounded Polish metric space $U = [0, 3] \subset \mathbb{R}$, the unweighted distance
`paperRawSignalDist` violates the triangle inequality. -/
theorem not_triangle_paperRawSignalDist :
    ∃ u₁ u₂ u₃ : MeasurableSignal (Set.Icc (0 : ℝ) 3),
      MeasurableSignal.paperRawSignalDist u₁ u₂ + MeasurableSignal.paperRawSignalDist u₂ u₃ <
        MeasurableSignal.paperRawSignalDist u₁ u₃ := by
  let x₀ : Set.Icc (0 : ℝ) 3 := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  let x₃ : Set.Icc (0 : ℝ) 3 := ⟨3, ⟨by norm_num, by norm_num⟩⟩
  have : Nonempty (Set.Icc (0 : ℝ) 3) := ⟨x₀⟩
  refine ⟨MeasurableSignal.const x₀ 1, MeasurableSignal.empty, MeasurableSignal.const x₃ 1, ?_⟩
  have hd12 : MeasurableSignal.paperRawSignalDist (MeasurableSignal.const x₀ 1)
      MeasurableSignal.empty = 1 := by simp [MeasurableSignal.paperRawSignalDist]
  have hd23 : MeasurableSignal.paperRawSignalDist MeasurableSignal.empty
      (MeasurableSignal.const x₃ 1) = 1 := by simp [MeasurableSignal.paperRawSignalDist]
  have hd13 : MeasurableSignal.paperRawSignalDist (MeasurableSignal.const x₀ 1)
      (MeasurableSignal.const x₃ 1) = 3 := by
    simp only [MeasurableSignal.paperRawSignalDist, MeasurableSignal.duration_const,
      min_self, NNReal.coe_one, sub_self, abs_zero, add_zero]
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) 1),
        dist (((MeasurableSignal.const x₀ 1).toAEEqFun : ℝ → Set.Icc (0 : ℝ) 3) t)
          (((MeasurableSignal.const x₃ 1).toAEEqFun : ℝ → Set.Icc (0 : ℝ) 3) t) = 3 := by
      rw [ae_restrict_iff' measurableSet_Ico]
      filter_upwards [MeasurableSignal.coeFn_const x₀ 1, MeasurableSignal.coeFn_const x₃ 1] with
        t ht1 ht3 hm; rw [ht1 hm, ht3 hm, Subtype.dist_eq, Real.dist_eq]; norm_num [x₀, x₃]
    rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ico_of_le zero_le_one]; norm_num
  linarith

/-- The bounded incomplete metric space $U = [0, 1] \cap \mathbb{Q}$ with Euclidean distance. -/
@[ext]
structure RationalUnitInterval where
  /-- Underlying real coordinate in $[0, 1] \cap \mathbb{Q}$. -/
  val : ℝ
  /-- Membership in $[0, 1]$. -/
  mem_Icc : val ∈ Set.Icc (0 : ℝ) 1
  /-- Rationality of the coordinate. -/
  isRat : val ∈ Set.range ((↑) : ℚ → ℝ)

instance instMetricSpaceRationalUnitInterval : MetricSpace RationalUnitInterval :=
  MetricSpace.induced RationalUnitInterval.val
    (fun _ _ h ↦ RationalUnitInterval.ext h) inferInstance

instance instBoundedSpaceRationalUnitInterval : BoundedSpace RationalUnitInterval where
  bounded_univ := Metric.isBounded_iff.2 ⟨1, fun x _ y _ ↦ by
    change |x.val - y.val| ≤ 1; rw [abs_le]
    exact ⟨by linarith [x.mem_Icc.1, y.mem_Icc.2], by linarith [x.mem_Icc.2, y.mem_Icc.1]⟩⟩

instance instNonemptyRationalUnitInterval : Nonempty RationalUnitInterval :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩, ⟨0, Rat.cast_zero⟩⟩⟩

/-- Boundedness of $U$ alone does not make $\mathcal{U}_M$ complete: for
$U = [0, 1] \cap \mathbb{Q}$, rational constant signals approximating $\sqrt{2}/2$ form a Cauchy
sequence with no limit in $\mathcal{U}_M$. -/
theorem not_completeSpace_measurableSignal_rationalUnitInterval :
    ¬ CompleteSpace (MeasurableSignal RationalUnitInterval) := by
  intro hcomp
  let α : ℝ := Real.sqrt 2 / 2
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    have hsq : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp only [α]; linarith
  have hα_irr : Irrational α := by
    simpa [α, div_eq_mul_inv] using
      irrational_sqrt_two.mul_ratCast (show (2⁻¹ : ℚ) ≠ 0 by norm_num)
  have hq_ex : ∀ n : ℕ, ∃ x : RationalUnitInterval, |x.val - α| < 1 / ((n : ℝ) + 2) := fun n ↦ by
    have hε : 0 < min (1 / ((n : ℝ) + 2)) (1 - α) := lt_min (by positivity) (sub_pos.2 hα_lt1)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right α hε)
    refine ⟨⟨(r : ℝ), ⟨by linarith, by linarith [min_le_right (1 / ((n : ℝ) + 2)) (1 - α)]⟩,
      ⟨r, rfl⟩⟩, ?_⟩
    rw [abs_of_pos (sub_pos.2 hr1)]; linarith [min_le_left (1 / ((n : ℝ) + 2)) (1 - α)]
  choose q hq using hq_ex
  have hq_tend : Tendsto (fun n ↦ (q n).val) atTop (𝓝 α) := Metric.tendsto_atTop.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ (hq n).trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
    have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn; nlinarith
  have hsig_cauchy : CauchySeq (fun n ↦ MeasurableSignal.const (q n) 1) :=
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hq_tend.cauchySeq ε hε
      exact ⟨N, fun m hm n hn ↦ by
        rw [MeasurableSignal.isometry_const_one.dist_eq]; exact hN m hm n hn⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hsig_cauchy
  have hw_dur : w.duration = 1 := tendsto_nhds_unique
    (Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hw) ε hε
      exact ⟨N, fun n hn ↦ (MeasurableSignal.dist_duration_le_dist _ _).trans_lt (hN n hn)⟩)
    (by simp only [MeasurableSignal.duration_const]; exact tendsto_const_nhds)
  have hint_w : IntegrableOn (fun t ↦ |((w.toAEEqFun : ℝ → RationalUnitInterval) t).val - α|)
      (Set.Ico (0 : ℝ) 1) volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne).mono'
      (((continuous_induced_dom.sub continuous_const).abs).comp_aestronglyMeasurable
        (by simpa [hw_dur] using w.toAEEqFun.aestronglyMeasurable))
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        exact ⟨by linarith [((w.toAEEqFun : ℝ → RationalUnitInterval) t).mem_Icc.1],
          by linarith [((w.toAEEqFun : ℝ → RationalUnitInterval) t).mem_Icc.2]⟩)
  have hle_n : ∀ n : ℕ, (∫ t in Set.Ico (0 : ℝ) 1,
        |((w.toAEEqFun : ℝ → RationalUnitInterval) t).val - α|) ≤
      dist (MeasurableSignal.const (q n) 1) w + |(q n).val - α| := fun n ↦ by
    have hae_c : (fun t ↦ dist (((MeasurableSignal.const (q n) 1).toAEEqFun :
          ℝ → RationalUnitInterval) t) ((w.toAEEqFun : ℝ → RationalUnitInterval) t)) =ᵐ[
        volume.restrict (Set.Ico (0 : ℝ) 1)]
        fun t ↦ dist (q n) ((w.toAEEqFun : ℝ → RationalUnitInterval) t) := by
      change ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) 1), _
      rw [ae_restrict_iff' measurableSet_Ico]
      filter_upwards [MeasurableSignal.coeFn_const (q n) 1] with t ht hm; rw [ht hm]
    have hint_n := (MeasurableSignal.integrableOn_dist_toAEEqFun (MeasurableSignal.const (q n) 1) w
      le_rfl (by simp [hw_dur])).congr hae_c
    have hint_eq : (∫ t in Set.Ico (0 : ℝ) 1,
          dist (q n) ((w.toAEEqFun : ℝ → RationalUnitInterval) t)) =
        dist (MeasurableSignal.const (q n) 1) w := by
      rw [MeasurableSignal.dist_eq]
      simp only [MeasurableSignal.duration_const, hw_dur, min_self, NNReal.coe_one, sub_self,
        abs_zero, mul_zero, add_zero]; exact (integral_congr_ae hae_c).symm
    have hconst : IntegrableOn (fun _ : ℝ ↦ |(q n).val - α|) (Set.Ico (0 : ℝ) 1) volume :=
      integrableOn_const measure_Ico_lt_top.ne
    refine (setIntegral_mono hint_w (hint_n.add hconst) fun t ↦ by
      change |((w.toAEEqFun : ℝ → RationalUnitInterval) t).val - α| ≤
        dist (q n) ((w.toAEEqFun : ℝ → RationalUnitInterval) t) + |(q n).val - α|
      have hd : dist (q n) ((w.toAEEqFun : ℝ → RationalUnitInterval) t) =
          |((w.toAEEqFun : ℝ → RationalUnitInterval) t).val - (q n).val| := abs_sub_comm _ _
      rw [hd]; exact abs_sub_le _ (q n).val α).trans_eq ?_
    change (∫ t in Set.Ico (0 : ℝ) 1,
        dist (q n) ((w.toAEEqFun : ℝ → RationalUnitInterval) t) + |(q n).val - α|) =
      dist (MeasurableSignal.const (q n) 1) w + |(q n).val - α|
    rw [integral_add hint_n hconst, hint_eq, setIntegral_const,
      Real.volume_real_Ico_of_le zero_le_one, smul_eq_mul, sub_zero, one_mul]
  have hrhs : Tendsto (fun n ↦ dist (MeasurableSignal.const (q n) 1) w + |(q n).val - α|)
      atTop (𝓝 0) := by
    simpa [Real.dist_eq] using
      (tendsto_iff_dist_tendsto_zero.1 hw).add (tendsto_iff_dist_tendsto_zero.1 hq_tend)
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_w).1
    (le_antisymm (ge_of_tendsto hrhs (Eventually.of_forall hle_n))
      (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _))
  have hne : (volume.restrict (Set.Ico (0 : ℝ) 1)) ≠ 0 := fun h0 ↦ by
    have h1 : (volume.restrict (Set.Ico (0 : ℝ) 1)) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ico] at h1; norm_num at h1
  have : NeBot (ae (volume.restrict (Set.Ico (0 : ℝ) 1))) := ae_neBot.2 hne
  obtain ⟨t, ht⟩ := hae_zero.exists
  obtain ⟨r, hr⟩ := ((w.toAEEqFun : ℝ → RationalUnitInterval) t).isRat
  exact hα_irr ⟨r, hr.trans (sub_eq_zero.1 (abs_eq_zero.1 ht))⟩

/-- The real line equipped with the bounded $\{0, 1\}$-valued discrete metric. -/
@[ext]
structure DiscreteReal where
  /-- Underlying real value. -/
  val : ℝ

/-- Bounded $\{0, 1\}$-valued discrete metric on `DiscreteReal`. -/
noncomputable def DiscreteReal.metricDist (x y : DiscreteReal) : ℝ := by
  classical exact if x = y then 0 else 1

noncomputable instance instMetricSpaceDiscreteReal : MetricSpace DiscreteReal where
  dist := DiscreteReal.metricDist
  dist_self x := by classical simp [DiscreteReal.metricDist]
  dist_comm x y := by classical simp only [DiscreteReal.metricDist, eq_comm]
  dist_triangle x y z := by classical simp only [DiscreteReal.metricDist]; split_ifs <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    classical by_contra hne; simp [DiscreteReal.metricDist, hne] at h

instance instBoundedSpaceDiscreteReal : BoundedSpace DiscreteReal where
  bounded_univ := Metric.isBounded_iff.2 ⟨1, fun x _ y _ ↦ by
    classical change DiscreteReal.metricDist x y ≤ 1
    simp only [DiscreteReal.metricDist]; split_ifs <;> norm_num⟩

instance instNonemptyDiscreteReal : Nonempty DiscreteReal := ⟨⟨0⟩⟩

/-- Boundedness of $U$ alone does not make $\mathcal{U}_M$ separable: for $\mathbb{R}$ with the
bounded discrete $\{0, 1\}$ metric, `MeasurableSignal DiscreteReal` is not separable. -/
theorem not_separableSpace_measurableSignal_discreteReal :
    ¬ SeparableSpace (MeasurableSignal DiscreteReal) := by
  intro hsep
  obtain ⟨S, hS_count, hS_dense⟩ :=
    TopologicalSpace.exists_countable_dense (MeasurableSignal DiscreteReal)
  have hf_ex : ∀ x : DiscreteReal, ∃ s : S, dist (MeasurableSignal.const x 1) s.1 < 1 / 2 :=
    fun x ↦ by
      obtain ⟨s, hsball, hsS⟩ := Metric.dense_iff.1 hS_dense (MeasurableSignal.const x 1)
        (1 / 2) (by norm_num)
      exact ⟨⟨s, hsS⟩, by simpa [Metric.mem_ball, dist_comm] using hsball⟩
  choose f hf using hf_ex
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    classical by_contra hne
    have h2 : dist (MeasurableSignal.const x 1) (MeasurableSignal.const y 1) = 1 := by
      rw [MeasurableSignal.isometry_const_one.dist_eq]; simp [dist, DiscreteReal.metricDist, hne]
    have htri := dist_triangle (MeasurableSignal.const x 1) (f x).1 (MeasurableSignal.const y 1)
    have hfx := hf x
    have hfy : dist (f x).1 (MeasurableSignal.const y 1) < 1 / 2 := by
      rw [hxy, dist_comm]; exact hf y
    linarith
  have : Countable S := hS_count.to_subtype
  have : Countable DiscreteReal := Function.Injective.countable hf_inj
  exact Cardinal.not_countable_real (Set.countable_univ_iff.2
    (Function.Injective.countable (f := DiscreteReal.mk) (fun _ _ h ↦ congrArg DiscreteReal.val h)))

end Papers.arxiv_2402_18323
