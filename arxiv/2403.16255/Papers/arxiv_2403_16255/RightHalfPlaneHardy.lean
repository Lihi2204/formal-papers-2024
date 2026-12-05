module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Right Half-Plane Hardy Space $H^1(\mathbb{C}_+)$ and Cayley Pullback

Right half-plane Hardy space $H^1(\mathbb{C}_+)$, interior Cauchy supremum bounds, Cayley pullback
`z ↦ (1 + z)⁻¹ ^ 2 * f (Complex.rightHalfPlaneCayley 0 1 z)` into `Complex.DiskHardySpace 1`, and
canonical boundary trace along $i\mathbb{R}$, supporting Theorem 2.13 (`\label{thm:halfp}`) of
Isabelle Chalendar and Jonathan R. Partington, *Phase retrieval on circles and lines*
(`arXiv:2403.16255`, `phase_mar27.tex`).

## Main declarations

- `Papers.«arxiv-2403.16255».InRightHalfPlaneHardyOne`,
  `Papers.«arxiv-2403.16255».InRightHalfPlaneHardyOne.norm_le_of_re_ge`,
  `Papers.«arxiv-2403.16255».InRightHalfPlaneHardyOne.exists_diskHardyOne_pullback`,
  `Papers.«arxiv-2403.16255».InRightHalfPlaneHardyOne.diskHardyOnePullback`,
  `Papers.«arxiv-2403.16255».InRightHalfPlaneHardyOne.boundaryTrace`: textbook two-clause carrier
  for $H^1(\mathbb{C}_+)$, its interior Cauchy bound, its Cayley pullback to
  `Complex.DiskHardySpace 1`, and its canonical boundary trace on $i\mathbb{R}$.
- `Papers.«arxiv-2403.16255».IsRightHalfPlaneHardyOne`,
  `Papers.«arxiv-2403.16255».IsRightHalfPlaneHardyOne.exists_diskHardyOne_pullback`,
  `Papers.«arxiv-2403.16255».IsRightHalfPlaneHardyOne.boundaryTrace_ae_eq`: boundary-trace-paired
  formulation of $H^1(\mathbb{C}_+)$ and almost-everywhere identification with `boundaryTrace`.
- `Papers.«arxiv-2403.16255».ae_norm_boundaryLp_diskHardyOnePullback_eq`: transfer of a.e. boundary
  modulus equality on $\mathbb{R}$ to `PolydiscHardyCore.unitCircleMeasure`-a.e. modulus equality
  on `AddCircle (1 : ℝ)`.

## Source correspondence

- `phase_mar27.tex`, Subsection 2.3 (lines 521–574): right
  half-plane Hardy space $H^1(\mathbb{C}_+)$ and Cayley-transform reduction to $H^1(\mathbb{D})$
  used in Theorem 2.13 (`\label{thm:halfp}`).

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_16255

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

section RightHalfPlaneHardyOne

/-- Pure right half-plane Hardy space $H^1(\mathbb{C}_+)$: functions analytic on
`{s : ℂ | 0 < s.re}` with uniformly bounded $L^1$ norms along vertical lines `x + iℝ` (`x > 0`). -/
def InRightHalfPlaneHardyOne (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} ∧
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : ℝ, 0 < x →
        Integrable (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume ∧
          ∫ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M

/-- Definitional equation for `InRightHalfPlaneHardyOne`. -/
theorem inRightHalfPlaneHardyOne_def :
    InRightHalfPlaneHardyOne = fun f : ℂ → ℂ ↦
      AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} ∧
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ x : ℝ, 0 < x →
            Integrable (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume ∧
              ∫ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := rfl

/-- Membership characterization for `InRightHalfPlaneHardyOne`. -/
@[simp, grind =]
theorem inRightHalfPlaneHardyOne_iff {f : ℂ → ℂ} :
    InRightHalfPlaneHardyOne f ↔
      AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} ∧
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ x : ℝ, 0 < x →
            Integrable (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume ∧
              ∫ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := Iff.rfl

/-- Membership in the right half-plane Hardy space $H^1(\mathbb{C}_+)$ paired with an explicit
$L^1$ boundary trace `f₀ : ℝ → ℂ` along `y ↦ i y`. -/
def IsRightHalfPlaneHardyOne (f : ℂ → ℂ) (f₀ : ℝ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} ∧
    Integrable f₀ volume ∧
    Tendsto (fun x : ℝ ↦ ∫ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I) - f₀ y‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : ℝ, 0 < x →
        Integrable (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume ∧
          ∫ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M

/-- Definitional equation for `IsRightHalfPlaneHardyOne`. -/
theorem isRightHalfPlaneHardyOne_def :
    IsRightHalfPlaneHardyOne = fun (f : ℂ → ℂ) (f₀ : ℝ → ℂ) ↦
      AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} ∧
        Integrable f₀ volume ∧
        Tendsto (fun x : ℝ ↦ ∫ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I) - f₀ y‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ x : ℝ, 0 < x →
            Integrable (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume ∧
              ∫ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := rfl

/-- Definitional characterization of `IsRightHalfPlaneHardyOne`. -/
@[simp, grind =]
theorem isRightHalfPlaneHardyOne_iff {f : ℂ → ℂ} {f₀ : ℝ → ℂ} :
    IsRightHalfPlaneHardyOne f f₀ ↔
      AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} ∧
        Integrable f₀ volume ∧
        Tendsto (fun x : ℝ ↦ ∫ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I) - f₀ y‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ x : ℝ, 0 < x →
            Integrable (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume ∧
              ∫ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := Iff.rfl

/-- Forgetting the explicit boundary trace sends `IsRightHalfPlaneHardyOne f f₀` to
`InRightHalfPlaneHardyOne f`. -/
theorem IsRightHalfPlaneHardyOne.inRightHalfPlaneHardyOne {f : ℂ → ℂ} {f₀ : ℝ → ℂ}
    (hf : IsRightHalfPlaneHardyOne f f₀) : InRightHalfPlaneHardyOne f :=
  ⟨hf.1, hf.2.2.2⟩

/-- Non-vacuity witness for `IsRightHalfPlaneHardyOne`: `s ↦ (s + 1)⁻¹ ^ 2` belongs to
$H^1(\mathbb{C}_+)$ with boundary trace `y ↦ ((y : ℂ) * Complex.I + 1)⁻¹ ^ 2`. -/
theorem isRightHalfPlaneHardyOne_inv_add_one_sq :
    IsRightHalfPlaneHardyOne (fun s : ℂ ↦ (s + 1)⁻¹ ^ 2)
      (fun y : ℝ ↦ (((y : ℂ) * Complex.I + 1)⁻¹) ^ 2) := by
  have hint_base : Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hslice_le : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ,
      ‖(((x : ℂ) + (y : ℂ) * Complex.I + 1)⁻¹) ^ 2‖ ≤ (1 + y ^ 2)⁻¹ := fun x hx y ↦ by
    rw [norm_pow, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.one_im]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg x])
  have hslice_cont : ∀ x : ℝ, 0 ≤ x →
      Continuous (fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I + 1)⁻¹) ^ 2) := fun x hx ↦ by
    refine Continuous.pow (Continuous.inv₀ (by fun_prop) fun y h0 ↦ ?_) 2
    have hre := congrArg Complex.re h0; simp at hre; linarith
  refine ⟨fun s hs ↦ ((analyticAt_id.add analyticAt_const).inv fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; have : 0 < s.re := hs; linarith).pow 2,
    hint_base.mono' (hslice_cont 0 le_rfl |>.congr fun y ↦ by simp).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by simpa using hslice_le 0 le_rfl y),
    ?_, Real.pi, Real.pi_pos.le, fun x hx ↦ ?_⟩
  · have hlim0 : Tendsto
        (fun x : ℝ ↦ ∫ y : ℝ, ‖(((x : ℂ) + (y : ℂ) * Complex.I + 1)⁻¹) ^ 2 -
          (((y : ℂ) * Complex.I + 1)⁻¹) ^ 2‖)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ 2 * (1 + y ^ 2)⁻¹)
        ?_ ?_ (hint_base.const_mul 2) ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact ((hslice_cont x (le_of_lt (mem_Ioi.mp hx))).sub
          ((hslice_cont 0 le_rfl).congr fun y ↦ by simp)).norm.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with x hx
        refine Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have h0 := hslice_le 0 le_rfl y; simp only [Complex.ofReal_zero, zero_add] at h0
        linarith [norm_sub_le (((x : ℂ) + (y : ℂ) * Complex.I + 1)⁻¹ ^ 2)
          (((y : ℂ) * Complex.I + 1)⁻¹ ^ 2), hslice_le x (le_of_lt (mem_Ioi.mp hx)) y]
      · refine Eventually.of_forall fun y ↦ ?_
        have hne0 : ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I + 1 ≠ 0 := fun h0 ↦ by
          have hre := congrArg Complex.re h0; simp at hre
        have h1 : ContinuousAt (fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I + 1)⁻¹) ^ 2) 0 :=
          (((Complex.continuous_ofReal.continuousAt.add continuousAt_const).add
            continuousAt_const).inv₀ hne0).pow 2
        simpa [show ‖(((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I + 1)⁻¹ ^ 2 -
          (((y : ℂ) * Complex.I + 1)⁻¹) ^ 2‖ = 0 by simp] using
          ((h1.sub (continuousAt_const :
            ContinuousAt (fun _ : ℝ ↦ (((y : ℂ) * Complex.I + 1)⁻¹) ^ 2) 0)).norm.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    simpa using hlim0
  · have hint := hint_base.mono' (hslice_cont x hx.le).norm.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hslice_le x hx.le y)
    exact ⟨hint, (integral_mono hint hint_base (hslice_le x hx.le)).trans_eq
      integral_univ_inv_one_add_sq⟩

/-- Non-vacuity witness for `InRightHalfPlaneHardyOne`: `s ↦ (s + 1)⁻¹ ^ 2 ∈ H^1(ℂ_+)`. -/
theorem inRightHalfPlaneHardyOne_inv_add_one_sq :
    InRightHalfPlaneHardyOne (fun s : ℂ ↦ (s + 1)⁻¹ ^ 2) :=
  isRightHalfPlaneHardyOne_inv_add_one_sq.inRightHalfPlaneHardyOne

/-- Interior Cauchy supremum bound: if `f` belongs to `InRightHalfPlaneHardyOne`, then for
every `ε > 0`, `f` is uniformly bounded on `{s : ℂ | ε ≤ s.re}`. -/
theorem InRightHalfPlaneHardyOne.norm_le_of_re_ge {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ε ≤ s.re → ‖f s‖ ≤ C := by
  obtain ⟨M, _, hM⟩ := hf.2
  let R : ℝ := ε / 2; have hR_pos : 0 < R := half_pos hε
  refine ⟨(2 * M) / (Real.pi * R), by positivity, fun s hs ↦ ?_⟩
  have hball_sub : Metric.closedBall s R ⊆ {z : ℂ | 0 < z.re} := fun z hz ↦ by
    have habs := (Complex.abs_re_le_norm (z - s)).trans (mem_closedBall_iff_norm.mp hz)
    rw [Complex.sub_re] at habs; change 0 < z.re; dsimp [R] at habs; linarith [(abs_le.mp habs).1]
  have han_ball : AnalyticOnNhd ℂ f (Metric.closedBall s R) := hf.1.mono hball_sub
  have hcont_w : ContinuousOn (fun w : ℂ ↦ ‖f (s + w)‖) (Metric.closedBall (0 : ℂ) R) :=
    (han_ball.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]; dsimp only [Pi.add_apply, id_eq]
      rw [add_sub_cancel_left]; exact mem_closedBall_zero_iff.mp hw).norm
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_w
  let h : ℂ → ℝ := Set.indicator (Metric.ball (0 : ℂ) R) fun w ↦ ‖f (s + w)‖
  have hpolar : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • h (Complex.polarCoord.symm p) = ∫ w, h w := Complex.integral_comp_polarCoord_symm h
  have hint_polar : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • h (Complex.polarCoord.symm p))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    let K : Set (ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi
    refine ((integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne :
        IntegrableOn (fun _ : ℝ × ℝ ↦ R * max B 0) K (volume.prod volume)).integrable_indicator
        (isCompact_Icc.prod isCompact_Icc).measurableSet).integrableOn.mono' ?_
      (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun p ⟨hp0, hpθ⟩ ↦ ?_)
    · classical
      have hmeas_pw : Measurable ((Metric.ball (0 : ℂ) R).piecewise (fun w ↦ ‖f (s + w)‖) 0) :=
        (hcont_w.mono ball_subset_closedBall).measurable_piecewise continuousOn_const
          measurableSet_ball
      have hmeas_h : Measurable h := by
        convert hmeas_pw using 1; ext w; by_cases hw : w ∈ Metric.ball (0 : ℂ) R <;>
          simp [h, Set.piecewise, hw]
      have hcont_polar : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
        rw [show Complex.polarCoord.symm = fun p : ℝ × ℝ ↦
          (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) from
            funext Complex.polarCoord_symm_apply]; fun_prop
      exact (measurable_fst.smul (hmeas_h.comp hcont_polar.measurable)).aestronglyMeasurable
    · have hp0' : 0 < p.1 := mem_Ioi.mp hp0
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos hp0']
      by_cases hpR : p.1 < R
      · have hw_mem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp0']; exact hpR
        rw [Set.indicator_of_mem (⟨⟨hp0'.le, hpR.le⟩, ⟨hpθ.1.le, hpθ.2.le⟩⟩ : p ∈ K)]
        dsimp only [h]; rw [Set.indicator_of_mem hw_mem, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul hpR.le
          ((le_abs_self _).trans ((hB _ (ball_subset_closedBall hw_mem)).trans (le_max_left _ _)))
          (norm_nonneg _) hR_pos.le
      · have hnot : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp0']; exact hpR
        dsimp only [h]; rw [Set.indicator_of_notMem hnot, abs_zero, mul_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) p
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_polar] at hpolar
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) R, 2 * Real.pi * r * ‖f s‖ ≤
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, r • h (Complex.polarCoord.symm (r, θ)) := by
    intro r ⟨hr0, hrR⟩
    have hmvp : Real.circleAverage f s r = f s :=
      ((han_ball.mono (by rw [abs_of_pos hr0]; exact Metric.closedBall_subset_closedBall hrR.le)
        ).differentiableOn.mono closure_ball_subset_closedBall |>.diffContOnCl).circleAverage
    have hle_avg : ‖f s‖ ≤ Real.circleAverage (fun z ↦ ‖f z‖) s r := by
      rw [← hmvp, Real.circleAverage_def, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
        (inv_pos.mpr Real.two_pi_pos).le
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap s r θ)‖ =
        ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap s r θ)‖ := by
      simpa [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] using
        (show Function.Periodic (fun θ : ℝ ↦ ‖f (circleMap s r θ)‖) (2 * Real.pi) from
          fun θ ↦ by dsimp only; rw [periodic_circleMap s r θ]).intervalIntegral_add_eq 0 (-Real.pi)
    rw [Real.circleAverage_def, smul_eq_mul, hshift,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hle_avg
    have hcongr : ∫ θ in Set.Ioo (-Real.pi) Real.pi, r • h (Complex.polarCoord.symm (r, θ)) =
        r * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (circleMap s r θ)‖ := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr0]; exact hrR
      dsimp only [h]; rw [smul_eq_mul, Set.indicator_of_mem hmem]
      congr 2; rw [Complex.polarCoord_symm_apply, circleMap]; dsimp only
      congr 1; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hmul := mul_le_mul_of_nonneg_left hle_avg (by positivity : 0 ≤ 2 * Real.pi * r)
    have hcancel : 2 * Real.pi * r *
        ((2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (circleMap s r θ)‖) =
        r * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (circleMap s r θ)‖ := by
      field_simp [Real.pi_ne_zero]
    linarith [hcongr]
  have houter_le : Real.pi * R ^ 2 * ‖f s‖ ≤ ∫ w, h w := by
    rw [← hpolar]
    have hint_p : Integrable (fun p : ℝ × ℝ ↦ p.1 • h (Complex.polarCoord.symm p))
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rwa [Measure.prod_restrict]
    have hlhs : ∫ r in Set.Ioo 0 R, 2 * Real.pi * r * ‖f s‖ = Real.pi * R ^ 2 * ‖f s‖ := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR_pos.le,
        show (fun r : ℝ ↦ 2 * Real.pi * r * ‖f s‖) = fun r : ℝ ↦ (2 * Real.pi * ‖f s‖) * r ^ 1 by
          funext r; ring, intervalIntegral.integral_const_mul, integral_pow 1]; norm_num; ring
    have hmono1 := setIntegral_mono_on
      (((continuous_const.mul continuous_id).mul
        continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (hint_p.integral_prod_left.integrableOn.mono_set Set.Ioo_subset_Ioi_self)
      measurableSet_Ioo hinner
    dsimp only [Pi.mul_apply, id_eq] at hmono1
    rw [Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self] at hmono1
    have hmono2 := setIntegral_mono_set hint_p.integral_prod_left
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ integral_nonneg fun θ ↦
        smul_nonneg hr.le (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _))
      (Set.Ioo_subset_Ioi_self.eventuallySubset : (Set.Ioo 0 R : Set ℝ) ≤ᶠ[ae volume] Set.Ioi 0)
    linarith
  let box₀ : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  let G₀ : ℝ × ℝ → ℝ := fun p ↦ ‖f (s + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))‖
  have hint_G₀ : IntegrableOn G₀ box₀ volume :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      ((hf.1.continuousOn.comp (by fun_prop) fun (p : ℝ × ℝ) hp ↦ by
        change 0 < (s + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).re
        have hp1 : -R ≤ p.1 := hp.1.1; dsimp [R] at hp1; simp; linarith).norm)
  have htrans : ∫ w, h w ≤ ∫ p in box₀, G₀ p := by
    rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp' h,
      ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    refine integral_mono (((Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
        ((integrable_indicator_iff measurableSet_ball).mpr
          ((hcont_w.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
            ball_subset_closedBall)))
      (hint_G₀.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)) fun p ↦ ?_
    dsimp only [Function.comp_apply, h]
    rw [show (Complex.measurableEquivRealProd.symm p : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by
      change Complex.equivRealProdCLM.symm p = _; simp [Complex.equivRealProdCLM_symm_apply]]
    by_cases hw : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) R
    · have hdist : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ≤ R := (mem_ball_zero_iff.mp hw).le
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem (⟨abs_le.mp ((by simp : |(p.1 : ℝ)| ≤ _
        ).trans ((Complex.abs_re_le_norm _).trans hdist)), abs_le.mp ((by simp : |(p.2 : ℝ)| ≤ _
        ).trans ((Complex.abs_im_le_norm _).trans hdist))⟩ : p ∈ box₀)]
    · rw [Set.indicator_of_notMem hw]; exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
  have houter_M : ∫ p in box₀, G₀ p ≤ 2 * R * M := by
    have hint_prod : Integrable G₀
        ((volume.restrict (Set.Icc (-R) R)).prod (volume.restrict (Set.Icc (-R) R))) := by
      rwa [Measure.prod_restrict]
    dsimp only [box₀]
    rw [Measure.volume_eq_prod, setIntegral_prod G₀ (by rwa [← Measure.volume_eq_prod])]
    calc ∫ x in Set.Icc (-R) R, (∫ y in Set.Icc (-R) R, G₀ (x, y))
        ≤ ∫ _ in Set.Icc (-R) R, M :=
          setIntegral_mono_on hint_prod.integral_prod_left (integrableOn_const (by simp))
            measurableSet_Icc fun x hx ↦ by
              have hx_gt : 0 < s.re + x := by have := hx.1; dsimp [R] at this; linarith
              have heq_y : (fun y : ℝ ↦ G₀ (x, y)) =
                  fun y : ℝ ↦ ‖f (((s.re + x : ℝ) : ℂ) + ((s.im + y : ℝ) : ℂ) * Complex.I)‖ := by
                funext y; dsimp only [G₀]; congr 2; apply Complex.ext <;> simp
              have hint_y : Integrable
                  (fun y : ℝ ↦ ‖f (((s.re + x : ℝ) : ℂ) + ((s.im + y : ℝ) : ℂ) * Complex.I)‖)
                  volume := by
                simpa using (hM (s.re + x) hx_gt).1.comp_add_left s.im
              calc ∫ y in Set.Icc (-R) R, G₀ (x, y)
                  ≤ ∫ y : ℝ, ‖f (((s.re + x : ℝ) : ℂ) + ((s.im + y : ℝ) : ℂ) * Complex.I)‖ := by
                    rw [heq_y]
                    exact setIntegral_le_integral hint_y (.of_forall fun _ ↦ norm_nonneg _)
                _ = ∫ y : ℝ, ‖f (((s.re + x : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ :=
                    integral_add_left_eq_self
                      (fun y : ℝ ↦ ‖f (((s.re + x : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) s.im
                _ ≤ M := (hM (s.re + x) hx_gt).2
      _ = 2 * R * M := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  have htot : Real.pi * R ^ 2 * ‖f s‖ ≤ 2 * R * M := houter_le.trans (htrans.trans houter_M)
  rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

/-- Interior Cauchy supremum bound for `(f, f₀)` in `IsRightHalfPlaneHardyOne`. -/
theorem IsRightHalfPlaneHardyOne.norm_le_of_re_ge {f : ℂ → ℂ} {f₀ : ℝ → ℂ}
    (hf : IsRightHalfPlaneHardyOne f f₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ε ≤ s.re → ‖f s‖ ≤ C :=
  hf.inRightHalfPlaneHardyOne.norm_le_of_re_ge hε

private lemma norm_inv_one_add_exp_I_mul_sq_mul_poisson (θ : ℝ)
    (hθ₁ : -Real.pi < θ) (hθ₂ : θ < Real.pi) :
    ‖((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I))⁻¹‖ ^ 2 *
      Real.poissonKernelRight 1 (-Real.tan (θ / 2)) = (4 * Real.pi)⁻¹ := by
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2 : 0 < Real.cos (θ / 2) ^ 2 := sq_pos_of_pos hcos
  have hsq : ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 4 * Real.cos (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.one_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.add_im, Complex.one_im, Complex.cos_ofReal_im, Complex.mul_im,
      zero_add]
    have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h2 : 1 + (-Real.tan (θ / 2)) ^ 2 = (Real.cos (θ / 2) ^ 2)⁻¹ := by
    rw [neg_sq, Real.tan_eq_sin_div_cos, div_pow, one_add_div hcos2.ne',
      Real.cos_sq_add_sin_sq, one_div]
  rw [norm_inv, inv_pow, hsq, Real.poissonKernelRight_apply, one_pow, h2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi, hcos2.ne']

private lemma mul_circleChar_mem_ball {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (θ : AddCircle (1 : ℝ)) : (s : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs0,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hs1

private lemma circleChar_div_two_pi (θ : ℝ) :
    PolydiscHardyCore.circleChar (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [PolydiscHardyCore.circleChar_coe_real]; congr 1; push_cast; field_simp [Real.pi_ne_zero]

private lemma integral_addCircle_eq_Ioo_neg_pi_pi (φ : AddCircle (1 : ℝ) → ℝ) :
    ∫ θ : AddCircle (1 : ℝ), φ θ ∂PolydiscHardyCore.unitCircleMeasure =
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        φ (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) (-1 / 2 : ℝ), inv_one, one_smul]
  have hchg := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ φ (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))))
    (c := 2 * Real.pi) Real.two_pi_pos.ne' (a := -1 / 2) (b := -1 / 2 + 1)
  rw [show 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi by ring,
    show 2 * Real.pi * (-1 / 2 + 1 : ℝ) = Real.pi by ring] at hchg
  have h1 : (∫ a in (-1 / 2 : ℝ)..(-1 / 2 + 1), φ (a : AddCircle (1 : ℝ))) =
      ∫ a in (-1 / 2 : ℝ)..(-1 / 2 + 1),
        φ (((2 * Real.pi * a / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) :=
    intervalIntegral.integral_congr fun a _ ↦ by congr 2; field_simp [Real.two_pi_pos.ne']
  rw [h1, hchg, smul_eq_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma ae_circleChar_ne_neg_one :
    ∀ᵐ θ : AddCircle (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure,
      PolydiscHardyCore.circleChar θ ≠ (-1 : ℂ) := by
  rw [ae_iff]
  let S : Set (AddCircle (1 : ℝ)) := {θ | PolydiscHardyCore.circleChar θ = (-1 : ℂ)}
  have hmeas : MeasurableSet S :=
    (isClosed_singleton.preimage PolydiscHardyCore.continuous_circleChar).measurableSet
  have h0 : ∫ θ : AddCircle (1 : ℝ), S.indicator (fun _ ↦ (1 : ℝ)) θ
      ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
    rw [integral_addCircle_eq_Ioo_neg_pi_pi]
    have hzero : EqOn (fun θ : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ))
        (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))) 0 (Set.Ioo (-Real.pi) Real.pi) := by
      intro θ hθ
      have hnot : (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) ∉ S := by
        simp only [S, mem_ofPred_eq, circleChar_div_two_pi]
        exact fun h1 ↦ (Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ.1 hθ.2).1
          (by linear_combination h1)
      simp [Set.indicator_of_notMem hnot]
    rw [setIntegral_congr_fun measurableSet_Ioo hzero]; simp
  rw [integral_indicator hmeas, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
    ENNReal.toReal_eq_zero_iff] at h0
  simpa [S] using h0.resolve_right (measure_ne_top _ _)

private lemma radialMean_one_le_integral_of_continuousOn_compl_neg_one
    (h : Complex.DiskHardySpace 1) {M : ℝ}
    (hbd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖h z‖ ≤ M)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1 \ {(-1 : ℂ)}))
    (hg_eq : EqOn g h (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.DiskHardySpace.radialMean 1 h r ≤
      ∫ θ : AddCircle (1 : ℝ), ‖g (PolydiscHardyCore.circleChar θ)‖
        ∂PolydiscHardyCore.unitCircleMeasure := by
  have hlim : Tendsto (fun s : ℝ ↦ Complex.DiskHardySpace.radialMean 1 h s)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ θ : AddCircle (1 : ℝ), ‖g (PolydiscHardyCore.circleChar θ)‖
        ∂PolydiscHardyCore.unitCircleMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M 0) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      exact ((h.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (mul_circleChar_mem_ball hs.1.le hs.2)).norm.rpow_const
        fun _ ↦ Or.inr zero_le_one).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      exact Eventually.of_forall fun θ ↦ by
        simp only [Real.rpow_one, Real.norm_of_nonneg (norm_nonneg _)]
        exact (hbd _ (mul_circleChar_mem_ball hs.1.le hs.2 θ)).trans (le_max_left _ _)
    · filter_upwards [ae_circleChar_ne_neg_one] with θ hθ
      have hc : ContinuousWithinAt (fun z : ℂ ↦ ‖g z‖)
          (Metric.closedBall (0 : ℂ) 1 \ {(-1 : ℂ)}) (PolydiscHardyCore.circleChar θ) :=
        (hg_cont (PolydiscHardyCore.circleChar θ)
          ⟨by rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar],
            by simpa using hθ⟩).norm
      have hlim_s : Tendsto (fun s : ℝ ↦ ‖g ((s : ℂ) * PolydiscHardyCore.circleChar θ)‖)
          (𝓝[<] (1 : ℝ)) (𝓝 ‖g (PolydiscHardyCore.circleChar θ)‖) := by
        refine hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const
            (PolydiscHardyCore.circleChar θ)
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
          refine ⟨ball_subset_closedBall (mul_circleChar_mem_ball hs.1.le hs.2 θ), fun h1 ↦ ?_⟩
          have hn : ‖(s : ℂ) * PolydiscHardyCore.circleChar θ‖ = 1 := by rw [h1, norm_neg, norm_one]
          rw [norm_mul, Complex.norm_of_nonneg hs.1.le,
            PolydiscHardyCore.norm_circleChar, mul_one] at hn; linarith [hs.2]
      refine hlim_s.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      rw [Real.rpow_one, hg_eq (mul_circleChar_mem_ball hs.1.le hs.2 θ)]
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr1] with s hs
  exact Complex.DiskHardySpace.radialMean_mono zero_lt_one h.differentiableOn hr0 hs.1.le hs.2

private noncomputable def cayleyShiftKernel (f : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  ((1 + (ε : ℂ) + z)⁻¹) ^ 2 * f ((ε : ℂ) + Complex.rightHalfPlaneCayley 0 1 z)

private lemma continuousOn_cayleyShiftKernel {f : ℂ → ℂ}
    (han : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re}) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (cayleyShiftKernel f ε) (Metric.closedBall (0 : ℂ) 1 \ {(-1 : ℂ)}) := by
  intro z ⟨hz_cl, hz_ne⟩
  have h1z : 1 + z ≠ 0 := fun h0 ↦ hz_ne (by simp; linear_combination h0)
  have hden_ε : 1 + (ε : ℂ) + z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    have habs : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp hz_cl)
    linarith [(abs_le.mp habs).1]
  have hre : 0 < ((ε : ℂ) + Complex.rightHalfPlaneCayley 0 1 z).re := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.rightHalfPlaneCayley_re h1z]
    have hnorm_le : ‖z‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.mp hz_cl; nlinarith [norm_nonneg z]
    have hpos : 0 ≤ 0 + 1 * (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by positivity
    linarith
  have hc1 : ContinuousAt (fun u : ℂ ↦ ((1 + (ε : ℂ) + u)⁻¹) ^ 2) z :=
    (((continuousAt_const.add continuousAt_id).inv₀ hden_ε).pow 2)
  have hc2 : ContinuousAt (fun u : ℂ ↦ Complex.rightHalfPlaneCayley 0 1 u) z := by
    rw [Complex.rightHalfPlaneCayley_def]
    exact continuousAt_const.add ((continuousAt_const.mul (continuousAt_const.sub
      continuousAt_id)).div (continuousAt_const.add continuousAt_id) h1z)
  have hc3 : ContinuousAt f ((ε : ℂ) + Complex.rightHalfPlaneCayley 0 1 z) :=
    han.continuousOn.continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
  exact (hc1.mul ((hc3.comp (continuousAt_const.add continuousAt_id)).comp hc2)).continuousWithinAt

private lemma tendstoInMeasure_of_tendsto_eLpNorm_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℂ} {g : α → ℂ}
    (h : Tendsto (fun n ↦ eLpNorm (f n - g) (ENNReal.ofReal 1) μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g :=
  tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr zero_lt_one).ne' h

private lemma tendstoInMeasure_of_tendsto_Lp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 0)
    {f : ℕ → Lp ℂ p μ} {g : Lp ℂ p μ} (h : Tendsto f atTop (𝓝 g)) :
    TendstoInMeasure μ (fun n ↦ (f n : α → ℂ)) atTop (g : α → ℂ) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm hp ?_
  have hnorm := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp h)
  simp only [ENNReal.ofReal_zero] at hnorm
  refine hnorm.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
  exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)

private lemma exists_diskHardyOne_cayleyShiftKernel {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Complex.DiskHardySpace 1,
      (∀ z ∈ Metric.ball (0 : ℂ) 1, W z = cayleyShiftKernel f ε z) ∧
      (∃ B : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖W z‖ ≤ B) ∧
      ((@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ W : AddCircle (1 : ℝ) → ℂ) =ᵐ[
        PolydiscHardyCore.unitCircleMeasure]
        fun θ ↦ cayleyShiftKernel f ε (PolydiscHardyCore.circleChar θ)) := by
  have : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨Cε, _, hCε⟩ := hf.norm_le_of_re_ge hε
  have hw_diff : DifferentiableOn ℂ (cayleyShiftKernel f ε) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hden : 1 + (ε : ℂ) + z ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
      have habs : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
      linarith [(abs_lt.mp habs).1]
    have hre : 0 < ((ε : ℂ) + Complex.rightHalfPlaneCayley 0 1 z).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hz]
    exact (((((differentiableAt_const (1 + (ε : ℂ))).add differentiableAt_id).inv hden).pow 2).mul
      ((hf.1 _ hre).differentiableAt.comp z ((differentiableAt_const (ε : ℂ)).add
        ((Complex.analyticOnNhd_rightHalfPlaneCayley 0 1 z hz).differentiableAt)))
      ).differentiableWithinAt
  have hw_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖cayleyShiftKernel f ε z‖ ≤ (ε⁻¹) ^ 2 * Cε := fun z hz ↦ by
    have hden_ge : ε ≤ ‖1 + (ε : ℂ) + z‖ := by
      have h1 : 1 + ε - ‖z‖ ≤ ‖((1 + ε : ℝ) : ℂ) + z‖ := by
        have := norm_sub_norm_le ((1 + ε : ℝ) : ℂ) (-z)
        rwa [sub_neg_eq_add, norm_neg, Complex.norm_of_nonneg (by linarith)] at this
      rw [show (1 : ℂ) + (ε : ℂ) + z = ((1 + ε : ℝ) : ℂ) + z by push_cast; ring]
      linarith [mem_ball_zero_iff.mp hz]
    have hre : ε ≤ ((ε : ℂ) + Complex.rightHalfPlaneCayley 0 1 z).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hz]
    rw [cayleyShiftKernel, norm_mul, norm_pow, norm_inv]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hε hden_ge) 2)
      (hCε _ hre) (norm_nonneg _) (by positivity)
  have hrad_bd : Complex.DiskHardySpace.SatisfiesHardyBound 1 (cayleyShiftKernel f ε) :=
    ⟨(ε⁻¹) ^ 2 * Cε, fun s hs ↦ by
      rw [Complex.DiskHardySpace.radialMean_def]
      have hint1 : Integrable (fun θ : AddCircle (1 : ℝ) ↦
          ‖cayleyShiftKernel f ε ((s : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (1 : ℝ))
          PolydiscHardyCore.unitCircleMeasure := by
        simp only [Real.rpow_one]
        exact (hw_diff.continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
          (mul_circleChar_mem_ball hs.1 hs.2)).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      refine (integral_mono hint1 (integrable_const ((ε⁻¹) ^ 2 * Cε)) fun θ ↦ ?_).trans (by simp)
      simp only [Real.rpow_one]; exact hw_bd _ (mul_circleChar_mem_ball hs.1 hs.2 θ)⟩
  let W : Complex.DiskHardySpace 1 :=
    Complex.DiskHardySpace.mkOfDifferentiableOn (cayleyShiftKernel f ε) hw_diff hrad_bd
  refine ⟨W, fun z hz ↦ Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem
    (f := cayleyShiftKernel f ε) hw_diff hrad_bd hz,
    ⟨(ε⁻¹) ^ 2 * Cε, fun z hz ↦ by
      rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem
        (f := cayleyShiftKernel f ε) hw_diff hrad_bd hz]; exact hw_bd z hz⟩, ?_⟩
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrseq_pos : ∀ n : ℕ, 0 < rseq n := fun n ↦ by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rseq]; linarith
  have hrseq_lt1 : ∀ n : ℕ, rseq n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hrseq_tend : Tendsto rseq atTop (𝓝[<] (1 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [rseq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0)
      (Eventually.of_forall hrseq_lt1)
  have hlp_seq : Tendsto (fun n : ℕ ↦
      Complex.DiskHardySpace.radialSliceLp 1 (rseq n) (hrseq_pos n).le (hrseq_lt1 n) W)
      atTop (𝓝 (Complex.DiskHardySpace.boundaryLp 1 W)) := by
    have hcomp := (Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1 W).comp hrseq_tend
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hcond : 0 ≤ rseq n ∧ rseq n < 1 := ⟨(hrseq_pos n).le, hrseq_lt1 n⟩
    simp [hcond]
  have ht1 : TendstoInMeasure PolydiscHardyCore.unitCircleMeasure
      (fun (n : ℕ) (θ : AddCircle (1 : ℝ)) ↦
        cayleyShiftKernel f ε ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop ((Complex.DiskHardySpace.boundaryLp 1 W : AddCircle (1 : ℝ) → ℂ)) := by
    refine (tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal_pos.mpr zero_lt_one).ne' hlp_seq).congr'
      (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    filter_upwards [Complex.DiskHardySpace.radialSliceLp_ae_eq
      (rseq n) (hrseq_pos n).le (hrseq_lt1 n) W] with θ hθ
    rw [hθ, Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem
      (f := cayleyShiftKernel f ε) hw_diff hrad_bd
      (mul_circleChar_mem_ball (hrseq_pos n).le (hrseq_lt1 n) θ)]
  have ht2 : TendstoInMeasure PolydiscHardyCore.unitCircleMeasure
      (fun (n : ℕ) (θ : AddCircle (1 : ℝ)) ↦
        cayleyShiftKernel f ε ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (fun θ ↦ cayleyShiftKernel f ε (PolydiscHardyCore.circleChar θ)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hw_diff.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (mul_circleChar_mem_ball (hrseq_pos n).le (hrseq_lt1 n))).aestronglyMeasurable) ?_
    filter_upwards [ae_circleChar_ne_neg_one] with θ hθ
    have hc : ContinuousWithinAt (cayleyShiftKernel f ε)
        (Metric.closedBall (0 : ℂ) 1 \ {(-1 : ℂ)}) (PolydiscHardyCore.circleChar θ) :=
      continuousOn_cayleyShiftKernel hf.1 hε (PolydiscHardyCore.circleChar θ)
        ⟨by rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar], by simpa using hθ⟩
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩)
    · simpa using ((Complex.continuous_ofReal.tendsto 1).comp
        (hrseq_tend.mono_right nhdsWithin_le_nhds)).mul_const (PolydiscHardyCore.circleChar θ)
    · refine ⟨ball_subset_closedBall
        (mul_circleChar_mem_ball (hrseq_pos n).le (hrseq_lt1 n) θ), fun h1 ↦ ?_⟩
      have hn : ‖(rseq n : ℂ) * PolydiscHardyCore.circleChar θ‖ = 1 := by
        rw [h1, norm_neg, norm_one]
      rw [norm_mul, Complex.norm_of_nonneg (hrseq_pos n).le,
        PolydiscHardyCore.norm_circleChar, mul_one] at hn
      linarith [hrseq_lt1 n]
  exact tendstoInMeasure_ae_unique ht1 ht2

private noncomputable def cayleyShiftDiskHardy {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) {ε : ℝ} (hε : 0 < ε) : Complex.DiskHardySpace 1 :=
  Classical.choose (exists_diskHardyOne_cayleyShiftKernel hf hε)

private lemma cayleyShiftDiskHardy_apply {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cayleyShiftDiskHardy hf hε z = cayleyShiftKernel f ε z :=
  (Classical.choose_spec (exists_diskHardyOne_cayleyShiftKernel hf hε)).1 z hz

private lemma cayleyShiftDiskHardy_bounded {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖cayleyShiftDiskHardy hf hε z‖ ≤ B :=
  (Classical.choose_spec (exists_diskHardyOne_cayleyShiftKernel hf hε)).2.1

private lemma cayleyShiftDiskHardy_boundaryLp_ae {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) {ε : ℝ} (hε : 0 < ε) :
    (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ (cayleyShiftDiskHardy hf hε) :
      AddCircle (1 : ℝ) → ℂ) =ᵐ[PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ cayleyShiftKernel f ε (PolydiscHardyCore.circleChar θ) :=
  (Classical.choose_spec (exists_diskHardyOne_cayleyShiftKernel hf hε)).2.2

private lemma integrableOn_inv_poissonKernelRight_mul_of_integrable {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) :
    IntegrableOn (fun θ : ℝ ↦ (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ *
      φ (-Real.tan (θ / 2))) (Set.Ioo (-Real.pi) Real.pi) volume := by
  have h1 : Integrable (fun t : ℝ ↦
      Real.poissonKernelRight 1 t • ((Real.poissonKernelRight 1 t)⁻¹ * φ t)) volume :=
    hφ.congr (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [smul_eq_mul, mul_inv_cancel_left₀ (Real.poissonKernelRight_pos zero_lt_one t).ne'])
  exact IntegrableOn.congr_fun ((Real.integrable_poissonKernelRight_iff zero_lt_one
    (fun t : ℝ ↦ (Real.poissonKernelRight 1 t)⁻¹ * φ t)).mp h1)
    (fun θ _ ↦ by simp only [neg_mul, one_mul]) measurableSet_Ioo

private lemma integral_Ioo_inv_poissonKernelRight_mul {φ : ℝ → ℝ} :
    (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ * φ (-Real.tan (θ / 2)) =
      ∫ t : ℝ, φ t := by
  have h := Real.integral_Ioo_neg_pi_pi_comp_tan zero_lt_one
    (fun t : ℝ ↦ (Real.poissonKernelRight 1 t)⁻¹ * φ t)
  simp only [neg_mul, one_mul, smul_eq_mul] at h
  exact h.trans (integral_congr_ae (Eventually.of_forall fun t ↦
    mul_inv_cancel_left₀ (Real.poissonKernelRight_pos zero_lt_one t).ne' _))

private lemma norm_inv_one_add_eps_add_exp_sq_le (ε θ : ℝ) (hε : 0 < ε)
    (hθ₁ : -Real.pi < θ) (hθ₂ : θ < Real.pi) :
    ‖((1 + (ε : ℂ) + Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ 2‖ ≤
      (4 * Real.pi)⁻¹ * (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ := by
  have hbd := Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ₁ hθ₂
  have hden_ge : ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤
      ‖1 + (ε : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.add_im,
      Complex.one_im, Complex.ofReal_im, add_zero]
    have hcos : -1 ≤ (Complex.exp ((θ : ℂ) * Complex.I)).re := by
      rw [Complex.exp_ofReal_mul_I_re]; exact Real.neg_one_le_cos θ
    nlinarith [sq_nonneg ε]
  have hinv_le : ‖((1 + (ε : ℂ) + Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ 2‖ ≤
      ‖(((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ 2‖ := by
    rw [norm_pow, norm_inv, inv_pow, norm_pow, norm_inv, inv_pow]
    exact inv_anti₀ (sq_pos_of_pos (norm_pos_iff.mpr hbd.1)) hden_ge
  refine hinv_le.trans_eq ?_
  rw [norm_pow, ← norm_inv_one_add_exp_I_mul_sq_mul_poisson θ hθ₁ hθ₂, mul_assoc,
    mul_inv_cancel₀ (Real.poissonKernelRight_pos zero_lt_one _).ne', mul_one]

/-- Cayley pullback from pure $H^1(\mathbb{C}_+)$ to $H^1(\mathbb{D})$: for any `f` satisfying
`InRightHalfPlaneHardyOne f`, the Cayley pullback
`z ↦ (1 + z)⁻¹ ^ 2 * f (Complex.rightHalfPlaneCayley 0 1 z)` belongs to
`Complex.DiskHardySpace 1`. -/
theorem InRightHalfPlaneHardyOne.exists_diskHardyOne_pullback {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) :
    ∃ F : Complex.DiskHardySpace 1,
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        F z = (1 + z)⁻¹ ^ 2 * f (Complex.rightHalfPlaneCayley 0 1 z) := by
  have : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨M, _, hM⟩ := hf.2
  let F_fn : ℂ → ℂ := fun z ↦ (1 + z)⁻¹ ^ 2 * f (Complex.rightHalfPlaneCayley 0 1 z)
  have hF_diff : DifferentiableOn ℂ F_fn (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (((((differentiableAt_const (1 : ℂ)).add differentiableAt_id).inv
      (Complex.one_add_ne_zero_of_mem_ball hz)).pow 2).mul
      ((hf.1 _ (Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hz)).differentiableAt.comp
        z (Complex.analyticOnNhd_rightHalfPlaneCayley 0 1 z hz).differentiableAt)
      ).differentiableWithinAt
  have hshift_rad : ∀ {ε : ℝ} (hε : 0 < ε) {r : ℝ}, 0 ≤ r → r < 1 →
      Complex.DiskHardySpace.radialMean 1 (cayleyShiftDiskHardy hf hε) r ≤
        (4 * Real.pi)⁻¹ * M := by
    intro ε hε r hr0 hr1
    obtain ⟨Bε, hBε⟩ := cayleyShiftDiskHardy_bounded hf hε
    refine (radialMean_one_le_integral_of_continuousOn_compl_neg_one
      (cayleyShiftDiskHardy hf hε) hBε (continuousOn_cayleyShiftKernel hf.1 hε)
      (fun z hz ↦ (cayleyShiftDiskHardy_apply hf hε hz).symm) hr0 hr1).trans ?_
    rw [integral_addCircle_eq_Ioo_neg_pi_pi]
    have hcont_k : ContinuousOn
        (fun θ : ℝ ↦ ‖cayleyShiftKernel f ε
          (PolydiscHardyCore.circleChar (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))))‖)
        (Set.Ioo (-Real.pi) Real.pi) :=
      (((continuousOn_cayleyShiftKernel hf.1 hε).comp
        (PolydiscHardyCore.continuous_circleChar.comp
          (QuotientAddGroup.continuous_mk.comp
            (continuous_id.div_const (2 * Real.pi)))).continuousOn
        fun θ hθ ↦ ⟨by
          dsimp only [Function.comp_apply, id_eq]
          rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar], fun h1 ↦ by
          dsimp only [Function.comp_apply, id_eq] at h1
          rw [mem_singleton_iff, circleChar_div_two_pi] at h1
          exact (Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ.1 hθ.2).1
            (by linear_combination h1)⟩).norm)
    have hmeas_k : AEStronglyMeasurable
        (fun θ : ℝ ↦ ‖cayleyShiftKernel f ε
          (PolydiscHardyCore.circleChar (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))))‖)
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
      hcont_k.aestronglyMeasurable measurableSet_Ioo
    have hdom_int : IntegrableOn
        (fun θ : ℝ ↦ (4 * Real.pi)⁻¹ * ((Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ *
          ‖f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I)‖))
        (Set.Ioo (-Real.pi) Real.pi) volume :=
      (integrableOn_inv_poissonKernelRight_mul_of_integrable (hM ε hε).1).const_mul _
    have hpt : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        ‖cayleyShiftKernel f ε
          (PolydiscHardyCore.circleChar (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))))‖ ≤
        (4 * Real.pi)⁻¹ * ((Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ *
          ‖f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I)‖) := fun θ hθ ↦ by
      rw [circleChar_div_two_pi]
      have hbd := Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ.1 hθ.2
      simp only [Complex.ofReal_zero, zero_add, neg_mul, one_mul] at hbd
      dsimp only [cayleyShiftKernel]
      rw [hbd.2, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (norm_inv_one_add_eps_add_exp_sq_le ε θ hε hθ.1 hθ.2) (norm_nonneg _)
    calc (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            ‖cayleyShiftKernel f ε
              (PolydiscHardyCore.circleChar (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))))‖
        ≤ (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            (4 * Real.pi)⁻¹ * ((Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ *
              ‖f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I)‖) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (hdom_int.mono' hmeas_k
              (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt θ hθ))
              hdom_int measurableSet_Ioo hpt) (by positivity)
      _ = (4 * Real.pi)⁻¹ * ∫ t : ℝ, ‖f ((ε : ℂ) + (t : ℂ) * Complex.I)‖ := by
          rw [MeasureTheory.integral_const_mul (r := (4 * Real.pi)⁻¹), ← mul_assoc,
            mul_comm (2 * Real.pi)⁻¹ (4 * Real.pi)⁻¹, mul_assoc,
            integral_Ioo_inv_poissonKernelRight_mul
              (φ := fun t : ℝ ↦ ‖f ((ε : ℂ) + (t : ℂ) * Complex.I)‖)]
      _ ≤ (4 * Real.pi)⁻¹ * M := mul_le_mul_of_nonneg_left (hM ε hε).2 (by positivity)
  have hrad_bd : Complex.DiskHardySpace.SatisfiesHardyBound 1 F_fn := by
    refine ⟨(4 * Real.pi)⁻¹ * M, fun r ⟨hr0, hr1⟩ ↦ ?_⟩
    let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp [εSeq]; positivity
    have hε_le1 : ∀ n : ℕ, εSeq n ≤ 1 := fun n ↦ by
      dsimp [εSeq]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hε_tend : Tendsto εSeq atTop (𝓝 0) := by
      simpa [εSeq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) r
    have hK_cont : ContinuousOn
        (fun p : ℝ × ℂ ↦ ‖f ((p.1 : ℂ) + Complex.rightHalfPlaneCayley 0 1 p.2)‖) K := by
      refine (hf.1.continuousOn.comp ?_ fun p hp ↦ ?_).norm
      · refine (Complex.continuous_ofReal.comp continuous_fst).continuousOn.add
          ((Complex.analyticOnNhd_rightHalfPlaneCayley 0 1).continuousOn.mono
            (closedBall_subset_ball hr1) |>.comp continuous_snd.continuousOn fun p hp ↦ hp.2)
      · change 0 < ((p.1 : ℂ) + Complex.rightHalfPlaneCayley 0 1 p.2).re
        rw [Complex.add_re, Complex.ofReal_re]
        linarith [hp.1.1,
          Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one
            (closedBall_subset_ball hr1 hp.2)]
    obtain ⟨Br, hBr⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r)
      ).exists_bound_of_continuousOn hK_cont
    have hlim : Tendsto
        (fun n : ℕ ↦ Complex.DiskHardySpace.radialMean 1 (cayleyShiftDiskHardy hf (hε_pos n)) r)
        atTop (𝓝 (Complex.DiskHardySpace.radialMean 1 F_fn r)) := by
      simp only [Complex.DiskHardySpace.radialMean_def, Real.rpow_one]
      refine tendsto_integral_of_dominated_convergence
        (fun _ : AddCircle (1 : ℝ) ↦ ((1 - r)⁻¹) ^ 2 * max Br 0) ?_ (integrable_const _) ?_ ?_
      · intro n
        exact ((cayleyShiftDiskHardy hf (hε_pos n)).continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
          (mul_circleChar_mem_ball hr0 hr1)).norm.aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun θ ↦ ?_
        let z : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
        have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mul_circleChar_mem_ball hr0 hr1 θ
        have hz_norm : ‖z‖ = r := by
          dsimp [z]; rw [norm_mul, Complex.norm_of_nonneg hr0,
            PolydiscHardyCore.norm_circleChar, mul_one]
        rw [Real.norm_of_nonneg (norm_nonneg _), cayleyShiftDiskHardy_apply hf (hε_pos n) hz_ball,
          cayleyShiftKernel, norm_mul, norm_pow, norm_inv]
        have hden : 1 - r ≤ ‖1 + (εSeq n : ℂ) + z‖ := by
          have h1 := norm_sub_norm_le ((1 + εSeq n : ℝ) : ℂ) (-z)
          rw [sub_neg_eq_add, norm_neg, Complex.norm_of_nonneg (by linarith [hε_pos n]),
            hz_norm, show ((1 + εSeq n : ℝ) : ℂ) + z = 1 + (εSeq n : ℂ) + z by push_cast; ring]
            at h1
          linarith [hε_pos n]
        have hfp : ‖f ((εSeq n : ℂ) + Complex.rightHalfPlaneCayley 0 1 z)‖ ≤ max Br 0 := by
          have hpK : (εSeq n, z) ∈ K :=
            ⟨⟨(hε_pos n).le, hε_le1 n⟩, mem_closedBall_zero_iff.mpr hz_norm.le⟩
          exact (le_abs_self _).trans ((hBr _ hpK).trans (le_max_left _ _))
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hden) 2)
          hfp (norm_nonneg _) (by positivity)
      · refine Eventually.of_forall fun θ ↦ ?_
        let z : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
        have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mul_circleChar_mem_ball hr0 hr1 θ
        have hc1 : ContinuousAt (fun x : ℝ ↦ (((1 : ℂ) + (x : ℂ) + z)⁻¹) ^ 2) 0 :=
          ((((continuousAt_const.add Complex.continuous_ofReal.continuousAt).add
            (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ z) 0)).inv₀
            (by simpa using Complex.one_add_ne_zero_of_mem_ball hz_ball)).pow 2)
        have hc2 : ContinuousAt (fun x : ℝ ↦ f ((x : ℂ) + Complex.rightHalfPlaneCayley 0 1 z)) 0 :=
          (hf.1.continuousOn.continuousAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
              (by simpa using
                Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hz_ball))).comp
            (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
        have hpt_lim := ((hc1.mul hc2).norm.tendsto.comp hε_tend)
        simp only [Pi.mul_apply, Complex.ofReal_zero, add_zero, zero_add] at hpt_lim
        exact hpt_lim.congr fun n ↦ by
          rw [cayleyShiftDiskHardy_apply hf (hε_pos n) hz_ball]; rfl
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ hshift_rad (hε_pos n) hr0 hr1)
  exact ⟨Complex.DiskHardySpace.mkOfDifferentiableOn F_fn hF_diff hrad_bd, fun z hz ↦
    Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hF_diff hrad_bd hz⟩

/-- Canonical `Complex.DiskHardySpace 1` Cayley pullback attached to
`hf : InRightHalfPlaneHardyOne f`. -/
noncomputable def InRightHalfPlaneHardyOne.diskHardyOnePullback {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) : Complex.DiskHardySpace 1 :=
  Classical.choose hf.exists_diskHardyOne_pullback

/-- Definitional equation for `InRightHalfPlaneHardyOne.diskHardyOnePullback`. -/
theorem InRightHalfPlaneHardyOne.diskHardyOnePullback_def {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) :
    hf.diskHardyOnePullback = Classical.choose hf.exists_diskHardyOne_pullback := rfl

/-- Pointwise evaluation of `hf.diskHardyOnePullback` on `Metric.ball (0 : ℂ) 1`. -/
theorem InRightHalfPlaneHardyOne.diskHardyOnePullback_apply_of_mem {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hf.diskHardyOnePullback z = (1 + z)⁻¹ ^ 2 * f (Complex.rightHalfPlaneCayley 0 1 z) :=
  Classical.choose_spec hf.exists_diskHardyOne_pullback z hz

/-- Canonical boundary trace on `iℝ` (`y ↦ f(i y)`) of `hf : InRightHalfPlaneHardyOne f`,
transported from `boundaryLp 1 hf.diskHardyOnePullback` via `θ = -2 * arctan y`. -/
noncomputable def InRightHalfPlaneHardyOne.boundaryTrace {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) (y : ℝ) : ℂ :=
  (1 + Complex.exp (((-2 * Real.arctan y : ℝ) : ℂ) * Complex.I)) ^ 2 *
    (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.diskHardyOnePullback :
      AddCircle (1 : ℝ) → ℂ) (((-2 * Real.arctan y / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))

/-- Definitional equation for `InRightHalfPlaneHardyOne.boundaryTrace`. -/
theorem InRightHalfPlaneHardyOne.boundaryTrace_def {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) :
    hf.boundaryTrace = fun y : ℝ ↦
      (1 + Complex.exp (((-2 * Real.arctan y : ℝ) : ℂ) * Complex.I)) ^ 2 *
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.diskHardyOnePullback :
          AddCircle (1 : ℝ) → ℂ)
          (((-2 * Real.arctan y / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := rfl

/-- Pointwise evaluation of `InRightHalfPlaneHardyOne.boundaryTrace`. -/
@[simp, grind =]
theorem InRightHalfPlaneHardyOne.boundaryTrace_apply {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) (y : ℝ) :
    hf.boundaryTrace y =
      (1 + Complex.exp (((-2 * Real.arctan y : ℝ) : ℂ) * Complex.I)) ^ 2 *
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.diskHardyOnePullback :
          AddCircle (1 : ℝ) → ℂ)
          (((-2 * Real.arctan y / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := rfl

/-- Evaluation of `hf.boundaryTrace` at `-Real.tan (θ / 2)` for `θ ∈ (-π, π)`. -/
theorem InRightHalfPlaneHardyOne.boundaryTrace_neg_tan_half {f : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) {θ : ℝ} (hθ₁ : -Real.pi < θ) (hθ₂ : θ < Real.pi) :
    hf.boundaryTrace (-Real.tan (θ / 2)) =
      (1 + Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 *
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.diskHardyOnePullback :
          AddCircle (1 : ℝ) → ℂ) (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  have hθ : -2 * Real.arctan (-Real.tan (θ / 2)) = θ := by
    rw [Real.arctan_neg, Real.arctan_tan (by linarith) (by linarith)]; ring
  rw [hf.boundaryTrace_apply, hθ]

private lemma measure_preimage_div_two_pi_eq_zero {S : Set (AddCircle (1 : ℝ))}
    (hS0 : PolydiscHardyCore.unitCircleMeasure S = 0) :
    volume ({θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧
      ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) ∈ S}) = 0 := by
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hS0
  have hmeas_map : Measurable (fun θ : ℝ ↦ ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) :=
    (QuotientAddGroup.continuous_mk.comp (continuous_id.div_const _)).measurable
  have h0 : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      T.indicator (fun _ ↦ (1 : ℝ)) (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
    have heq := integral_addCircle_eq_Ioo_neg_pi_pi (T.indicator (fun _ ↦ (1 : ℝ)))
    rw [integral_indicator hTm, setIntegral_const, Measure.real, hT0] at heq
    simp only [ENNReal.toReal_zero, zero_smul] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have hint_ind : IntegrableOn
      (fun θ : ℝ ↦
        T.indicator (fun _ ↦ (1 : ℝ)) (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))))
      (Set.Ioo (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
      ((measurable_const.indicator hTm).comp hmeas_map).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun (θ : ℝ) _ ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        by_cases h : ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) ∈ T <;> simp [h])
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun (_ : ℝ) _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hint_ind).mp h0
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae0
  refine measure_mono_null (fun (θ : ℝ) hθ ↦ ?_) hae0
  change _ ∧ _ at hθ
  exact ⟨fun h0 ↦ one_ne_zero (by rwa [Set.indicator_of_mem (hST hθ.2)] at h0), hθ.1⟩

private lemma tendsto_integral_Ioo_cayleyShiftKernel {f : ℂ → ℂ} {f₀ : ℝ → ℂ}
    (hf : IsRightHalfPlaneHardyOne f f₀) :
    (∀ ε : ℝ, 0 < ε →
      AEStronglyMeasurable (fun θ : ℝ ↦ cayleyShiftKernel f ε (Complex.exp ((θ : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) ∧
      AEStronglyMeasurable
        (fun θ : ℝ ↦ ((1 + Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 * f₀ (-Real.tan (θ / 2))))
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) ∧
      IntegrableOn (fun θ : ℝ ↦ ‖cayleyShiftKernel f ε (Complex.exp ((θ : ℂ) * Complex.I)) -
          ((1 + Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 * f₀ (-Real.tan (θ / 2)))‖)
        (Set.Ioo (-Real.pi) Real.pi) volume) ∧
    Tendsto (fun ε : ℝ ↦
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ‖cayleyShiftKernel f ε (Complex.exp ((θ : ℂ) * Complex.I)) -
          ((1 + Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 * f₀ (-Real.tan (θ / 2)))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let cEps (ε θ : ℝ) : ℂ := ((1 + (ε : ℂ) + Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ 2
  let cZero (θ : ℝ) : ℂ := ((1 + Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ 2
  let g₀ : ℝ → ℂ := fun θ ↦ cZero θ * f₀ (-Real.tan (θ / 2))
  have hm2 : AEStronglyMeasurable (fun θ : ℝ ↦ f₀ (-Real.tan (θ / 2)))
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    have hint_R : Integrable (fun t : ℝ ↦ Real.poissonKernelRight 1 t • f₀ t) volume := by
      have h1 : Integrable (fun t : ℝ ↦ (Real.poissonKernelRight 1 t : ℂ) * f₀ t) volume :=
        hf.2.1.bdd_mul
          ((Complex.continuous_ofReal.comp
            (Real.continuous_poissonKernelRight one_ne_zero)).aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ by
            rw [Complex.norm_real,
              Real.norm_of_nonneg (Real.poissonKernelRight_nonneg zero_le_one t)]
            exact (Real.poissonKernelRight_le_inv_pi_mul zero_lt_one t).trans_eq (by rw [mul_one]))
      simpa only [Complex.real_smul] using h1
    exact ((Real.integrable_poissonKernelRight_iff zero_lt_one f₀).mp
      hint_R).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦ by simp only [neg_mul, one_mul])
  have hmeas_g₀ : AEStronglyMeasurable g₀ (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    refine (ContinuousOn.aestronglyMeasurable (fun θ hθ ↦ ?_) measurableSet_Ioo).mul hm2
    exact (((continuousAt_const.add (Complex.continuous_exp.continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).inv₀
      (Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ.1 hθ.2).1).pow 2).continuousWithinAt
  have hmeas_wIoo : ∀ ε : ℝ, 0 < ε →
      AEStronglyMeasurable (fun θ : ℝ ↦ cayleyShiftKernel f ε (Complex.exp ((θ : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := fun ε hε ↦
    ContinuousOn.aestronglyMeasurable ((continuousOn_cayleyShiftKernel hf.1 hε).comp
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)).continuousOn
      fun x hx ↦ ⟨by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I], fun h1 ↦ by
        rw [mem_singleton_iff] at h1
        exact (Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hx.1 hx.2).1 (by linear_combination h1)⟩)
      measurableSet_Ioo
  have hdom_f₀ : IntegrableOn
      (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * ((Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ *
        ‖f₀ (-Real.tan (θ / 2))‖)) (Set.Ioo (-Real.pi) Real.pi) volume :=
    (integrableOn_inv_poissonKernelRight_mul_of_integrable hf.2.1.norm).const_mul _
  have hsub_coeff_le : ∀ ε : ℝ, 0 < ε → ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      ‖cEps ε θ‖ ≤ (4 * Real.pi)⁻¹ * (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ ∧
      ‖cEps ε θ - cZero θ‖ ≤
        (2 * Real.pi)⁻¹ * (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ := by
    intro ε hε θ hθ
    have hA := norm_inv_one_add_eps_add_exp_sq_le ε θ hε hθ.1 hθ.2
    have heq_inv : ‖cZero θ‖ =
        (4 * Real.pi)⁻¹ * (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ := by
      dsimp only [cZero]
      rw [norm_pow, ← norm_inv_one_add_exp_I_mul_sq_mul_poisson θ hθ.1 hθ.2, mul_assoc,
        mul_inv_cancel₀ (Real.poissonKernelRight_pos zero_lt_one _).ne', mul_one]
    refine ⟨hA, ?_⟩
    have htwo : (2 : ℝ) * (4 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [mul_inv, show (4 : ℝ) = 2 * 2 by norm_num, mul_inv]; ring
    calc ‖cEps ε θ - cZero θ‖ ≤ ‖cEps ε θ‖ + ‖cZero θ‖ := norm_sub_le _ _
      _ ≤ 2 * ‖cZero θ‖ := by dsimp only [cEps]; linarith [heq_inv]
      _ = (2 * Real.pi)⁻¹ * (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ := by
          rw [heq_inv, ← mul_assoc, htwo]
  have hint_t1 : ∀ ε : ℝ, 0 < ε → IntegrableOn
      (fun θ : ℝ ↦ (4 * Real.pi)⁻¹ * ((Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ *
        ‖f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I) -
          f₀ (-Real.tan (θ / 2))‖)) (Set.Ioo (-Real.pi) Real.pi) volume := fun ε hε ↦ by
    obtain ⟨_, _, hM⟩ := hf.2.2.2
    have hdiff_int : Integrable (fun t : ℝ ↦ ‖f ((ε : ℂ) + (t : ℂ) * Complex.I) - f₀ t‖) volume :=
      ((hM ε hε).1.add hf.2.1.norm).mono'
        (((hf.1.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
          change 0 < ((ε : ℂ) + (t : ℂ) * Complex.I).re; simp [hε]).aestronglyMeasurable.sub
          hf.2.1.aestronglyMeasurable).norm)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
    exact (integrableOn_inv_poissonKernelRight_mul_of_integrable hdiff_int).const_mul _
  have hint_t2 : ∀ ε : ℝ, 0 < ε → IntegrableOn
      (fun θ : ℝ ↦ ‖cEps ε θ - cZero θ‖ * ‖f₀ (-Real.tan (θ / 2))‖)
      (Set.Ioo (-Real.pi) Real.pi) volume := fun ε hε ↦ by
    have hdiff_meas : AEStronglyMeasurable (fun θ : ℝ ↦ ‖cEps ε θ - cZero θ‖)
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
      refine ContinuousOn.aestronglyMeasurable (fun θ hθ ↦ ?_) measurableSet_Ioo
      have hbd := Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ.1 hθ.2
      have hne_ε : 1 + (ε : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
        have hcos : -1 ≤ (Complex.exp ((θ : ℂ) * Complex.I)).re := by
          rw [Complex.exp_ofReal_mul_I_re]; exact Real.neg_one_le_cos θ
        linarith
      have hcexp : ContinuousAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) θ :=
        Complex.continuous_exp.continuousAt.comp
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact ((((continuousAt_const.add hcexp).inv₀ hne_ε).pow 2).sub
        (((continuousAt_const.add hcexp).inv₀ hbd.1).pow 2)).norm.continuousWithinAt
    refine hdom_f₀.mono' (hdiff_meas.mul hm2.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (hsub_coeff_le ε hε θ hθ).2 (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _)
  have hpt_dom : ∀ ε : ℝ, 0 < ε → ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      ‖cayleyShiftKernel f ε (Complex.exp ((θ : ℂ) * Complex.I)) - g₀ θ‖ ≤
        (4 * Real.pi)⁻¹ * ((Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ *
          ‖f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I) - f₀ (-Real.tan (θ / 2))‖) +
        ‖cEps ε θ - cZero θ‖ * ‖f₀ (-Real.tan (θ / 2))‖ := fun ε hε θ hθ ↦ by
    have hbd := Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ.1 hθ.2
    simp only [Complex.ofReal_zero, zero_add, neg_mul, one_mul] at hbd
    dsimp only [cayleyShiftKernel, g₀]; rw [hbd.2]
    obtain ⟨hA, _⟩ := hsub_coeff_le ε hε θ hθ
    calc ‖cEps ε θ * f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I) -
            cZero θ * f₀ (-Real.tan (θ / 2))‖
        = ‖cEps ε θ * (f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I) -
            f₀ (-Real.tan (θ / 2))) + (cEps ε θ - cZero θ) * f₀ (-Real.tan (θ / 2))‖ := by
          congr 1; ring
      _ ≤ ‖cEps ε θ * (f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I) -
            f₀ (-Real.tan (θ / 2)))‖ + ‖(cEps ε θ - cZero θ) * f₀ (-Real.tan (θ / 2))‖ :=
          norm_add_le _ _
      _ ≤ ((4 * Real.pi)⁻¹ * (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹) *
            ‖f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I) - f₀ (-Real.tan (θ / 2))‖ +
            ‖cEps ε θ - cZero θ‖ * ‖f₀ (-Real.tan (θ / 2))‖ := by
          rw [norm_mul, norm_mul]
          exact add_le_add_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) _
      _ = _ := by ring
  have hint_diff_Ioo : ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun θ : ℝ ↦ ‖cayleyShiftKernel f ε (Complex.exp ((θ : ℂ) * Complex.I)) - g₀ θ‖)
        (Set.Ioo (-Real.pi) Real.pi) volume := fun ε hε ↦
    ((hint_t1 ε hε).add (hint_t2 ε hε)).mono' ((hmeas_wIoo ε hε).sub hmeas_g₀).norm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_dom ε hε θ hθ)
  refine ⟨fun ε hε ↦ ⟨hmeas_wIoo ε hε, hmeas_g₀, hint_diff_Ioo ε hε⟩, ?_⟩
  have hterm1 : Tendsto (fun ε : ℝ ↦
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (4 * Real.pi)⁻¹ * ((Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ *
          ‖f ((ε : ℂ) + ((-Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I) -
            f₀ (-Real.tan (θ / 2))‖)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hf.2.2.1
    rw [mul_zero] at hlim1
    refine hlim1.congr fun ε ↦ ?_
    rw [MeasureTheory.integral_const_mul (r := (4 * Real.pi)⁻¹),
      ← integral_Ioo_inv_poissonKernelRight_mul
        (φ := fun t : ℝ ↦ ‖f ((ε : ℂ) + (t : ℂ) * Complex.I) - f₀ t‖)]
    ring
  have hterm2 : Tendsto (fun ε : ℝ ↦
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖cEps ε θ - cZero θ‖ * ‖f₀ (-Real.tan (θ / 2))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim2 : Tendsto (fun ε : ℝ ↦
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖cEps ε θ - cZero θ‖ * ‖f₀ (-Real.tan (θ / 2))‖)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ in Set.Ioo (-Real.pi) Real.pi, (0 : ℝ))) :=
      tendsto_integral_filter_of_dominated_convergence
        (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * ((Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ *
          ‖f₀ (-Real.tan (θ / 2))‖))
        (by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          exact (hint_t2 ε hε).aestronglyMeasurable)
        (by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
          rw [Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_right (hsub_coeff_le ε hε θ hθ).2
            (norm_nonneg (f₀ (-Real.tan (θ / 2))))).trans_eq (mul_assoc _ _ _))
        hdom_f₀
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
          have hbd := Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ.1 hθ.2
          have h1 : ContinuousAt (fun x : ℝ ↦ cEps x θ) 0 :=
            ((((continuousAt_const.add Complex.continuous_ofReal.continuousAt).add
              continuousAt_const).inv₀ (by simpa using hbd.1)).pow 2)
          have h0 : ‖cEps 0 θ - cZero θ‖ * ‖f₀ (-Real.tan (θ / 2))‖ = 0 := by simp [cEps, cZero]
          simpa [h0] using
            ((h1.sub (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ cZero θ) 0)).norm.mul_const
              ‖f₀ (-Real.tan (θ / 2))‖).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    simpa using hlim2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hterm1.add hterm2)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (setIntegral_mono_on (hint_diff_Ioo ε hε) ((hint_t1 ε hε).add (hint_t2 ε hε))
    measurableSet_Ioo (hpt_dom ε hε)).trans
    (le_of_eq (integral_add' (hint_t1 ε hε) (hint_t2 ε hε)))

/-- Cayley pullback from trace-paired $H^1(\mathbb{C}_+)$ to $H^1(\mathbb{D})$: for every
`(f, f₀)` satisfying `IsRightHalfPlaneHardyOne`, the Cayley-transformed function
`z ↦ (1 + z)⁻¹ ^ 2 * f (Complex.rightHalfPlaneCayley 0 1 z)` belongs to
`Complex.DiskHardySpace 1`, and its boundary trace on `(-π, π)` equals
`θ ↦ (1 + exp (θ * I))⁻¹ ^ 2 * f₀ (-Real.tan (θ / 2))` almost everywhere. -/
theorem IsRightHalfPlaneHardyOne.exists_diskHardyOne_pullback {f : ℂ → ℂ} {f₀ : ℝ → ℂ}
    (hf : IsRightHalfPlaneHardyOne f f₀) :
    ∃ F : Complex.DiskHardySpace 1,
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        F z = (1 + z)⁻¹ ^ 2 * f (Complex.rightHalfPlaneCayley 0 1 z)) ∧
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ F : AddCircle (1 : ℝ) → ℂ)
          ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
        (1 + Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 * f₀ (-Real.tan (θ / 2)) := by
  have : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  let hf_in := hf.inRightHalfPlaneHardyOne
  let g₀ : ℝ → ℂ := fun θ ↦ (1 + Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 * f₀ (-Real.tan (θ / 2))
  obtain ⟨hmeas_int, hb_tend⟩ := tendsto_integral_Ioo_cayleyShiftKernel hf
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεSeq_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp [εSeq]; positivity
  have hεSeq_tend : Tendsto εSeq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [εSeq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Eventually.of_forall hεSeq_pos⟩
  let WSeq : ℕ → Complex.DiskHardySpace 1 := fun n ↦ cayleyShiftDiskHardy hf_in (hεSeq_pos n)
  let diffK (n : ℕ) (θ : ℝ) : ℂ :=
    cayleyShiftKernel f (εSeq n) (Complex.exp ((θ : ℂ) * Complex.I)) - g₀ θ
  have hIoo_tend : Tendsto (fun n : ℕ ↦ ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖diffK n θ‖)
      atTop (𝓝 0) := hb_tend.comp hεSeq_tend
  have hWSeq_norm_le : ∀ n m : ℕ, ‖WSeq n - WSeq m‖ ≤
      (2 * Real.pi)⁻¹ * ((∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖diffK n θ‖) +
        (∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖diffK m θ‖)) := by
    intro n m
    obtain ⟨Bn, hBn⟩ := cayleyShiftDiskHardy_bounded hf_in (hεSeq_pos n)
    obtain ⟨Bm, hBm⟩ := cayleyShiftDiskHardy_bounded hf_in (hεSeq_pos m)
    refine le_of_tendsto (by simpa [Real.rpow_one] using
      Complex.DiskHardySpace.tendsto_radialMean (WSeq n - WSeq m)) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    refine (radialMean_one_le_integral_of_continuousOn_compl_neg_one (WSeq n - WSeq m)
      (fun z hz ↦ by
        rw [Complex.DiskHardySpace.sub_apply]
        exact (norm_sub_le _ _).trans (add_le_add (hBn z hz) (hBm z hz)))
      ((continuousOn_cayleyShiftKernel hf.1 (hεSeq_pos n)).sub
        (continuousOn_cayleyShiftKernel hf.1 (hεSeq_pos m)))
      (fun z hz ↦ by
        rw [Complex.DiskHardySpace.sub_apply, cayleyShiftDiskHardy_apply hf_in (hεSeq_pos n) hz,
          cayleyShiftDiskHardy_apply hf_in (hεSeq_pos m) hz]; rfl)
      hr.1.le hr.2).trans ?_
    rw [integral_addCircle_eq_Ioo_neg_pi_pi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hn := (hmeas_int (εSeq n) (hεSeq_pos n)).2.2
    have hm := (hmeas_int (εSeq m) (hεSeq_pos m)).2.2
    rw [← integral_add hn hm]
    have htri : ∀ θ : ℝ,
        ‖cayleyShiftKernel f (εSeq n) (Complex.exp ((θ : ℂ) * Complex.I)) -
            cayleyShiftKernel f (εSeq m) (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
          ‖diffK n θ‖ + ‖diffK m θ‖ := fun θ ↦ by
      dsimp only [diffK]; rw [norm_sub_rev (cayleyShiftKernel f (εSeq m) _) (g₀ θ)]
      exact norm_sub_le_norm_sub_add_norm_sub _ (g₀ θ) _
    refine setIntegral_mono_on ((hn.add hm).mono'
      ((((hmeas_int (εSeq n) (hεSeq_pos n)).1).sub
        ((hmeas_int (εSeq m) (hεSeq_pos m)).1)).norm.congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun (θ : ℝ) _ ↦ by
          dsimp only [Pi.sub_apply]; rw [circleChar_div_two_pi]))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun (θ : ℝ) _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), circleChar_div_two_pi]; exact htri θ))
      (hn.add hm) measurableSet_Ioo fun (θ : ℝ) _ ↦ by
        rw [circleChar_div_two_pi]; exact htri θ
  have hWSeq_cauchy : CauchySeq WSeq := by
    rw [Metric.cauchySeq_iff]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun n : ℕ ↦
        (2 * Real.pi)⁻¹ * (2 * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖diffK n θ‖)) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds (x := (2 : ℝ))).mul hIoo_tend))) δ hδ
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]; have hNn := hN n hn; have hNm := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn hNm
    exact (hWSeq_norm_le n m).trans_lt (by linarith)
  obtain ⟨F, hF_tend⟩ := cauchySeq_tendsto_of_complete hWSeq_cauchy
  refine ⟨F, fun z hz ↦ ?_, ?_⟩
  · have h1 : ContinuousAt (fun x : ℝ ↦ (((1 : ℂ) + (x : ℂ) + z)⁻¹) ^ 2) 0 :=
      ((((continuousAt_const.add Complex.continuous_ofReal.continuousAt).add
        (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ z) 0)).inv₀
        (by simpa using Complex.one_add_ne_zero_of_mem_ball hz)).pow 2)
    have h2 : ContinuousAt (fun x : ℝ ↦ f ((x : ℂ) + Complex.rightHalfPlaneCayley 0 1 z)) 0 :=
      (hf.1.continuousOn.continuousAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simpa using Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hz))).comp
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
    have hprod := (h1.mul h2).tendsto.comp (hεSeq_tend.mono_right nhdsWithin_le_nhds)
    simp only [Pi.mul_apply, Complex.ofReal_zero, add_zero, zero_add] at hprod
    exact tendsto_nhds_unique
      (((Complex.DiskHardySpace.evalCLM 1 z hz).continuous.tendsto F).comp hF_tend)
      (hprod.congr fun n ↦ (cayleyShiftDiskHardy_apply hf_in (hεSeq_pos n) hz).symm)
  · obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
      (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
      (((Complex.DiskHardySpace.boundaryLp 1).continuous.tendsto F).comp
        hF_tend)).exists_seq_tendsto_ae
    have hae_eval : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
        Tendsto (fun k ↦ cayleyShiftKernel f (εSeq (ns k)) (Complex.exp ((θ : ℂ) * Complex.I)))
          atTop (𝓝 ((@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ F : AddCircle (1 : ℝ) → ℂ)
            ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))) := by
      have hall_bad : PolydiscHardyCore.unitCircleMeasure
          ({ψ : AddCircle (1 : ℝ) | ¬ Tendsto (fun k ↦
            (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ (WSeq (ns k)) :
              AddCircle (1 : ℝ) → ℂ) ψ) atTop
            (𝓝 ((@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ F : AddCircle (1 : ℝ) → ℂ) ψ))} ∪
          ⋃ k : ℕ, {ψ : AddCircle (1 : ℝ) |
            (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ (WSeq (ns k)) :
              AddCircle (1 : ℝ) → ℂ) ψ ≠
              cayleyShiftKernel f (εSeq (ns k)) (PolydiscHardyCore.circleChar ψ)}) = 0 := by
        rw [measure_union_null_iff]
        exact ⟨hns_ae, measure_iUnion_null fun k ↦
          cayleyShiftDiskHardy_boundaryLp_ae hf_in (hεSeq_pos (ns k))⟩
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      refine measure_mono_null (fun (θ : ℝ) hθ ↦ ?_) (measure_preimage_div_two_pi_eq_zero hall_bad)
      simp only [mem_inter_iff, mem_ofPred_eq] at hθ ⊢
      refine ⟨hθ.2, ?_⟩
      by_contra hnot
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists,
        Classical.not_not] at hnot
      exact hθ.1 (hnot.1.congr fun k ↦ by rw [hnot.2 k, circleChar_div_two_pi])
    have hl1_sub : TendstoInMeasure (volume.restrict (Set.Ioo (-Real.pi) Real.pi))
        (fun k (θ : ℝ) ↦ cayleyShiftKernel f (εSeq (ns k)) (Complex.exp ((θ : ℂ) * Complex.I)))
        atTop g₀ := by
      refine tendstoInMeasure_of_tendsto_eLpNorm_one ?_
      have h0 : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal (∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖diffK (ns k) θ‖)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp (hIoo_tend.comp hns_mono.tendsto_atTop)
      refine h0.congr fun k ↦ ?_
      obtain ⟨hm1, hm2, hm3⟩ := hmeas_int (εSeq (ns k)) (hεSeq_pos (ns k))
      rw [ofReal_integral_eq_lintegral_ofReal hm3
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ norm_nonneg _),
        ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm (hm1.sub hm2)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      dsimp only [Pi.sub_apply, g₀]; rw [ofReal_norm]
    exact tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_ae (fun k ↦ (hmeas_int (εSeq (ns k)) (hεSeq_pos (ns k))).1)
        hae_eval) hl1_sub

private lemma ext_diskHardyOne_of_eqOn_ball {F₁ F₂ : Complex.DiskHardySpace 1}
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, F₁ z = F₂ z) : F₁ = F₂ := by
  have : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  refine sub_eq_zero.mp (norm_le_zero_iff.mp
    (Complex.DiskHardySpace.norm_le_of_forall_apply_le (F₁ - F₂) le_rfl fun z hz ↦ ?_))
  rw [Complex.DiskHardySpace.sub_apply, heq z hz, sub_self, norm_zero]

/-- If `(f, f₀)` satisfies `IsRightHalfPlaneHardyOne`, then the canonical trace
`hf.inRightHalfPlaneHardyOne.boundaryTrace` agrees with `f₀` almost everywhere on `ℝ`. -/
theorem IsRightHalfPlaneHardyOne.boundaryTrace_ae_eq {f : ℂ → ℂ} {f₀ : ℝ → ℂ}
    (hf : IsRightHalfPlaneHardyOne f f₀) :
    hf.inRightHalfPlaneHardyOne.boundaryTrace =ᵐ[volume] f₀ := by
  let hf_in := hf.inRightHalfPlaneHardyOne
  obtain ⟨F, hF_val, hF_tr⟩ := hf.exists_diskHardyOne_pullback
  have hF_eq : F = hf_in.diskHardyOnePullback :=
    ext_diskHardyOne_of_eqOn_ball fun z hz ↦
      (hF_val z hz).trans (hf_in.diskHardyOnePullback_apply_of_mem hz).symm
  rw [hF_eq] at hF_tr
  have htr_meas : Measurable hf_in.boundaryTrace := by
    rw [hf_in.boundaryTrace_def]
    refine (Continuous.measurable (by fun_prop)).mul
      ((Lp.stronglyMeasurable _).measurable.comp (Continuous.measurable ?_))
    exact QuotientAddGroup.continuous_mk.comp
      ((continuous_const.mul Real.continuous_arctan).div_const _)
  let φ : ℝ → ℝ := fun y ↦
    Real.poissonKernelRight 1 y * min ‖hf_in.boundaryTrace y - f₀ y‖ 1
  have hφ_nn : ∀ y : ℝ, 0 ≤ φ y := fun y ↦
    mul_nonneg (Real.poissonKernelRight_nonneg zero_le_one y) (by positivity)
  have hφ_int : Integrable φ volume := by
    refine (Real.integrable_poissonKernelRight zero_lt_one).mono' ?_
      (Eventually.of_forall fun y ↦ ?_)
    · exact (Real.continuous_poissonKernelRight one_ne_zero).aestronglyMeasurable.mul
        ((continuous_id.min continuous_const).comp_aestronglyMeasurable
          (htr_meas.aestronglyMeasurable.sub hf.2.1.aestronglyMeasurable).norm)
    · rw [Real.norm_of_nonneg (hφ_nn y)]
      exact mul_le_of_le_one_right (Real.poissonKernelRight_nonneg zero_le_one y)
        (min_le_right _ _)
  have hφ_int0 : ∫ y : ℝ, φ y = 0 := by
    rw [← integral_Ioo_inv_poissonKernelRight_mul (φ := φ)]
    have hae_zero : (fun θ : ℝ ↦
        (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ * φ (-Real.tan (θ / 2)))
        =ᶠ[ae (volume.restrict (Set.Ioo (-Real.pi) Real.pi))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hF_tr] with θ hθ htr
      have h1 : hf_in.boundaryTrace (-Real.tan (θ / 2)) = f₀ (-Real.tan (θ / 2)) := by
        rw [hf_in.boundaryTrace_neg_tan_half hθ.1 hθ.2, htr, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ.1 hθ.2).1,
          one_pow, one_mul]
      dsimp only [φ, Pi.zero_apply]
      rw [h1, sub_self, norm_zero, min_eq_left zero_le_one, mul_zero, mul_zero]
    rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hae_zero)]
    simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hφ_nn) hφ_int).mp hφ_int0] with y hy
  have hmin0 : min ‖hf_in.boundaryTrace y - f₀ y‖ 1 = 0 :=
    (mul_eq_zero.mp hy).resolve_left (Real.poissonKernelRight_pos zero_lt_one y).ne'
  by_contra hne
  have hpos : 0 < min ‖hf_in.boundaryTrace y - f₀ y‖ 1 :=
    lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) zero_lt_one
  linarith

/-- Almost-everywhere boundary modulus equality on `ℝ` between `hf.boundaryTrace` and
`hg.boundaryTrace` transfers to `PolydiscHardyCore.unitCircleMeasure`-a.e. modulus equality of
`boundaryLp 1 hf.diskHardyOnePullback` and `boundaryLp 1 hg.diskHardyOnePullback`. -/
theorem ae_norm_boundaryLp_diskHardyOnePullback_eq {f g : ℂ → ℂ}
    (hf : InRightHalfPlaneHardyOne f) (hg : InRightHalfPlaneHardyOne g)
    (hbdry : ∀ᵐ y : ℝ, ‖hf.boundaryTrace y‖ = ‖hg.boundaryTrace y‖) :
    ∀ᵐ ψ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.diskHardyOnePullback :
          AddCircle (1 : ℝ) → ℂ) ψ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hg.diskHardyOnePullback :
          AddCircle (1 : ℝ) → ℂ) ψ‖ := by
  have hae_tan : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      ‖hf.boundaryTrace (-Real.tan (θ / 2))‖ = ‖hg.boundaryTrace (-Real.tan (θ / 2))‖ := by
    let φ : ℝ → ℝ := fun t ↦
      if ‖hf.boundaryTrace t‖ = ‖hg.boundaryTrace t‖ then 0 else Real.exp (-t ^ 2)
    have hφ_ae0 : φ =ᵐ[volume] 0 := by
      filter_upwards [hbdry] with t ht; dsimp only [φ, Pi.zero_apply]; exact ite_eq_left ht
    have hφ_int : Integrable φ volume := (integrable_zero ℝ ℝ volume).congr hφ_ae0.symm
    have hφ_int0 : ∫ t : ℝ, φ t = 0 :=
      (integral_congr_ae hφ_ae0).trans (MeasureTheory.integral_zero ℝ ℝ)
    have hIoo_int0 : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (Real.poissonKernelRight 1 (-Real.tan (θ / 2)))⁻¹ * φ (-Real.tan (θ / 2)) = 0 := by
      have h1 := integral_Ioo_inv_poissonKernelRight_mul (φ := φ)
      rw [hφ_int0] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦
        mul_nonneg (inv_nonneg.mpr (Real.poissonKernelRight_nonneg zero_le_one _))
          (by dsimp only [φ]; split_ifs <;> positivity))
      (integrableOn_inv_poissonKernelRight_mul_of_integrable hφ_int)).mp hIoo_int0
    filter_upwards [hae0] with θ hθ
    have hφ0 : φ (-Real.tan (θ / 2)) = 0 :=
      (mul_eq_zero.mp hθ).resolve_left
        (inv_ne_zero (Real.poissonKernelRight_pos zero_lt_one _).ne')
    dsimp only [φ] at hφ0
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hφ0
    exact (Real.exp_pos _).ne' hφ0
  have hIoo : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.diskHardyOnePullback :
          AddCircle (1 : ℝ) → ℂ) (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hg.diskHardyOnePullback :
          AddCircle (1 : ℝ) → ℂ) (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_tan] with θ hθ htan
    rw [hf.boundaryTrace_neg_tan_half hθ.1 hθ.2, hg.boundaryTrace_neg_tan_half hθ.1 hθ.2,
      norm_mul, norm_mul] at htan
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (pow_ne_zero 2
      (Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ.1 hθ.2).1)) htan
  let φ₁ : AddCircle (1 : ℝ) → ℂ :=
    @Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.diskHardyOnePullback
  let φ₂ : AddCircle (1 : ℝ) → ℂ :=
    @Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hg.diskHardyOnePullback
  let B : Set (AddCircle (1 : ℝ)) := {ψ | ‖φ₁ ψ‖ ≠ ‖φ₂ ψ‖}
  have hBm : MeasurableSet B :=
    (measurableSet_eq_fun (measurable_norm.comp (Lp.stronglyMeasurable _).measurable)
      (measurable_norm.comp (Lp.stronglyMeasurable _).measurable)).compl
  change PolydiscHardyCore.unitCircleMeasure B = 0
  have h0 : ∫ ψ, B.indicator (fun _ ↦ (1 : ℝ)) ψ ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
    rw [integral_addCircle_eq_Ioo_neg_pi_pi (B.indicator (fun _ ↦ (1 : ℝ)))]
    have hae_zero : (fun θ : ℝ ↦
        B.indicator (fun _ ↦ (1 : ℝ)) (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))))
        =ᶠ[ae (volume.restrict (Set.Ioo (-Real.pi) Real.pi))] 0 := by
      filter_upwards [hIoo] with θ hθ; simp [B, φ₁, φ₂, hθ]
    rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hae_zero)]
    simp
  rw [integral_indicator hBm, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
    ENNReal.toReal_eq_zero_iff] at h0
  exact h0.resolve_right (measure_ne_top _ _)

end RightHalfPlaneHardyOne

end Papers.arxiv_2403_16255
