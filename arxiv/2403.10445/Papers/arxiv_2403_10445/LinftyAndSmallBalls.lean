module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, A. Caldera, "Boundedness
   properties of modified averaging operators and geometrically doubling metric spaces",
   arXiv:2403.10445, https://arxiv.org/abs/2403.10445. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.ScaleLoci
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Papers.arxiv_2403_10445.GeometricallyDoubling

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Small Balls Example, $L^\infty$ Boundedness Criterion, and Almost-Everywhere Doubling

Formalization of Section 4 (`Example \ref{smallballs}` through `Corollary \ref{doub}`) of J. M.
Aldaz and A. Caldera, "Boundedness properties of modified averaging operators and geometrically
doubling metric spaces" (`arXiv:2403.10445`) under standard Lean axioms.

## Main declarations

1. **$L^\infty$ criterion & operator norm (`Theorem \ref{prop2}`)**: `ballMeasureRatio`,
   `measurable_ballMeasureRatio`, `linfty_bound_iff_ballMeasureRatio_essSup_le`,
   `linfty_bounded_iff_ballMeasureRatio_essSup_lt_top`, `modifiedAverageTopCLM`,
   `modifiedAverageTopCLM_apply`, `opNorm_modifiedAverageTopCLM_eq`.
2. **Small-balls example (`Example \ref{smallballs}`)**: `smallBallsSet`, `SmallBallsSpace`,
   `isGeometricallyDoubling_smallBallsSpace`, `smallBallsMeasure`, `smallBallsTestFn`,
   `smallBalls_bounded_L1`, `smallBalls_unbounded_Linfty`, `smallBalls_unbounded_Lp`,
   `smallBalls_bounded_of_half_le`.
3. **Doubling & doubling a.e.**: `IsDoublingMeasure`, `IsDoublingMeasureAE`,
   `isDoublingMeasureAE_iff_comap`, `isDoublingMeasureAE_dirac`, `not_isDoublingMeasure_dirac`,
   `xAxisMeasure`, `isDoublingMeasureAE_xAxisMeasure`, `not_isDoublingMeasure_xAxisMeasure`.
4. **Repaired `Corollary \ref{doub}` & erratum counterexample**: `corollary_doub_repaired`,
   `corollary_doub_repaired_exists`, `expDiracMeasure`, `expDiracMeasure_linfty_bounded`,
   `not_isDoublingMeasureAE_expDiracMeasure`, `erratum_corollary_doub_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2403.10445`, lines 511–570):
  `Example \ref{smallballs}` (L511–527), `Theorem \ref{prop2}` (L533–554), doubling and doubling
  almost everywhere (L557–565), and `Corollary \ref{doub}` (L567–570).

## Formalization Notes

- `main.tex` (`arXiv:2403.10445`, `Corollary \ref{doub}`, lines
  567–570) asserts that `A_{t, r, μ}` is bounded on `L^∞(μ)` for all `r > 0` and `t > 1` iff `μ`
  is doubling a.e., omitting uniformity of the `L^∞` bound in `r > 0`. On `ℝ`,
  `expDiracMeasure := ∑_{n ≥ 0} 2^{(n+1)^2} δ_{3^{n+1}}` is `τ`-additive and finite on bounded
  sets with `A_{t, r, expDiracMeasure}` bounded on `L^∞` for each `t > 1`, `r > 0`
  (`expDiracMeasure_linfty_bounded`), yet is not doubling a.e.
  (`not_isDoublingMeasureAE_expDiracMeasure`). Requiring uniformity over `r > 0` gives the
  repaired equivalences `corollary_doub_repaired` and `corollary_doub_repaired_exists`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_10445

/-! ### 1. $L^\infty$ Boundedness Criterion and Operator Norm (`Theorem \ref{prop2}`) -/

section LInftyCharacterization

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Ratio `x ↦ μ (ballOfKind k x (t * r)) / μ (ballOfKind k x r)`. -/
noncomputable def ballMeasureRatio (k : BallKind) (μ : Measure X) (t r : ℝ) (x : X) : ℝ≥0∞ :=
  μ (ballOfKind k x (t * r)) / μ (ballOfKind k x r)

/-- Definitional unfolding of `ballMeasureRatio`. -/
theorem ballMeasureRatio_def (k : BallKind) (μ : Measure X) (t r : ℝ) (x : X) :
    ballMeasureRatio k μ t r x = μ (ballOfKind k x (t * r)) / μ (ballOfKind k x r) := rfl

/-- Borel measurability of `ballMeasureRatio k μ t r`. -/
theorem measurable_ballMeasureRatio (k : BallKind) [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnBounded μ] (t r : ℝ) : Measurable (ballMeasureRatio k μ t r) := by
  change Measurable fun x : X ↦ μ (ballOfKind k x (t * r)) * (μ (ballOfKind k x r))⁻¹
  exact (measurable_measure_ballOfKind k μ (t * r)).mul (measurable_measure_ballOfKind k μ r).inv

private lemma integrableOn_ball_of_memLp (k : BallKind) (μ : Measure X)
    [IsFiniteMeasureOnBounded μ] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : X → ℝ} (hf : MemLp f p μ)
    (x : X) (s : ℝ) : IntegrableOn f (ballOfKind k x s) μ := by
  have : IsFiniteMeasure (μ.restrict (ballOfKind k x s)) :=
    isFiniteMeasure_restrict.mpr (measure_ballOfKind_ne_top k μ x s)
  exact (hf.restrict (ballOfKind k x s)).integrable hp

private lemma aestronglyMeasurable_modifiedAverage_of_memLp_top [OpensMeasurableSpace X]
    (k : BallKind) (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t r : ℝ)
    (f : Lp ℝ ∞ μ) : AEStronglyMeasurable (modifiedAverage k μ t r f) μ := by
  by_cases hne : μ.support.Nonempty
  · obtain ⟨c, hcov⟩ := exists_countable_cover_support_closedBall μ hne
    let U : ℕ → Set X := fun n ↦ Metric.closedBall (c n : X) 1
    have hU_meas : MeasurableSet (⋃ n : ℕ, U n) :=
      MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet
    have hμ_eq : μ.restrict (⋃ n : ℕ, U n) = μ := by
      have hcomp := Measure.restrict_add_restrict_compl (μ := μ) hU_meas
      rwa [Measure.restrict_eq_zero.mpr (measure_mono_null (compl_subset_compl.mpr hcov)
        (IsTauAdditive.measure_compl_support μ)), add_zero] at hcomp
    have hrest : AEStronglyMeasurable (modifiedAverage k μ t r f) (μ.restrict (⋃ n : ℕ, U n)) := by
      rw [aestronglyMeasurable_iUnion_iff]; intro n
      have hfn_int : Integrable ((Metric.closedBall (c n : X) (max (t * r) 0 + 1)).indicator
          (⇑f)) μ := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_ball_of_memLp .closedBall μ le_top (Lp.memLp f) (c n : X) _)
      refine ((aestronglyMeasurable_modifiedAverage k μ t r hfn_int).mono_measure
        Measure.restrict_le_self).congr ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hxU
      by_cases hxs : x ∈ μ.support
      · simp only [modifiedAverage_of_mem_support _ _ _ _ _ hxs]; congr 1
        refine setIntegral_congr_fun (measurableSet_ballOfKind k x (t * r)) fun y hy ↦ ?_
        have hxy : dist y x ≤ max (t * r) 0 := by
          cases k <;> simp only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
            Metric.mem_closedBall] at hy
          exacts [hy.le.trans (le_max_left _ _), hy.trans (le_max_left _ _)]
        exact Set.indicator_of_mem (Metric.mem_closedBall.mpr ((dist_triangle y x (c n : X)).trans
          (add_le_add hxy (Metric.mem_closedBall.mp hxU)))) (⇑f)
      · simp [hxs]
    rwa [hμ_eq] at hrest
  · rw [not_nonempty_iff_eq_empty] at hne
    have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact measure_mono_null (fun x _ ↦ by simp [hne]) (IsTauAdditive.measure_compl_support μ)
    simpa only [← hμ0] using aestronglyMeasurable_zero_measure (modifiedAverage k μ t r f)

private lemma modifiedAverage_const_one_enorm_of_mem_support (k : BallKind) (μ : Measure X)
    [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ} (hr : 0 < r) {x : X} (hx : x ∈ μ.support) :
    ‖modifiedAverage k μ t r (fun _ ↦ 1) x‖ₑ = ballMeasureRatio k μ t r x := by
  rw [modifiedAverage_const_one_of_mem_support k μ t r hx, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg), measureReal_def,
    measureReal_def, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos
      (measure_ballOfKind_pos k μ hx hr).ne' (measure_ballOfKind_ne_top k μ x r)),
    ENNReal.ofReal_toReal (measure_ballOfKind_ne_top k μ x (t * r)),
    ENNReal.ofReal_toReal (measure_ballOfKind_ne_top k μ x r)]; rfl

private lemma memLp_and_eLpNorm_top_modifiedAverage_le [OpensMeasurableSpace X] (k : BallKind)
    (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ} (hr : 0 < r)
    {C : ℝ≥0} (hC : eLpNormEssSup (ballMeasureRatio k μ t r) μ ≤ C) (f : Lp ℝ ∞ μ) :
    MemLp (modifiedAverage k μ t r f) ∞ μ ∧
      eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ C * eLpNorm f ∞ μ := by
  have hm := aestronglyMeasurable_modifiedAverage_of_memLp_top k μ t r f
  have hae : ∀ᵐ x ∂μ, ‖modifiedAverage k μ t r f x‖ₑ ≤ (C : ℝ≥0∞) * eLpNorm f ∞ μ := by
    filter_upwards [mem_ae_iff.mpr (IsTauAdditive.measure_compl_support μ),
      ae_le_eLpNormEssSup (f := ballMeasureRatio k μ t r) (μ := μ)] with x hx hxratio
    rw [eNorm_eq_self] at hxratio; have hxC : ballMeasureRatio k μ t r x ≤ C := hxratio.trans hC
    have hf_int := integrableOn_ball_of_memLp k μ le_top (Lp.memLp f) x (t * r)
    have habs : |∫ y in ballOfKind k x (t * r), f y ∂μ| ≤ μ.real (ballOfKind k x (t * r)) * ‖f‖ :=
      calc |∫ y in ballOfKind k x (t * r), f y ∂μ|
        _ ≤ ∫ y in ballOfKind k x (t * r), |f y| ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (⇑f)
        _ ≤ ∫ _y in ballOfKind k x (t * r), ‖f‖ ∂μ := setIntegral_mono_ae_restrict hf_int.norm
            (integrableOn_const (measure_ballOfKind_ne_top k μ x (t * r)))
            (ae_restrict_of_ae (Lp.ae_norm_le_norm_top f |>.mono fun y hy ↦ by
              simpa only [Real.norm_eq_abs] using hy))
        _ = μ.real (ballOfKind k x (t * r)) * ‖f‖ := by rw [setIntegral_const, smul_eq_mul]
    have hratio_eq : ENNReal.ofReal (μ.real (ballOfKind k x (t * r)) / μ.real (ballOfKind k x r)) =
        ballMeasureRatio k μ t r x := by
      rw [← modifiedAverage_const_one_enorm_of_mem_support k μ t hr hx,
        modifiedAverage_const_one_of_mem_support k μ t r hx, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
    calc ‖modifiedAverage k μ t r f x‖ₑ
      _ = ENNReal.ofReal ((μ.real (ballOfKind k x r))⁻¹ *
            |∫ y in ballOfKind k x (t * r), f y ∂μ|) := by
          rw [modifiedAverage_of_mem_support _ _ _ _ _ hx, Real.eNorm_eq_ofReal_abs, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
      _ ≤ ENNReal.ofReal ((μ.real (ballOfKind k x (t * r)) / μ.real (ballOfKind k x r)) * ‖f‖) :=
          ENNReal.ofReal_le_ofReal (by
            rw [inv_mul_eq_div, div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right habs measureReal_nonneg)
      _ = ballMeasureRatio k μ t r x * eLpNorm f ∞ μ := by
          rw [ENNReal.ofReal_mul (div_nonneg measureReal_nonneg measureReal_nonneg), hratio_eq,
            Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
      _ ≤ (C : ℝ≥0∞) * eLpNorm f ∞ μ := by gcongr
  have hnorm : eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ (C : ℝ≥0∞) * eLpNorm f ∞ μ := by
    rw [eLpNorm_exponent_top hm]; exact eLpNormEssSup_le_of_ae_eNorm_bound hae
  exact ⟨hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f)), hnorm⟩

private lemma essSup_ballMeasureRatio_le_of_linfty_bound (k : BallKind)
    (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t : ℝ) {r : ℝ} (hr : 0 < r)
    {C : ℝ≥0}
    (hbound : ∀ f : Lp ℝ ∞ μ, eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ C * eLpNorm f ∞ μ) :
    eLpNormEssSup (ballMeasureRatio k μ t r) μ ≤ C := by
  by_cases hμ0 : μ = 0; · subst hμ0; simp [eLpNormEssSup_measure_zero]
  have hf₀_mem : MemLp (fun _ : X ↦ (1 : ℝ)) ∞ μ := memLp_top_const (1 : ℝ)
  let f : Lp ℝ ∞ μ := hf₀_mem.toLp (fun _ ↦ 1)
  have hf_eq : (f : X → ℝ) =ᵐ[μ] fun _ ↦ 1 := hf₀_mem.coeFn_toLp
  have hA_ae : (fun x ↦ ‖modifiedAverage k μ t r f x‖ₑ) =ᵐ[μ] ballMeasureRatio k μ t r := by
    filter_upwards [mem_ae_iff.mpr (IsTauAdditive.measure_compl_support μ)] with x hx
    rw [modifiedAverage_congr_ae k μ t r hf_eq x,
      modifiedAverage_const_one_enorm_of_mem_support k μ t hr hx]
  have h_ess : eLpNormEssSup (ballMeasureRatio k μ t r) μ =
      eLpNormEssSup (modifiedAverage k μ t r f) μ := le_antisymm
    (eLpNormEssSup_le_of_ae_eNorm_bound (by
      filter_upwards [hA_ae, ae_le_eLpNormEssSup (f := modifiedAverage k μ t r f) (μ := μ)]
        with x hx hle; rwa [eNorm_eq_self, ← hx]))
    (eLpNormEssSup_le_of_ae_eNorm_bound (by
      filter_upwards [hA_ae, ae_le_eLpNormEssSup (f := ballMeasureRatio k μ t r) (μ := μ)]
        with x hx hle; rw [eNorm_eq_self] at hle; rwa [hx]))
  calc eLpNormEssSup (ballMeasureRatio k μ t r) μ
    _ = eLpNormEssSup (modifiedAverage k μ t r f) μ := h_ess
    _ ≤ eLpNorm (modifiedAverage k μ t r f) ∞ μ := eLpNormEssSup_le_eLpNorm_top
    _ ≤ C * eLpNorm f ∞ μ := hbound f
    _ = C := by rw [eLpNorm_congr_ae hf_eq, eLpNorm_const (1 : ℝ) ENNReal.top_ne_zero hμ0]; simp

/-- Exact constant equivalence for `L^∞` boundedness of `modifiedAverage`. -/
theorem linfty_bound_iff_ballMeasureRatio_essSup_le [OpensMeasurableSpace X] (k : BallKind)
    (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] {t r : ℝ}
    (hr : 0 < r) (C : ℝ≥0) :
    (∀ f : Lp ℝ ∞ μ,
      MemLp (modifiedAverage k μ t r f) ∞ μ ∧
        eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ C * eLpNorm f ∞ μ) ↔
      eLpNormEssSup (ballMeasureRatio k μ t r) μ ≤ C :=
  ⟨fun h ↦ essSup_ballMeasureRatio_le_of_linfty_bound k μ t hr fun f ↦ (h f).2,
   fun hC f ↦ memLp_and_eLpNorm_top_modifiedAverage_le k μ t hr hC f⟩

/-- `L^∞` boundedness characterization for `modifiedAverage` in terms of `ballMeasureRatio`. -/
theorem linfty_bounded_iff_ballMeasureRatio_essSup_lt_top [OpensMeasurableSpace X] (k : BallKind)
    (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] {t r : ℝ}
    (hr : 0 < r) :
    (∃ C : ℝ≥0, ∀ f : Lp ℝ ∞ μ,
      MemLp (modifiedAverage k μ t r f) ∞ μ ∧
        eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ C * eLpNorm f ∞ μ) ↔
      eLpNormEssSup (ballMeasureRatio k μ t r) μ < ⊤ :=
  ⟨fun ⟨C, hC⟩ ↦ ((linfty_bound_iff_ballMeasureRatio_essSup_le k μ hr C).mp hC).trans_lt
      ENNReal.coe_lt_top,
   fun hball ↦ ⟨(eLpNormEssSup (ballMeasureRatio k μ t r) μ).toNNReal,
      (linfty_bound_iff_ballMeasureRatio_essSup_le k μ hr _).mpr
        (ENNReal.coe_toNNReal hball.ne).ge⟩⟩

/-- Modified averaging operator as a continuous linear map `Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ`. -/
noncomputable def modifiedAverageTopCLM [OpensMeasurableSpace X] (k : BallKind) (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t r : ℝ) (hr : 0 < r)
    (hball : eLpNormEssSup (ballMeasureRatio k μ t r) μ < ⊤) :
    Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ :=
  let C : ℝ≥0 := (eLpNormEssSup (ballMeasureRatio k μ t r) μ).toNNReal
  let hmem := (linfty_bound_iff_ballMeasureRatio_essSup_le k μ hr C).mpr
    (ENNReal.coe_toNNReal hball.ne).ge
  let T : Lp ℝ ∞ μ →ₗ[ℝ] Lp ℝ ∞ μ :=
    { toFun := fun f ↦ (hmem f).1.toLp (modifiedAverage k μ t r f)
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [(hmem (f + g)).1.coeFn_toLp, (hmem f).1.coeFn_toLp, (hmem g).1.coeFn_toLp,
          Lp.coeFn_add ((hmem f).1.toLp _) ((hmem g).1.toLp _)] with x hx1 hx2 hx3 hxadd
        rw [hx1, hxadd, Pi.add_apply, hx2, hx3,
          modifiedAverage_congr_ae k μ t r (Lp.coeFn_add f g) x]
        have : IsFiniteMeasure (μ.restrict (ballOfKind k x (t * r))) :=
          isFiniteMeasure_restrict.mpr (measure_ballOfKind_ne_top k μ x (t * r))
        exact modifiedAverage_add k μ t r ((Lp.memLp f).restrict _ |>.integrable le_top)
          ((Lp.memLp g).restrict _ |>.integrable le_top))
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [(hmem (c • f)).1.coeFn_toLp, (hmem f).1.coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).1.toLp _)] with x hx1 hx2 hxsmul
        rw [RingHom.id_apply, hx1, hxsmul, Pi.smul_apply, hx2,
          modifiedAverage_congr_ae k μ t r (Lp.coeFn_smul c f) x]
        exact modifiedAverage_smul k μ t r c f x) }
  T.mkContinuous (C : ℝ) fun f ↦ by
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp, Lp.norm_def]
    calc (eLpNorm (modifiedAverage k μ t r f) ∞ μ).toReal
      _ ≤ ((C : ℝ≥0∞) * eLpNorm f ∞ μ).toReal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.coe_lt_top.ne (Lp.eLpNorm_ne_top f)) (hmem f).2
      _ = (C : ℝ) * (eLpNorm f ∞ μ).toReal := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Almost-everywhere representative of `modifiedAverageTopCLM`. -/
theorem modifiedAverageTopCLM_apply [OpensMeasurableSpace X] (k : BallKind) (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t r : ℝ) (hr : 0 < r)
    (hball : eLpNormEssSup (ballMeasureRatio k μ t r) μ < ⊤) (f : Lp ℝ ∞ μ) :
    (modifiedAverageTopCLM k μ t r hr hball f : X → ℝ) =ᵐ[μ] modifiedAverage k μ t r f :=
  ((linfty_bound_iff_ballMeasureRatio_essSup_le k μ hr _).mpr
    (ENNReal.coe_toNNReal hball.ne).ge f).1.coeFn_toLp

/-- Exact `L^∞` operator norm identity `‖A_{t, r, μ}‖_{L^∞ → L^∞} = ‖μ(B(·, tr))/μ(B(·, r))‖_{L^∞}`.
-/
theorem opNorm_modifiedAverageTopCLM_eq [OpensMeasurableSpace X] (k : BallKind) (μ : Measure X)
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (t r : ℝ) (hr : 0 < r)
    (hball : eLpNormEssSup (ballMeasureRatio k μ t r) μ < ⊤) :
    ‖modifiedAverageTopCLM k μ t r hr hball‖ =
      (eLpNormEssSup (ballMeasureRatio k μ t r) μ).toReal := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦ ?_) ?_
  · let C : ℝ≥0 := (eLpNormEssSup (ballMeasureRatio k μ t r) μ).toNNReal
    rw [Lp.norm_eq_lpNorm_of_ae_eq (modifiedAverageTopCLM_apply k μ t r hr hball f), Lp.norm_def,
      ← toReal_eLpNorm]
    calc (eLpNorm (modifiedAverage k μ t r f) ∞ μ).toReal
      _ ≤ ((C : ℝ≥0∞) * eLpNorm f ∞ μ).toReal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.coe_lt_top.ne (Lp.eLpNorm_ne_top f))
          (memLp_and_eLpNorm_top_modifiedAverage_le k μ t hr (ENNReal.coe_toNNReal hball.ne).ge f).2
      _ = (eLpNormEssSup (ballMeasureRatio k μ t r) μ).toReal * (eLpNorm f ∞ μ).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toNNReal hball.ne]
  · let M : ℝ≥0 := ‖modifiedAverageTopCLM k μ t r hr hball‖₊
    have hbound : ∀ f : Lp ℝ ∞ μ, eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ M * eLpNorm f ∞ μ := by
      intro f
      have hnorm : (eLpNorm (modifiedAverage k μ t r f) ∞ μ).toReal ≤
          (M : ℝ) * (eLpNorm f ∞ μ).toReal := by
        rw [toReal_eLpNorm, ← Lp.norm_eq_lpNorm_of_ae_eq
          (modifiedAverageTopCLM_apply k μ t r hr hball f), ← Lp.norm_def]
        exact (modifiedAverageTopCLM k μ t r hr hball).le_opNorm f
      have hf_mem := memLp_and_eLpNorm_top_modifiedAverage_le k μ t hr
        (ENNReal.coe_toNNReal hball.ne).ge f
      rw [← ENNReal.ofReal_toReal hf_mem.1.eLpNorm_ne_top,
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul M.coe_nonneg]; exact ENNReal.ofReal_le_ofReal hnorm
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (by
      simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using
        essSup_ballMeasureRatio_le_of_linfty_bound k μ t hr hbound)

end LInftyCharacterization

/-! ### 2. The Small-Balls Example (`Example \ref{smallballs}`) -/

section SmallBalls

private lemma euclid2_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma indicator_one_le {α : Type*} (s : Set α) (x : α) :
    s.indicator (1 : α → ℝ≥0∞) x ≤ 1 := by by_cases hx : x ∈ s <;> simp [hx]

private lemma isGeometricallyDoubling_euclideanSpace2 (k : BallKind) :
    IsGeometricallyDoubling k (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨49, by norm_num, fun x r hr ↦ ?_⟩; let I : Finset ℤ := Finset.Icc (-3 : ℤ) 3
  let gridPt : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ x + !₂[(p.1 : ℝ) * (r / 3), (p.2 : ℝ) * (r / 3)]
  have happrox : ∀ u : ℝ, |u| ≤ r → ∃ m ∈ I, |u - (m : ℝ) * (r / 3)| ≤ r / 6 := fun u hu ↦ by
    let m : ℤ := Int.floor (3 * u / r + 1 / 2)
    have ha : (-3 : ℝ) ≤ 3 * u / r + 1 / 2 ∧ 3 * u / r + 1 / 2 < 4 := by
      rw [abs_le] at hu; have h1 : -3 ≤ 3 * u / r := (le_div_iff₀ hr).mpr (by linarith)
      have h2 : 3 * u / r ≤ 3 := (div_le_iff₀ hr).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hm_mem : m ∈ I := Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by exact_mod_cast ha.1),
      Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast ha.2))⟩
    have hfl1 : (m : ℝ) ≤ 3 * u / r + 1 / 2 := Int.floor_le _
    have hfl2 : 3 * u / r + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff : |3 * u / r - (m : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨m, hm_mem, ?_⟩
    rw [show u - (m : ℝ) * (r / 3) = (3 * u / r - (m : ℝ)) * (r / 3) by field_simp [hr.ne'],
      abs_mul, abs_of_pos (by positivity : 0 < r / 3)]
    exact (mul_le_mul_of_nonneg_right hdiff (by positivity)).trans_eq (by ring)
  refine ⟨(I ×ˢ I).image gridPt, (Finset.card_image_le.trans (by simp [I])), fun y hy ↦ ?_⟩
  have hyx : dist y x ≤ r := by
    cases k <;> simp only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
      Metric.mem_closedBall] at hy; exacts [hy.le, hy]
  have hcsq : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 ≤ r ^ 2 := by
    rw [← euclid2_dist_sq]; exact (sq_le_sq₀ dist_nonneg hr.le).mpr hyx
  obtain ⟨m₀, hm₀I, hm₀⟩ := happrox (y 0 - x 0) ((sq_le_sq₀ (abs_nonneg _) hr.le).mp
    (by rw [sq_abs]; linarith [sq_nonneg (y 1 - x 1)]))
  obtain ⟨m₁, hm₁I, hm₁⟩ := happrox (y 1 - x 1) ((sq_le_sq₀ (abs_nonneg _) hr.le).mp
    (by rw [sq_abs]; linarith [sq_nonneg (y 0 - x 0)]))
  refine mem_iUnion₂.mpr ⟨gridPt (m₀, m₁),
    Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hm₀I, hm₁I⟩), ?_⟩
  have hsq0 : (y 0 - gridPt (m₀, m₁) 0) ^ 2 ≤ (r / 6) ^ 2 := by
    rw [show y 0 - gridPt (m₀, m₁) 0 = (y 0 - x 0) - (m₀ : ℝ) * (r / 3) by simp [gridPt]; ring,
      ← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hm₀
  have hsq1 : (y 1 - gridPt (m₀, m₁) 1) ^ 2 ≤ (r / 6) ^ 2 := by
    rw [show y 1 - gridPt (m₀, m₁) 1 = (y 1 - x 1) - (m₁ : ℝ) * (r / 3) by simp [gridPt]; ring,
      ← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hm₁
  exact ball_subset_ballOfKind k _ _ (Metric.mem_ball.mpr
    ((sq_lt_sq₀ dist_nonneg (by positivity)).mp
      (by rw [euclid2_dist_sq]; have := sq_pos_of_pos hr; linarith)))

/-- Underlying set `{0, 1/2} × ℕ_{>0}` in `EuclideanSpace ℝ (Fin 2)` for the small-balls example. -/
def smallBallsSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 = 0 ∨ p 0 = 1 / 2) ∧ ∃ n : ℕ, 0 < n ∧ p 1 = (n : ℝ)}

/-- Definitional unfolding of `smallBallsSet`. -/
theorem smallBallsSet_def :
    smallBallsSet =
      {p : EuclideanSpace ℝ (Fin 2) | (p 0 = 0 ∨ p 0 = 1 / 2) ∧ ∃ n : ℕ, 0 < n ∧ p 1 = (n : ℝ)} :=
  rfl

/-- Subtype metric space `{0, 1/2} × ℕ_{>0}` inside `EuclideanSpace ℝ (Fin 2)`. -/
abbrev SmallBallsSpace : Type := ↥smallBallsSet

/-- `SmallBallsSpace` is geometrically doubling as a subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isGeometricallyDoubling_smallBallsSpace (k : BallKind) :
    IsGeometricallyDoubling k SmallBallsSpace :=
  isGeometricallyDoubling_subtype k (isGeometricallyDoubling_euclideanSpace2 k) smallBallsSet

/-- Point `(0, n)` in `SmallBallsSpace` for `n : ℕ+`. -/
noncomputable def ptZero (n : ℕ+) : SmallBallsSpace :=
  ⟨!₂[0, (n : ℝ)], ⟨Or.inl (by simp), n, n.pos, by simp⟩⟩

/-- Point `(1/2, n)` in `SmallBallsSpace` for `n : ℕ+`. -/
noncomputable def ptHalf (n : ℕ+) : SmallBallsSpace :=
  ⟨!₂[1 / 2, (n : ℝ)], ⟨Or.inr (by simp), n, n.pos, by simp⟩⟩

/-- Indexed point of `SmallBallsSpace` matching `Bool × ℕ+`. -/
noncomputable def smallBallsPt (b : Bool) (n : ℕ+) : SmallBallsSpace := cond b (ptHalf n) (ptZero n)

@[simp] private lemma smallBallsPt_fst (b : Bool) (n : ℕ+) :
    (smallBallsPt b n : EuclideanSpace ℝ (Fin 2)) 0 = if b then 1 / 2 else 0 := by
  cases b <;> simp [smallBallsPt, ptZero, ptHalf]

@[simp] private lemma smallBallsPt_snd (b : Bool) (n : ℕ+) :
    (smallBallsPt b n : EuclideanSpace ℝ (Fin 2)) 1 = (n : ℝ) := by
  cases b <;> simp [smallBallsPt, ptZero, ptHalf]

private lemma smallBallsPt_injective :
    Function.Injective (fun p : Bool × ℕ+ ↦ smallBallsPt p.1 p.2) := by
  rintro ⟨b₁, n₁⟩ ⟨b₂, n₂⟩ h
  have h0 := congrArg (fun x : SmallBallsSpace ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) h
  have h1 := congrArg (fun x : SmallBallsSpace ↦ (x : EuclideanSpace ℝ (Fin 2)) 1) h
  simp only [smallBallsPt_fst, smallBallsPt_snd] at h0 h1
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
  exact Prod.ext hb (PNat.coe_injective (Nat.cast_injective h1))

private lemma smallBallsPt_surjective :
    Function.Surjective (fun p : Bool × ℕ+ ↦ smallBallsPt p.1 p.2) := by
  intro ⟨x, hx0, k, hk_pos, hxk⟩; let n : ℕ+ := ⟨k, hk_pos⟩
  rcases hx0 with hx0 | hx0
  · exact ⟨(false, n), Subtype.ext (PiLp.ext fun i ↦ by
      fin_cases i <;> simp [smallBallsPt, ptZero, n, hx0, hxk])⟩
  · exact ⟨(true, n), Subtype.ext (PiLp.ext fun i ↦ by
      fin_cases i <;> simp [smallBallsPt, ptHalf, n, hx0, hxk])⟩

private lemma measurableSet_smallBallsSpace (s : Set SmallBallsSpace) : MeasurableSet s := by
  have := smallBallsPt_surjective.countable; rw [← biUnion_of_singleton s]
  exact MeasurableSet.biUnion (to_countable s) fun x _ ↦ measurableSet_singleton x

private lemma measurable_smallBallsSpace {α : Type*} [MeasurableSpace α]
    (g : SmallBallsSpace → α) : Measurable g := fun _ _ ↦ measurableSet_smallBallsSpace _

private lemma smallBalls_dist_sq (x y : SmallBallsSpace) :
    dist x y ^ 2 = (x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 := by
  rw [Subtype.dist_eq, euclid2_dist_sq]

private lemma dist_ptHalf_ptZero (n : ℕ+) : dist (ptHalf n) (ptZero n) = 1 / 2 :=
  (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by rw [smallBalls_dist_sq]; simp [ptHalf, ptZero])

private lemma abs_snd_sub_le_dist (x y : SmallBallsSpace) : |x.1 1 - y.1 1| ≤ dist x y :=
  (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
    (by rw [sq_abs, smallBalls_dist_sq]; linarith [sq_nonneg (x.1 0 - y.1 0)])

private lemma abs_fst_sub_le_dist (x y : SmallBallsSpace) : |x.1 0 - y.1 0| ≤ dist x y :=
  (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
    (by rw [sq_abs, smallBalls_dist_sq]; linarith [sq_nonneg (x.1 1 - y.1 1)])

/-- Weight on `Bool × ℕ+` for `smallBallsMeasure`: `1` on `{1/2} × ℕ+`, `1/n` on `{0} × ℕ+`. -/
noncomputable def smallBallsWeight (b : Bool) (n : ℕ+) : ℝ≥0∞ := cond b 1 ((n : ℕ) : ℝ≥0∞)⁻¹

/-- Measure `μ` on `SmallBallsSpace` giving mass `1` to `{(1/2, n)}` and `1/n` to `{(0, n)}`. -/
noncomputable def smallBallsMeasure : Measure SmallBallsSpace :=
  Measure.sum fun p : Bool × ℕ+ ↦ smallBallsWeight p.1 p.2 • Measure.dirac (smallBallsPt p.1 p.2)

private lemma smallBallsMeasure_apply (s : Set SmallBallsSpace) :
    smallBallsMeasure s =
      ∑' p : Bool × ℕ+, smallBallsWeight p.1 p.2 * s.indicator 1 (smallBallsPt p.1 p.2) := by
  rw [smallBallsMeasure, Measure.sum_apply_of_countable]
  exact tsum_congr fun p ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_smallBallsSpace s)]

/-- `smallBallsMeasure` is `τ`-additive. -/
theorem isTauAdditive_smallBallsMeasure : IsTauAdditive smallBallsMeasure := inferInstance

/-- `smallBallsMeasure` is finite on bounded sets. -/
theorem isFiniteMeasureOnBounded_smallBallsMeasure :
    IsFiniteMeasureOnBounded smallBallsMeasure := by
  refine ⟨fun s hs ↦ ?_⟩; rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩; · simp
  obtain ⟨R, hR⟩ := hs.subset_closedBall x₀
  let Npos : Finset ℕ := (Finset.range (Nat.floor (x₀.1 1 + max R 0) + 1)).filter (0 < ·)
  let F : Finset (Bool × ℕ+) :=
    Finset.univ ×ˢ (Npos.attach.image fun k ↦ (⟨k.1, (Finset.mem_filter.mp k.2).2⟩ : ℕ+))
  have hsupport : ∀ p : Bool × ℕ+, p ∉ F →
      smallBallsWeight p.1 p.2 * s.indicator 1 (smallBallsPt p.1 p.2) = 0 := by
    intro ⟨b, n⟩ hpF; by_cases hmem : smallBallsPt b n ∈ s
    · exfalso; apply hpF
      have hsub : |(n : ℝ) - x₀.1 1| ≤ R := by
        simpa only [smallBallsPt_snd] using
          (abs_snd_sub_le_dist (smallBallsPt b n) x₀).trans (Metric.mem_closedBall.mp (hR hmem))
      have hn_le : (n : ℕ) ≤ Nat.floor (x₀.1 1 + max R 0) :=
        Nat.le_floor (by linarith [(abs_le.mp hsub).2, le_max_left R 0])
      exact Finset.mem_product.mpr ⟨Finset.mem_univ b, Finset.mem_image.mpr
        ⟨⟨(n : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le), n.pos⟩⟩,
          Finset.mem_attach _ _, PNat.coe_injective rfl⟩⟩
    · rw [Set.indicator_of_notMem hmem, mul_zero]
  rw [smallBallsMeasure_apply, tsum_eq_sum hsupport]
  exact ENNReal.sum_lt_top.mpr fun p _ ↦ ENNReal.mul_lt_top
    (by cases p.1 <;> simp [smallBallsWeight])
    (by by_cases h : smallBallsPt p.1 p.2 ∈ s <;> simp [h])

/-- `smallBallsMeasure` is nonzero. -/
theorem smallBallsMeasure_ne_zero : smallBallsMeasure ≠ 0 := by
  intro h0; have h1 : smallBallsMeasure {ptHalf 1} = 0 := by rw [h0]; rfl
  rw [smallBallsMeasure_apply] at h1
  have hle : (1 : ℝ≥0∞) ≤ _ := le_trans (by simp [smallBallsWeight, smallBallsPt])
    (le_tsum (f := fun p : Bool × ℕ+ ↦ smallBallsWeight p.1 p.2 *
      ({ptHalf 1} : Set _).indicator 1 (smallBallsPt p.1 p.2)) (true, 1))
  rw [h1] at hle; exact one_ne_zero (le_antisymm hle zero_le)

private lemma smallBallsMeasure_singleton_pt (b : Bool) (n : ℕ+) :
    smallBallsMeasure {smallBallsPt b n} = smallBallsWeight b n := by
  rw [smallBallsMeasure_apply, tsum_eq_single (b, n)]
  · simp
  · intro ⟨b', m⟩ hne
    rw [Set.indicator_of_notMem (fun h ↦ hne (smallBallsPt_injective h)), mul_zero]

/-- `smallBallsMeasure` assigns mass `1/n` to `{ptZero n}`. -/
@[simp] theorem smallBallsMeasure_singleton_ptZero (n : ℕ+) :
    smallBallsMeasure {ptZero n} = ((n : ℕ) : ℝ≥0∞)⁻¹ := smallBallsMeasure_singleton_pt false n

/-- `smallBallsMeasure` assigns mass `1` to `{ptHalf n}`. -/
@[simp] theorem smallBallsMeasure_singleton_ptHalf (n : ℕ+) :
    smallBallsMeasure {ptHalf n} = 1 := smallBallsMeasure_singleton_pt true n

/-- Every point of `SmallBallsSpace` has strictly positive `smallBallsMeasure`. -/
theorem smallBallsMeasure_singleton_pos (x : SmallBallsSpace) : 0 < smallBallsMeasure {x} := by
  obtain ⟨⟨b, n⟩, rfl⟩ := smallBallsPt_surjective x; cases b <;> simp [smallBallsPt]

/-- The topological support of `smallBallsMeasure` is all of `SmallBallsSpace`. -/
theorem support_smallBallsMeasure : smallBallsMeasure.support = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ Measure.mem_support_iff.mpr <|
    Filter.frequently_smallSets.mpr fun _ hU ↦
      ⟨{x}, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU), smallBallsMeasure_singleton_pos x⟩

/-- Test function `f_n := 1_{(1/2, n)}` on `SmallBallsSpace`. -/
noncomputable def smallBallsTestFn (n : ℕ+) : SmallBallsSpace → ℝ :=
  ({ptHalf n} : Set SmallBallsSpace).indicator (fun _ ↦ 1)

/-- `smallBallsTestFn n` belongs to `L^p(smallBallsMeasure)` for every `p : ℝ≥0∞`. -/
theorem memLp_smallBallsTestFn (n : ℕ+) (p : ℝ≥0∞) :
    MemLp (smallBallsTestFn n) p smallBallsMeasure := by
  rw [memLp_iff, smallBallsTestFn]; exact (eLpNorm_indicator_const_le (1 : ℝ) p
    (measurableSet_singleton _).nullMeasurableSet).trans_lt (by simp [ENNReal.one_lt_top])

/-- `‖f_n‖_{L^p(smallBallsMeasure)} = 1` for all `p ∈ [1, ∞]`. -/
theorem eLpNorm_smallBallsTestFn (n : ℕ+) {p : ℝ≥0∞} (hp : p ∈ Set.Icc (1 : ℝ≥0∞) ⊤) :
    eLpNorm (smallBallsTestFn n) p smallBallsMeasure = 1 := by
  rw [smallBallsTestFn, eLpNorm_indicator_const' (measurableSet_singleton _).nullMeasurableSet
    (by simp) (lt_of_lt_of_le zero_lt_one hp.1).ne', smallBallsMeasure_singleton_ptHalf,
    Real.eNorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]

private lemma closedBall_ptZero_quarter (n : ℕ+) :
    Metric.closedBall (ptZero n) (1 / 4) = {ptZero n} := by
  ext x; simp only [Metric.mem_closedBall, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, by rintro rfl; simp⟩
  obtain ⟨⟨b, m⟩, rfl⟩ := smallBallsPt_surjective x
  have hfst : |(smallBallsPt b m : EuclideanSpace ℝ (Fin 2)) 0 - 0| ≤ 1 / 4 := by
    simpa [ptZero] using (abs_fst_sub_le_dist (smallBallsPt b m) (ptZero n)).trans hx
  have hsnd : |(m : ℝ) - (n : ℝ)| ≤ 1 / 4 := by
    simpa [ptZero] using (abs_snd_sub_le_dist (smallBallsPt b m) (ptZero n)).trans hx
  have hb : b = false := by cases b <;> [rfl; (rw [smallBallsPt_fst] at hfst; norm_num at hfst)]
  have hm : m = n := PNat.coe_injective (by
    rw [abs_le] at hsnd
    have hlt : (m : ℤ) - (n : ℤ) < 1 := by
      exact_mod_cast (by push_cast; linarith [hsnd.2] : ((m : ℤ) - (n : ℤ) : ℝ) < 1)
    have hgt : -(1 : ℤ) < (m : ℤ) - (n : ℤ) := by
      exact_mod_cast (by push_cast; linarith [hsnd.1] : -(1 : ℝ) < ((m : ℤ) - (n : ℤ) : ℝ))
    omega)
  subst hb hm; rfl

/-- At `k = .closedBall`, `t = 2`, `r = 1/4`, `A_{2, 1/4}^{cl} f_n (0, n) = n`. -/
theorem modifiedAverage_smallBallsTestFn (n : ℕ+) :
    modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) (smallBallsTestFn n) (ptZero n) =
      (n : ℝ) := by
  rw [modifiedAverage_of_mem_support _ _ _ _ _ (by rw [support_smallBallsMeasure]; trivial)]
  simp only [ballOfKind_closedBall, closedBall_ptZero_quarter, measureReal_def,
    smallBallsMeasure_singleton_ptZero, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_inv]
  have hmem : ptHalf n ∈ Metric.closedBall (ptZero n) (2 * (1 / 4)) := by
    rw [Metric.mem_closedBall, dist_ptHalf_ptZero]; norm_num
  rw [smallBallsTestFn, setIntegral_indicator (measurableSet_smallBallsSpace _),
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem), setIntegral_const, smul_eq_mul,
    mul_one, measureReal_def, smallBallsMeasure_singleton_ptHalf, ENNReal.toReal_one, mul_one]

/-- Lower bound `n / 2 ≤ A_{2, 1/4}^{cl} f_n (0, n)`. -/
theorem modifiedAverage_smallBallsTestFn_ge_half_div (n : ℕ+) :
    (n : ℝ) / 2 ≤
      modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) (smallBallsTestFn n) (ptZero n) := by
  rw [modifiedAverage_smallBallsTestFn]; linarith [(Nat.cast_pos (α := ℝ)).mpr n.pos]

/-- Quantitative `L^p` lower bound `(n^p / (2^p n))^{1/p} ≤ ‖A_{2, 1/4}^{cl} f_n‖_{L^p}`. -/
theorem smallBalls_eLpNorm_modifiedAverage_ge (n : ℕ+) {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (((n : ℝ) ^ p / ((2 : ℝ) ^ p * (n : ℝ))) ^ (1 / p)) ≤
      eLpNorm (modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) (smallBallsTestFn n))
        (ENNReal.ofReal p) smallBallsMeasure := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm : AEStronglyMeasurable
      (modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) (smallBallsTestFn n))
      smallBallsMeasure := (measurable_smallBallsSpace _).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le]
  have hsingle : (smallBallsMeasure {ptZero n}) * ‖modifiedAverage .closedBall smallBallsMeasure 2
        (1 / 4) (smallBallsTestFn n) (ptZero n)‖ₑ ^ p ≤
      ∫⁻ y, ‖modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) (smallBallsTestFn n) y‖ₑ ^ p
        ∂smallBallsMeasure :=
    calc (smallBallsMeasure {ptZero n}) *
          ‖modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) (smallBallsTestFn n)
            (ptZero n)‖ₑ ^ p
      _ = ∫⁻ y, ({ptZero n} : Set SmallBallsSpace).indicator (fun z ↦ ‖modifiedAverage .closedBall
            smallBallsMeasure 2 (1 / 4) (smallBallsTestFn n) z‖ₑ ^ p) y ∂smallBallsMeasure := by
          rw [lintegral_indicator (measurableSet_singleton _), lintegral_singleton, mul_comm]
      _ ≤ _ := lintegral_mono (μ := smallBallsMeasure) fun y ↦
          ({ptZero n} : Set SmallBallsSpace).indicator_le_self _ y
  have hval : ENNReal.ofReal ((n : ℝ) ^ p / ((2 : ℝ) ^ p * (n : ℝ))) ≤
      smallBallsMeasure {ptZero n} * ‖modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4)
        (smallBallsTestFn n) (ptZero n)‖ₑ ^ p := by
    rw [smallBallsMeasure_singleton_ptZero, modifiedAverage_smallBallsTestFn,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hp0.le]
    have hdiv : ENNReal.ofReal ((n : ℝ) ^ p / ((2 : ℝ) ^ p * (n : ℝ))) ≤
        ENNReal.ofReal ((n : ℝ) ^ p / (n : ℝ)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (by positivity) (by
          have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp0.le
          nlinarith [(Nat.cast_pos (α := ℝ)).mpr n.pos]))
    refine hdiv.trans_eq ?_; rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos ((Nat.cast_pos (α := ℝ)).mpr n.pos), ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (((n : ℝ) ^ p / ((2 : ℝ) ^ p * (n : ℝ))) ^ (1 / p))
    _ = (ENNReal.ofReal ((n : ℝ) ^ p / ((2 : ℝ) ^ p * (n : ℝ)))) ^ (1 / p) :=
        (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)).symm
    _ ≤ _ := ENNReal.rpow_le_rpow (hval.trans hsingle) (by positivity)

/-- `A_{t, r, μ}` is bounded on `L¹(smallBallsMeasure)` for all `t > 1` and `r > 0`. -/
theorem smallBalls_bounded_L1 (k : BallKind) {t r : ℝ} (ht : 1 < t) (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ f : Lp ℝ 1 smallBallsMeasure,
      MemLp (modifiedAverage k smallBallsMeasure t r f) 1 smallBallsMeasure ∧
        eLpNorm (modifiedAverage k smallBallsMeasure t r f) 1 smallBallsMeasure ≤
          C * eLpNorm f 1 smallBallsMeasure := by
  have := isTauAdditive_smallBallsMeasure; have := isFiniteMeasureOnBounded_smallBallsMeasure
  obtain ⟨hmax, hrest⟩ := geomdoubling_one_imp_two k (isGeometricallyDoubling_smallBallsSpace k) ht
  exact (l1_bounded_iff_conjugateFn_essSup_lt_top k smallBallsMeasure t hr).mpr
    ((hrest smallBallsMeasure hr).1.trans_lt
      (by simpa [ENat.toENNReal_lt_top] using hmax.trans_lt (ENat.natCast_lt_top _)))

/-- `A_{2, 1/4}^{cl}` is unbounded on `L^∞(smallBallsMeasure)`. -/
theorem smallBalls_unbounded_Linfty :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp ℝ ∞ smallBallsMeasure,
      MemLp (modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) f) ∞ smallBallsMeasure ∧
        eLpNorm (modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) f) ∞ smallBallsMeasure ≤
          C * eLpNorm f ∞ smallBallsMeasure := by
  rintro ⟨C, hC⟩
  let n : ℕ+ := ⟨Nat.floor (C : ℝ) + 1, Nat.succ_pos _⟩; let hf := memLp_smallBallsTestFn n ⊤
  have hle := (hC (hf.toLp (smallBallsTestFn n))).2
  rw [eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_smallBallsTestFn n ⟨le_top, le_rfl⟩, mul_one] at hle
  have hpt : ENNReal.ofReal (n : ℝ) ≤ eLpNorm (modifiedAverage .closedBall smallBallsMeasure 2
      (1 / 4) (hf.toLp (smallBallsTestFn n))) ∞ smallBallsMeasure := by
    have hae : (n : ℝ) = modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4)
        (hf.toLp (smallBallsTestFn n)) (ptZero n) := by
      rw [modifiedAverage_congr_ae .closedBall smallBallsMeasure 2 (1 / 4) hf.coeFn_toLp,
        modifiedAverage_smallBallsTestFn]
    refine le_trans ?_ eLpNormEssSup_le_eLpNorm_top; by_contra! hlt
    exact (by simp : smallBallsMeasure {ptZero n} ≠ 0) (measure_mono_null (fun x hx ↦ by
      rcases hx with rfl; rw [Set.mem_ofPred_eq, not_lt, ← hae, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Nat.cast_nonneg _)]) (ae_iff.mp (ae_lt_of_essSup_lt hlt)))
  have hC_ge : (n : ℝ) ≤ (C : ℝ) := (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp
    (by simpa [ENNReal.ofReal_coe_nnreal] using hpt.trans hle)
  have hlt_N : (C : ℝ) < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one (C : ℝ)
  linarith

/-- For every `1 < p`, `A_{2, 1/4}^{cl}` is unbounded on `L^p(smallBallsMeasure)`. -/
theorem smallBalls_unbounded_Lp {p : ℝ} (hp : 1 < p) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp ℝ (ENNReal.ofReal p) smallBallsMeasure,
      MemLp (modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) f)
          (ENNReal.ofReal p) smallBallsMeasure ∧
        eLpNorm (modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) f)
            (ENNReal.ofReal p) smallBallsMeasure ≤
          C * eLpNorm f (ENNReal.ofReal p) smallBallsMeasure := by
  rintro ⟨C, hC⟩; have hp0 : 0 < p := zero_lt_one.trans hp; let q : ℝ := (2 * ((C : ℝ) + 1)) ^ p
  obtain ⟨k, hk⟩ := ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp
    tendsto_natCast_atTop_atTop |>.eventually (eventually_gt_atTop (max q 1))).exists
  dsimp only [Function.comp_apply] at hk
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    subst hk0; rw [Nat.cast_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] at hk
    linarith [le_max_right q 1]
  let n : ℕ+ := ⟨k, hk_pos⟩; have hn : q < (n : ℝ) ^ (p - 1) := (le_max_left q 1).trans_lt hk
  let hf := memLp_smallBallsTestFn n (ENNReal.ofReal p)
  have hle := (hC (hf.toLp (smallBallsTestFn n))).2
  rw [eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_smallBallsTestFn n
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le, le_top⟩,
    mul_one] at hle
  have hcongr : modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4)
      (hf.toLp (smallBallsTestFn n)) =
      modifiedAverage .closedBall smallBallsMeasure 2 (1 / 4) (smallBallsTestFn n) :=
    funext fun x ↦ modifiedAverage_congr_ae .closedBall smallBallsMeasure 2 (1 / 4) hf.coeFn_toLp x
  have hlow := smallBalls_eLpNorm_modifiedAverage_ge n hp; rw [← hcongr] at hlow
  have hbound : ((n : ℝ) ^ p / ((2 : ℝ) ^ p * (n : ℝ))) ^ (1 / p) ≤ (C : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp
      (by simpa [ENNReal.ofReal_coe_nnreal] using hlow.trans hle)
  have hpow_le : (n : ℝ) ^ p / ((2 : ℝ) ^ p * (n : ℝ)) ≤ (C : ℝ) ^ p := by
    have hpow := Real.rpow_le_rpow (by positivity) hbound hp0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  rw [show (n : ℝ) ^ p / ((2 : ℝ) ^ p * (n : ℝ)) = (n : ℝ) ^ (p - 1) / (2 : ℝ) ^ p by
    rw [Real.rpow_sub (Nat.cast_pos.mpr n.pos), Real.rpow_one]; field_simp,
    div_le_iff₀ (by positivity)] at hpow_le
  have hstrict : (C : ℝ) ^ p * (2 : ℝ) ^ p < q := by
    rw [← Real.mul_rpow C.coe_nonneg (by norm_num)]
    exact Real.rpow_lt_rpow (by positivity) (by linarith) hp0
  linarith

/-- When `1 / 2 ≤ r`, every closed ball of radius `r` in `SmallBallsSpace` has measure `≥ 1`. -/
theorem one_le_smallBallsMeasure_closedBall (x : SmallBallsSpace) {r : ℝ} (hr : 1 / 2 ≤ r) :
    1 ≤ smallBallsMeasure (Metric.closedBall x r) := by
  obtain ⟨⟨b, n⟩, rfl⟩ := smallBallsPt_surjective x
  have hpt : ptHalf n ∈ Metric.closedBall (smallBallsPt b n) r := by
    cases b
    · rw [Metric.mem_closedBall, smallBallsPt, Bool.cond_false, dist_ptHalf_ptZero]; exact hr
    · rw [Metric.mem_closedBall, smallBallsPt, Bool.cond_true, dist_self]; linarith
  exact (smallBallsMeasure_singleton_ptHalf n).symm.trans_le
    (measure_mono (Set.singleton_subset_iff.mpr hpt))

/-- Upper bound `smallBallsMeasure (closedBall x (t * r)) ≤ 2 * (2 * ⌊t * r⌋₊ + 3)`. -/
theorem smallBallsMeasure_closedBall_le (x : SmallBallsSpace) (t r : ℝ) :
    smallBallsMeasure (Metric.closedBall x (t * r)) ≤
      ((2 * (2 * Nat.floor (t * r) + 3) : ℕ) : ℝ≥0∞) := by
  obtain ⟨⟨b₀, n₀⟩, hx⟩ := smallBallsPt_surjective x; rw [← hx]; let K : ℕ := Nat.floor (t * r)
  let Npos : Finset ℕ := (Finset.Icc ((n₀ : ℕ) - K) ((n₀ : ℕ) + K)).filter (0 < ·)
  let F : Finset (Bool × ℕ+) :=
    Finset.univ ×ˢ (Npos.attach.image fun k ↦ (⟨k.1, (Finset.mem_filter.mp k.2).2⟩ : ℕ+))
  let B₀ := Metric.closedBall (smallBallsPt b₀ n₀) (t * r)
  have hsupp : ∀ p : Bool × ℕ+, p ∉ F →
      smallBallsWeight p.1 p.2 * B₀.indicator 1 (smallBallsPt p.1 p.2) = 0 := by
    intro ⟨b, m⟩ hpF; by_cases hmem : smallBallsPt b m ∈ B₀
    · exfalso; apply hpF
      have hsnd : |(m : ℝ) - (n₀ : ℝ)| ≤ t * r := by
        simpa only [smallBallsPt_snd] using (abs_snd_sub_le_dist (smallBallsPt b m)
          (smallBallsPt b₀ n₀)).trans (Metric.mem_closedBall.mp hmem)
      have hlt : t * r < (K : ℝ) + 1 := Nat.lt_floor_add_one (t * r)
      have hm_le : (m : ℕ) ≤ (n₀ : ℕ) + K := by
        have h1 : ((m : ℤ) - (n₀ : ℤ)) ≤ K := Int.lt_add_one_iff.mp (by
          exact_mod_cast (by push_cast; linarith [(abs_le.mp hsnd).2] :
            ((m : ℤ) - (n₀ : ℤ) : ℝ) < (K : ℝ) + 1))
        omega
      have hn_le : (n₀ : ℕ) - K ≤ (m : ℕ) := by
        have h1 : -((K : ℤ)) - 1 < ((m : ℤ) - (n₀ : ℤ)) := by
          exact_mod_cast (by push_cast; linarith [(abs_le.mp hsnd).1] :
            -((K : ℝ)) - 1 < ((m : ℤ) - (n₀ : ℤ) : ℝ))
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_univ b, Finset.mem_image.mpr
        ⟨⟨(m : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_le, hm_le⟩, m.pos⟩⟩,
          Finset.mem_attach _ _, PNat.coe_injective rfl⟩⟩
    · rw [Set.indicator_of_notMem hmem, mul_zero]
  rw [smallBallsMeasure_apply, tsum_eq_sum hsupp]
  have hterm_le : ∀ p ∈ F, smallBallsWeight p.1 p.2 * B₀.indicator 1 (smallBallsPt p.1 p.2) ≤ 1 :=
    fun ⟨b, m⟩ _ ↦ by
      have hw : smallBallsWeight b m ≤ 1 := by
        cases b
        · simp only [smallBallsWeight, Bool.cond_false]
          exact ENNReal.inv_le_one.mpr (by exact_mod_cast m.pos)
        · simp [smallBallsWeight]
      simpa only [mul_one] using mul_le_mul' hw (indicator_one_le _ _)
  have hcard : F.card ≤ 2 * (2 * K + 3) := (Finset.card_product _ _).trans_le <| by
    have hN : Npos.card ≤ 2 * K + 3 :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    simpa [Finset.card_attach] using
      mul_le_mul' (by simp : (Finset.univ : Finset Bool).card ≤ 2) (Finset.card_image_le.trans (by
        simpa [Finset.card_attach] using hN))
  exact (Finset.sum_le_sum hterm_le).trans
    (by simpa [Finset.sum_const, nsmul_eq_mul] using (Nat.cast_le (α := ℝ≥0∞)).mpr hcard)

/-- When `1 / 2 ≤ r`, `A_{t, r, μ}^{cl}` is bounded on `L^p(smallBallsMeasure)` for every
`t : ℝ` and every `p ∈ [1, ∞]`. -/
theorem smallBalls_bounded_of_half_le {t r : ℝ} (hr : 1 / 2 ≤ r) {p : ℝ≥0∞}
    (hp : p ∈ Set.Icc (1 : ℝ≥0∞) ⊤) :
    ∃ C : ℝ≥0, ∀ f : Lp ℝ p smallBallsMeasure,
      MemLp (modifiedAverage .closedBall smallBallsMeasure t r f) p smallBallsMeasure ∧
        eLpNorm (modifiedAverage .closedBall smallBallsMeasure t r f) p smallBallsMeasure ≤
          C * eLpNorm f p smallBallsMeasure := by
  let μ := smallBallsMeasure; have htau : IsTauAdditive μ := isTauAdditive_smallBallsMeasure
  have hfin : IsFiniteMeasureOnBounded μ := isFiniteMeasureOnBounded_smallBallsMeasure
  have hr_pos : 0 < r := by linarith
  let M : ℕ := 2 * (2 * Nat.floor (t * r) + 3); have hM_pos : 0 < M := by dsimp [M]; omega
  refine ⟨(M : ℝ≥0), fun f ↦ ?_⟩
  by_cases hp_top : p = ⊤
  · subst hp_top
    refine (linfty_bound_iff_ballMeasureRatio_essSup_le .closedBall μ hr_pos (M : ℝ≥0)).mpr
      (eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)) f
    rw [eNorm_eq_self, ballMeasureRatio_def, ballOfKind_closedBall]
    exact ENNReal.div_le_of_le_mul ((smallBallsMeasure_closedBall_le x t r).trans
      (le_mul_of_one_le_right zero_le (one_le_smallBallsMeasure_closedBall x hr)))
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp.1).ne'; let q : ℝ := p.toReal
    have hq_ge1 : 1 ≤ q := by
      simpa only [q, ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp.1
    have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
    have hm_avg : AEStronglyMeasurable (modifiedAverage .closedBall μ t r f) μ :=
      (measurable_smallBallsSpace _).aestronglyMeasurable
    have hm_pow : AEMeasurable (fun y ↦ ‖f y‖ₑ ^ q) μ := (measurable_smallBallsSpace _).aemeasurable
    have hpt_pow : ∀ x : SmallBallsSpace,
        ‖modifiedAverage .closedBall μ t r f x‖ₑ ^ q ≤ ((M : ℝ≥0∞) ^ (q - 1)) *
          ((μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x (t * r), ‖f y‖ₑ ^ q ∂μ) := by
      intro x; let B := Metric.closedBall x (t * r)
      have hxsupp : x ∈ μ.support := by rw [support_smallBallsMeasure]; exact Set.mem_univ _
      have hpos_r : 0 < μ (Metric.closedBall x r) := by
        simpa only [ballOfKind_closedBall] using measure_ballOfKind_pos .closedBall μ hxsupp hr_pos
      have hntop_r : μ (Metric.closedBall x r) ≠ ⊤ := by
        simpa only [ballOfKind_closedBall] using measure_ballOfKind_ne_top .closedBall μ x r
      have hnorm_le : ‖modifiedAverage .closedBall μ t r f x‖ₑ ≤
          (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in B, ‖f y‖ₑ ∂μ := by
        rw [modifiedAverage_of_mem_support _ _ _ _ _ hxsupp]
        simp only [ballOfKind_closedBall, measureReal_def]
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
          ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hpos_r.ne' hntop_r),
          ENNReal.ofReal_toReal hntop_r]
        gcongr; simpa only [Real.eNorm_eq_ofReal_abs] using
          eNorm_integral_le_lintegral_eNorm (μ := μ.restrict B) (⇑f)
      have hholder : ∫⁻ y in B, ‖f y‖ₑ ∂μ ≤
          (∫⁻ y in B, ‖f y‖ₑ ^ q ∂μ) ^ (1 / q) * (μ B) ^ (1 - 1 / q) := by
        have hm_f := (Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_le_self (s := B))
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.1 hm_f
        rwa [eLpNorm_one_eq_lintegral_eNorm hm_f, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
          hm_f, ENNReal.toReal_one, div_one, Measure.restrict_apply_univ] at hcomp
      have h1 : ‖modifiedAverage .closedBall μ t r f x‖ₑ ^ q ≤
          ((μ (Metric.closedBall x r))⁻¹) ^ q *
            ((∫⁻ y in B, ‖f y‖ₑ ^ q ∂μ) * (μ B) ^ (q - 1)) := by
        calc ‖modifiedAverage .closedBall μ t r f x‖ₑ ^ q
          _ ≤ ((μ (Metric.closedBall x r))⁻¹ *
                ((∫⁻ y in B, ‖f y‖ₑ ^ q ∂μ) ^ (1 / q) * (μ B) ^ (1 - 1 / q))) ^ q := by
              gcongr; exact hnorm_le.trans (mul_le_mul_right hholder _)
          _ = ((μ (Metric.closedBall x r))⁻¹) ^ q * (((∫⁻ y in B, ‖f y‖ₑ ^ q ∂μ) ^ (1 / q)) ^ q *
                ((μ B) ^ (1 - 1 / q)) ^ q) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
                ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
          _ = ((μ (Metric.closedBall x r))⁻¹) ^ q *
                ((∫⁻ y in B, ‖f y‖ₑ ^ q ∂μ) * (μ B) ^ (q - 1)) := by
              congr 2
              · rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
              · rw [← ENNReal.rpow_mul, sub_mul, one_mul, one_div_mul_cancel hq_pos.ne']
      have hinv_le := (ENNReal.rpow_le_rpow_of_exponent_ge
        (ENNReal.inv_le_one.mpr (one_le_smallBallsMeasure_closedBall x hr)) hq_ge1).trans_eq
        (ENNReal.rpow_one _)
      have hB_le :=
        ENNReal.rpow_le_rpow (smallBallsMeasure_closedBall_le x t r) (sub_nonneg.mpr hq_ge1)
      exact (h1.trans (mul_le_mul' hinv_le (mul_le_mul_right hB_le _))).trans_eq (by ring)
    have hconj_le : ∀ y : SmallBallsSpace, conjugateFn .closedBall μ t r y ≤ (M : ℝ≥0∞) :=
      fun y ↦ by
        rw [conjugateFn_def, lintegral_indicator (measurableSet_ballOfKind .closedBall y (t * r))]
        calc ∫⁻ x in ballOfKind .closedBall y (t * r), (μ (ballOfKind .closedBall x r))⁻¹ ∂μ
          _ ≤ ∫⁻ _x in ballOfKind .closedBall y (t * r), (1 : ℝ≥0∞) ∂μ :=
              setLIntegral_mono' (measurableSet_ballOfKind .closedBall y (t * r)) fun x _ ↦
                ENNReal.inv_le_one.mpr (one_le_smallBallsMeasure_closedBall x hr)
          _ = μ (Metric.closedBall y (t * r)) := by rw [setLIntegral_const, one_mul]; rfl
          _ ≤ (M : ℝ≥0∞) := smallBallsMeasure_closedBall_le y t r
    have hlint : ∫⁻ x, ‖modifiedAverage .closedBall μ t r f x‖ₑ ^ q ∂μ ≤
        (M : ℝ≥0∞) ^ q * ∫⁻ y, ‖f y‖ₑ ^ q ∂μ := by
      calc ∫⁻ x, ‖modifiedAverage .closedBall μ t r f x‖ₑ ^ q ∂μ
        _ ≤ ∫⁻ x, (M : ℝ≥0∞) ^ (q - 1) * (μ.support.indicator (fun x ↦
              (μ (ballOfKind .closedBall x r))⁻¹ *
                ∫⁻ y in ballOfKind .closedBall x (t * r), ‖f y‖ₑ ^ q ∂μ) x) ∂μ :=
            lintegral_mono fun x ↦ by
              rw [support_smallBallsMeasure, Set.indicator_univ]; exact hpt_pow x
        _ = (M : ℝ≥0∞) ^ (q - 1) * ∫⁻ y, ‖f y‖ₑ ^ q * conjugateFn .closedBall μ t r y ∂μ := by
            rw [lintegral_const_mul _ (measurable_smallBallsSpace _),
              lintegral_modifiedAverage_ennreal .closedBall μ t r hm_pow]
        _ ≤ (M : ℝ≥0∞) ^ (q - 1) * ∫⁻ y, ‖f y‖ₑ ^ q * (M : ℝ≥0∞) ∂μ := by
            gcongr with y; exact hconj_le y
        _ = (M : ℝ≥0∞) ^ q * ∫⁻ y, ‖f y‖ₑ ^ q ∂μ := by
            simp_rw [mul_comm (‖f _‖ₑ ^ q) (M : ℝ≥0∞)]; rw [lintegral_const_mul'' _ hm_pow]
            rw [← mul_assoc]; congr 1; conv_lhs => rhs; rw [← ENNReal.rpow_one (M : ℝ≥0∞)]
            rw [← ENNReal.rpow_add _ _ (Nat.cast_ne_zero.mpr hM_pos.ne')
              (ENNReal.natCast_ne_top M), sub_add_cancel]
    have hnorm_le : eLpNorm (modifiedAverage .closedBall μ t r f) p μ ≤
        ((M : ℝ≥0) : ℝ≥0∞) * eLpNorm f p μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm_avg,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f)]
      calc (∫⁻ x, ‖modifiedAverage .closedBall μ t r f x‖ₑ ^ q ∂μ) ^ (1 / q)
        _ ≤ ((M : ℝ≥0∞) ^ q * ∫⁻ y, ‖f y‖ₑ ^ q ∂μ) ^ (1 / q) :=
            ENNReal.rpow_le_rpow hlint (by positivity)
        _ = ((M : ℝ≥0) : ℝ≥0∞) * (∫⁻ y, ‖f y‖ₑ ^ q ∂μ) ^ (1 / q) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one, ENNReal.coe_natCast]
    exact ⟨hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f)),
      hnorm_le⟩

end SmallBalls

/-! ### 3. Doubling Measures, Almost-Everywhere Doubling Measures, and Witnesses -/

section DoublingMeasures

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` is *doubling* if `∃ C > 1` with `μ (B(x, 2r)) ≤ C · μ (B(x, r))` everywhere. -/
def IsDoublingMeasure (k : BallKind) (μ : Measure X) : Prop :=
  ∃ C : ℝ, 1 < C ∧
    ∀ (x : X) (r : ℝ), 0 < r → μ (ballOfKind k x (2 * r)) ≤ ENNReal.ofReal C * μ (ballOfKind k x r)

/-- Definitional unfolding of `IsDoublingMeasure`. -/
theorem isDoublingMeasure_def (k : BallKind) (μ : Measure X) :
    IsDoublingMeasure k μ =
      (∃ C : ℝ, 1 < C ∧ ∀ (x : X) (r : ℝ), 0 < r →
        μ (ballOfKind k x (2 * r)) ≤ ENNReal.ofReal C * μ (ballOfKind k x r)) := rfl

/-- A measure `μ` is *doubling almost everywhere* if there exist a measurable `μ`-null set `A`
and `C > 1` with `μ (B(x, 2r)) ≤ C · μ (B(x, r))` for all `x ∉ A` and `r > 0`. -/
def IsDoublingMeasureAE (k : BallKind) (μ : Measure X) : Prop :=
  ∃ A : Set X, MeasurableSet A ∧ μ A = 0 ∧ ∃ C : ℝ, 1 < C ∧
    ∀ x ∉ A, ∀ r : ℝ, 0 < r → μ (ballOfKind k x (2 * r)) ≤ ENNReal.ofReal C * μ (ballOfKind k x r)

/-- Definitional unfolding of `IsDoublingMeasureAE`. -/
theorem isDoublingMeasureAE_def (k : BallKind) (μ : Measure X) :
    IsDoublingMeasureAE k μ =
      (∃ A : Set X, MeasurableSet A ∧ μ A = 0 ∧ ∃ C : ℝ, 1 < C ∧
        ∀ x ∉ A, ∀ r : ℝ, 0 < r →
          μ (ballOfKind k x (2 * r)) ≤ ENNReal.ofReal C * μ (ballOfKind k x r)) := rfl

/-- Every doubling measure is doubling almost everywhere. -/
theorem isDoublingMeasureAE_of_isDoublingMeasure {k : BallKind} {μ : Measure X}
    (h : IsDoublingMeasure k μ) : IsDoublingMeasureAE k μ :=
  let ⟨C, hC1, hC⟩ := h
  ⟨∅, MeasurableSet.empty, measure_empty, C, hC1, fun x _ r hr ↦ hC x r hr⟩

/-- For a measurable `μ`-null set `A`, `μ.comap ((↑) : ↥Aᶜ → X)` is doubling iff the doubling
inequality holds uniformly on `Aᶜ`. -/
theorem isDoublingMeasure_comap_iff_of_null [OpensMeasurableSpace X] (k : BallKind)
    {μ : Measure X} {A : Set X} (hs : MeasurableSet A) (hA : μ A = 0) :
    IsDoublingMeasure k (μ.comap ((↑) : ↥Aᶜ → X)) ↔
      ∃ C : ℝ, 1 < C ∧
        ∀ x ∉ A, ∀ r : ℝ, 0 < r →
          μ (ballOfKind k x (2 * r)) ≤ ENNReal.ofReal C * μ (ballOfKind k x r) := by
  have hcomp_eq : ∀ (x : ↥Aᶜ) (s : ℝ),
      (μ.comap ((↑) : ↥Aᶜ → X)) (ballOfKind k x s) = μ (ballOfKind k (x : X) s) := fun x s ↦ by
    have himg : ((↑) : ↥Aᶜ → X) '' (ballOfKind k x s) = ballOfKind k (x : X) s ∩ Aᶜ := by
      ext y; simp only [Set.mem_image, Subtype.exists, Set.mem_compl_iff, exists_and_right,
        exists_eq_right, Set.mem_inter_iff]
      refine ⟨fun ⟨hyA, hy⟩ ↦ ⟨?_, hyA⟩, fun ⟨hy, hyA⟩ ↦ ⟨hyA, ?_⟩⟩ <;>
        cases k <;> simpa only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
          Metric.mem_closedBall, Subtype.dist_eq] using hy
    rw [Measure.comap_apply _ Subtype.coe_injective
      (fun _ ht ↦ (MeasurableEmbedding.subtype_coe hs.compl).measurableSet_image.mpr ht) _
      (measurableSet_ballOfKind k x s), himg]
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    calc μ (ballOfKind k (x : X) s)
      _ ≤ μ (ballOfKind k (x : X) s ∩ Aᶜ ∪ A) := measure_mono fun y hy ↦ by
          by_cases hyA : y ∈ A <;> [exact Or.inr hyA; exact Or.inl ⟨hy, hyA⟩]
      _ ≤ μ (ballOfKind k (x : X) s ∩ Aᶜ) + μ A := measure_union_le _ _
      _ = μ (ballOfKind k (x : X) s ∩ Aᶜ) := by rw [hA, add_zero]
  exact ⟨fun ⟨C, hC1, hC⟩ ↦ ⟨C, hC1, fun x hx r hr ↦ by
      simpa only [hcomp_eq ⟨x, hx⟩] using hC ⟨x, hx⟩ r hr⟩,
    fun ⟨C, hC1, hC⟩ ↦ ⟨C, hC1, fun x r hr ↦ by
      simpa only [hcomp_eq x] using hC (x : X) x.2 r hr⟩⟩

/-- `IsDoublingMeasureAE k μ` iff there exists a measurable null set `A` such that
`μ.comap ((↑) : ↥Aᶜ → X)` is doubling. -/
theorem isDoublingMeasureAE_iff_comap [OpensMeasurableSpace X] (k : BallKind) (μ : Measure X) :
    IsDoublingMeasureAE k μ ↔
      ∃ A : Set X, MeasurableSet A ∧ μ A = 0 ∧
        IsDoublingMeasure k (μ.comap ((↑) : ↥Aᶜ → X)) :=
  ⟨fun ⟨A, hs, hA, hrest⟩ ↦ ⟨A, hs, hA, (isDoublingMeasure_comap_iff_of_null k hs hA).mpr hrest⟩,
   fun ⟨A, hs, hA, hcomp⟩ ↦ ⟨A, hs, hA, (isDoublingMeasure_comap_iff_of_null k hs hA).mp hcomp⟩⟩

/-- Witness: any Dirac measure `Measure.dirac x` on a metric space is doubling almost everywhere.
-/
theorem isDoublingMeasureAE_dirac (k : BallKind) {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (x : Y) : IsDoublingMeasureAE k (Measure.dirac x) := by
  refine ⟨({x} : Set Y)ᶜ, isClosed_singleton.isOpen_compl.measurableSet, ?_, 2, by norm_num, ?_⟩
  · rw [Measure.dirac_apply' x isClosed_singleton.isOpen_compl.measurableSet]; simp
  · intro y hy r hr
    obtain rfl : y = x := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hy
    rw [Measure.dirac_apply' y (measurableSet_ballOfKind k y (2 * r)),
      Measure.dirac_apply' y (measurableSet_ballOfKind k y r),
      Set.indicator_of_mem (mem_ballOfKind_self k y (by positivity)),
      Set.indicator_of_mem (mem_ballOfKind_self k y hr)]; simp [ENNReal.ofReal_ofNat]

/-- Witness: on any nontrivial metric space with open sets measurable, `Measure.dirac x` is not
doubling. -/
theorem not_isDoublingMeasure_dirac (k : BallKind) {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [Nontrivial Y] (x : Y) : ¬ IsDoublingMeasure k (Measure.dirac x) := by
  rintro ⟨C, _, hC⟩; obtain ⟨y, hyx⟩ := exists_ne x; have hd : 0 < dist x y := dist_pos.mpr hyx.symm
  let r : ℝ := 2 * dist x y / 3; have hr : 0 < r := by dsimp [r]; positivity
  have hnot : x ∉ ballOfKind k y r := by
    cases k <;> simp only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
      Metric.mem_closedBall, not_lt, not_le, r] <;> linarith
  have hmem : x ∈ ballOfKind k y (2 * r) := by
    cases k <;> simp only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
      Metric.mem_closedBall, r] <;> linarith
  have h0 : Measure.dirac x (ballOfKind k y r) = 0 := by
    rw [Measure.dirac_apply' x (measurableSet_ballOfKind k y r), Set.indicator_of_notMem hnot]
  have h1 : Measure.dirac x (ballOfKind k y (2 * r)) = 1 := by
    rw [Measure.dirac_apply' x (measurableSet_ballOfKind k y (2 * r)), Set.indicator_of_mem hmem,
      Pi.one_apply]
  have hle := hC y r hr; rw [h0, h1, mul_zero] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

/-- Linear Lebesgue measure supported on the `x`-axis of `ℝ²`. -/
noncomputable def xAxisMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.map (fun t : ℝ ↦ !₂[t, 0]) volume

private lemma continuous_xAxisEmbed :
    Continuous (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop

/-- `xAxisMeasure` is `τ`-additive. -/
theorem isTauAdditive_xAxisMeasure : IsTauAdditive xAxisMeasure := inferInstance

/-- `xAxisMeasure` is finite on bounded sets. -/
theorem isFiniteMeasureOnBounded_xAxisMeasure : IsFiniteMeasureOnBounded xAxisMeasure := by
  refine ⟨fun s hs ↦ ?_⟩; rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩; · simp
  obtain ⟨R, hR⟩ := hs.subset_closedBall x₀
  calc xAxisMeasure s
    _ ≤ xAxisMeasure (Metric.closedBall x₀ R) := measure_mono hR
    _ = volume ((fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
          Metric.closedBall x₀ R) :=
        Measure.map_apply continuous_xAxisEmbed.measurable Metric.isClosed_closedBall.measurableSet
    _ ≤ volume (Set.Icc (x₀ 0 - max R 0) (x₀ 0 + max R 0)) := by
        refine measure_mono fun t ht ↦ ?_
        have hdist : dist (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) x₀ ≤ R :=
          Metric.mem_closedBall.mp ht
        have hdsq := euclid2_dist_sq (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) x₀
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdsq
        have h0 : |t - x₀ 0| ≤ R := (sq_le_sq₀ (abs_nonneg _) (dist_nonneg.trans hdist)).mp (by
          rw [sq_abs]
          have h1 : (t - x₀ 0) ^ 2 ≤ dist (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) x₀ ^ 2 := by
            rw [hdsq]; linarith [sq_nonneg ((0 : ℝ) - x₀ 1)]
          exact h1.trans ((sq_le_sq₀ dist_nonneg (dist_nonneg.trans hdist)).mpr hdist))
        exact ⟨by linarith [(abs_le.mp h0).1, le_max_left R 0],
          by linarith [(abs_le.mp h0).2, le_max_left R 0]⟩
    _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

/-- `xAxisMeasure` is nonzero. -/
theorem xAxisMeasure_ne_zero : xAxisMeasure ≠ 0 := by
  intro h0; have h1 : xAxisMeasure (Metric.closedBall 0 1) = 0 := by rw [h0]; rfl
  rw [xAxisMeasure, Measure.map_apply continuous_xAxisEmbed.measurable
    Metric.isClosed_closedBall.measurableSet] at h1
  have hpre : Set.Icc (-1 : ℝ) 1 ⊆
      (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))) ⁻¹' Metric.closedBall 0 1 := by
    intro t ht; rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, ← sq_abs t]
    exact by simpa only [one_pow] using (sq_le_sq₀ (abs_nonneg t) zero_le_one).mpr (abs_le.mpr ht)
  have hpos : (0 : ℝ≥0∞) < volume (Set.Icc (-1 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
  exact hpos.ne' (le_antisymm ((measure_mono hpre).trans h1.le) zero_le)

/-- `xAxisMeasure` is doubling almost everywhere. -/
theorem isDoublingMeasureAE_xAxisMeasure (k : BallKind) : IsDoublingMeasureAE k xAxisMeasure := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≠ 0}
  have hA_meas : MeasurableSet A :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
      continuous_const).isOpen_compl.measurableSet
  have hA_null : xAxisMeasure A = 0 := by
    rw [xAxisMeasure, Measure.map_apply continuous_xAxisEmbed.measurable hA_meas]
    have hpre : (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))) ⁻¹' A = ∅ := by ext t; simp [A]
    rw [hpre, measure_empty]
  refine ⟨A, hA_meas, hA_null, 2, by norm_num, fun p hp r hr ↦ ?_⟩
  have hp1 : p 1 = 0 := by simpa only [A, Set.mem_ofPred_eq, not_not] using hp
  have hdist_eq : ∀ t : ℝ, dist (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) p = |t - p 0| := fun t ↦
    (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (by rw [euclid2_dist_sq]; simp [hp1, sq_abs])
  have hball_vol : ∀ s : ℝ,
      xAxisMeasure (ballOfKind k p s) = ENNReal.ofReal (2 * s) := fun s ↦ by
    rw [xAxisMeasure, Measure.map_apply continuous_xAxisEmbed.measurable
      (measurableSet_ballOfKind k p s)]
    cases k
    · rw [show (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
          ballOfKind .openBall p s = Set.Ioo (p 0 - s) (p 0 + s) by
        ext t; simp only [Set.mem_preimage, ballOfKind_openBall, Metric.mem_ball, hdist_eq t,
          abs_sub_lt_iff, Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩, Real.volume_Ioo]; congr 1; ring
    · rw [show (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
          ballOfKind .closedBall p s = Set.Icc (p 0 - s) (p 0 + s) by
        ext t; simp only [Set.mem_preimage, ballOfKind_closedBall, Metric.mem_closedBall,
          hdist_eq t, abs_sub_le_iff, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩, Real.volume_Icc]; congr 1; ring
  rw [hball_vol (2 * r), hball_vol r, ← ENNReal.ofReal_mul (by norm_num)]

/-- `xAxisMeasure` is not doubling globally. -/
theorem not_isDoublingMeasure_xAxisMeasure (k : BallKind) : ¬ IsDoublingMeasure k xAxisMeasure := by
  rintro ⟨C, _, hC⟩; let p : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]; let r : ℝ := 2 / 3
  have hr : 0 < r := by norm_num
  have h0 : xAxisMeasure (ballOfKind k p r) = 0 := by
    rw [xAxisMeasure, Measure.map_apply continuous_xAxisEmbed.measurable
      (measurableSet_ballOfKind k p r),
      show (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))) ⁻¹' ballOfKind k p r = ∅ by
        ext t; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        have h : 1 ≤ dist (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) p :=
          (sq_le_sq₀ zero_le_one dist_nonneg).mp (by
            rw [euclid2_dist_sq]; simp [p]; linarith [sq_nonneg t])
        cases k <;> simp only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
          Metric.mem_closedBall, not_lt, not_le, r] at * <;> linarith, measure_empty]
  have h1 : (1 : ℝ≥0∞) ≤ xAxisMeasure (ballOfKind k p (2 * r)) := by
    rw [xAxisMeasure, Measure.map_apply continuous_xAxisEmbed.measurable
      (measurableSet_ballOfKind k p (2 * r))]
    have hpre : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆
        (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))) ⁻¹' ballOfKind k p (2 * r) := by
      intro t ht
      have hdsq : dist (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) p ^ 2 = t ^ 2 + 1 := by
        rw [euclid2_dist_sq]; simp [p]
      have ht_sq : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg t) (by norm_num)).mpr
          (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      exact ball_subset_ballOfKind k p (2 * r) (Metric.mem_ball.mpr
        ((sq_lt_sq₀ dist_nonneg (by norm_num [r])).mp (by rw [hdsq]; dsimp only [r]; linarith)))
    rw [← show volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 1 by rw [Real.volume_Icc]; norm_num]
    exact measure_mono hpre
  have hle := hC p r hr; rw [h0, mul_zero] at hle
  exact one_ne_zero (le_antisymm (h1.trans hle) zero_le)

end DoublingMeasures

/-! ### 4. Repaired `Corollary \ref{doub}` and Compiled-Source Erratum Counterexample -/

section CorollaryDoub

private lemma doubling_iterate {k : BallKind} {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {t : ℝ} {C : ℝ≥0∞} {x : X}
    (hx : ∀ r : ℝ, 0 < r → μ (ballOfKind k x (t * r)) ≤ C * μ (ballOfKind k x r))
    (ht : 0 < t) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    μ (ballOfKind k x (t ^ m * r)) ≤ C ^ m * μ (ballOfKind k x r) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    calc μ (ballOfKind k x (t ^ (m + 1) * r))
      _ = μ (ballOfKind k x (t * (t ^ m * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ C * μ (ballOfKind k x (t ^ m * r)) := hx (t ^ m * r) (mul_pos (pow_pos ht m) hr)
      _ ≤ C * (C ^ m * μ (ballOfKind k x r)) := mul_le_mul_right (ih hr) C
      _ = C ^ (m + 1) * μ (ballOfKind k x r) := by rw [pow_succ', mul_assoc]

private lemma isDoublingMeasureAE_imp_uniform_linfty {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {k : BallKind} {μ : Measure X}
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] (hdoub : IsDoublingMeasureAE k μ) :
    ∀ t : ℝ, 1 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ f : Lp ℝ ∞ μ,
      MemLp (modifiedAverage k μ t r f) ∞ μ ∧
        eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ ENNReal.ofReal C * eLpNorm f ∞ μ := by
  obtain ⟨A, -, hA, C₀, hC₀_gt, hC₀⟩ := hdoub; intro t ht; let m : ℕ := Nat.ceil (Real.logb 2 t)
  have ht_le : t ≤ (2 : ℝ) ^ m := by
    simpa only [Real.rpow_natCast] using
      (Real.rpow_logb zero_lt_two (by norm_num) (zero_lt_one.trans ht)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
  let C : ℝ := C₀ ^ m; have hC_nn : 0 ≤ C := pow_nonneg (zero_le_one.trans hC₀_gt.le) m
  let Cnn : ℝ≥0 := ⟨C, hC_nn⟩; refine ⟨C, hC_nn, fun r hr f ↦ ?_⟩
  have hCnn_eq : (Cnn : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_eq_coe_nnreal hC_nn).symm
  have hess : eLpNormEssSup (ballMeasureRatio k μ t r) μ ≤ Cnn := by
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have haeA : ∀ᵐ x ∂μ, x ∉ A := by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hA
    filter_upwards [haeA] with x hxA; rw [eNorm_eq_self, ballMeasureRatio_def]
    have hiter := doubling_iterate (x := x) (fun s hs ↦ hC₀ x hxA s hs) zero_lt_two m hr
    rw [show (ENNReal.ofReal C₀) ^ m = (Cnn : ℝ≥0∞) by
      rw [hCnn_eq, ← ENNReal.ofReal_pow (zero_le_one.trans hC₀_gt.le)]] at hiter
    exact ENNReal.div_le_of_le_mul ((measure_mono (ballOfKind_mono k x
      (mul_le_mul_of_nonneg_right ht_le hr.le))).trans hiter)
  simpa only [hCnn_eq] using
    (linfty_bound_iff_ballMeasureRatio_essSup_le k μ hr Cnn).mpr hess f

private noncomputable def ratSeqStep (r : ℝ) (hr : 0 < r) (n : ℕ)
    (prev : {q : ℚ // 0 < q ∧ (q : ℝ) < r}) :
    {q : ℚ // max (prev.1 : ℝ) (r - r / ((n : ℝ) + 2)) < (q : ℝ) ∧ 0 < q ∧ (q : ℝ) < r} :=
  let ex := exists_rat_btwn (max_lt prev.2.2
    (sub_lt_self r (div_pos hr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two))))
  ⟨ex.choose, ex.choose_spec.1, Rat.cast_pos.mp ((Rat.cast_pos.mpr prev.2.1).trans_le
    (le_max_left _ _) |>.trans ex.choose_spec.1), ex.choose_spec.2⟩

private lemma uniform_linfty_exists_imp_isDoublingMeasureAE {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {k : BallKind} {μ : Measure X}
    [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ]
    (h : ∃ t : ℝ, 1 < t ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ f : Lp ℝ ∞ μ,
      MemLp (modifiedAverage k μ t r f) ∞ μ ∧
        eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ ENNReal.ofReal C * eLpNorm f ∞ μ) :
    IsDoublingMeasureAE k μ := by
  obtain ⟨t, ht, C, hC, hbound⟩ := h; let Cnn : ℝ≥0 := ⟨C, hC⟩
  have hCnn_eq : (Cnn : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_eq_coe_nnreal hC).symm
  have hess_q : ∀ q : {q : ℚ // 0 < q}, eLpNormEssSup (ballMeasureRatio k μ t (q.1 : ℝ)) μ ≤ Cnn :=
    fun q ↦ (linfty_bound_iff_ballMeasureRatio_essSup_le k μ
      (Rat.cast_pos.mpr q.2) Cnn).mp fun f ↦ by
        rw [hCnn_eq]; exact hbound (q.1 : ℝ) (Rat.cast_pos.mpr q.2) f
  let N : {q : ℚ // 0 < q} → Set X :=
    fun q ↦ {x : X | (Cnn : ℝ≥0∞) < ballMeasureRatio k μ t (q.1 : ℝ) x}
  have hN_null : ∀ q, μ (N q) = 0 := fun q ↦ by
    have hae : ∀ᵐ x ∂μ, ballMeasureRatio k μ t (q.1 : ℝ) x ≤ Cnn :=
      (ae_le_eLpNormEssSup (f := ballMeasureRatio k μ t (q.1 : ℝ)) (μ := μ)).mono fun x hx ↦ by
        rw [eNorm_eq_self] at hx; exact hx.trans (hess_q q)
    exact measure_mono_null (fun x hx ↦ by simpa only [N, Set.mem_ofPred_eq, not_le] using hx)
      (ae_iff.mp hae)
  let A : Set X := μ.supportᶜ ∪ ⋃ q : {q : ℚ // 0 < q}, N q
  have hA_meas : MeasurableSet A :=
    Measure.isClosed_support.isOpen_compl.measurableSet.union (MeasurableSet.iUnion fun q ↦
      measurableSet_lt measurable_const (measurable_ballMeasureRatio k μ t (q.1 : ℝ)))
  have hA_null : μ A = 0 :=
    measure_union_null (IsTauAdditive.measure_compl_support μ) (measure_iUnion_null hN_null)
  have hstep_t : ∀ x ∉ A, ∀ r : ℝ, 0 < r →
      μ (ballOfKind k x (t * r)) ≤ (Cnn : ℝ≥0∞) * μ (ballOfKind k x r) := fun x hxA r hr ↦ by
    have hx_supp : x ∈ μ.support := by by_contra hns; exact hxA (Or.inl hns)
    have hx_rat : ∀ q : ℚ, 0 < q →
        μ (ballOfKind k x (t * (q : ℝ))) ≤ (Cnn : ℝ≥0∞) * μ (ballOfKind k x (q : ℝ)) := by
      intro q hq
      have hratio : ballMeasureRatio k μ t (q : ℝ) x ≤ Cnn :=
        not_lt.mp fun hxN ↦ hxA (Or.inr (mem_iUnion.mpr ⟨⟨q, hq⟩, hxN⟩))
      rw [ballMeasureRatio_def] at hratio
      exact (ENNReal.div_le_iff_le_mul
        (Or.inl (measure_ballOfKind_pos k μ hx_supp (Rat.cast_pos.mpr hq)).ne')
        (Or.inl (measure_ballOfKind_ne_top k μ x (q : ℝ)))).mp hratio
    cases k
    · let q0 : ℚ := (exists_rat_btwn hr).choose
      have hq0 : (0 : ℝ) < (q0 : ℝ) ∧ (q0 : ℝ) < r := (exists_rat_btwn hr).choose_spec
      let seq : ℕ → {q : ℚ // 0 < q ∧ (q : ℝ) < r} :=
        Nat.rec ⟨q0, Rat.cast_pos.mp hq0.1, hq0.2⟩ fun n p ↦
          let s := ratSeqStep r hr n p; ⟨s.1, s.2.2⟩
      have hseq_mono : Monotone (fun n ↦ (seq n).1) := monotone_nat_of_le_succ fun n ↦
        Rat.cast_le.mp ((le_max_left _ _).trans_lt (ratSeqStep r hr n (seq n)).2.1).le
      have hlow_tend : Tendsto (fun n : ℕ ↦ r - r / ((n : ℝ) + 1)) atTop (𝓝 r) := by
        have hsub : Tendsto (fun n : ℕ ↦ r - r / ((n : ℝ) + 1)) atTop (𝓝 (r - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa only [sub_zero] using hsub
      have hseq_tend : Tendsto (fun n ↦ ((seq n).1 : ℝ)) atTop (𝓝 r) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_
          (Eventually.of_forall fun n ↦ (seq n).2.2.le)
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn) with ⟨m, rfl⟩
        have h1 := (le_max_right ((seq m).1 : ℝ) (r - r / ((m : ℝ) + 2))).trans_lt
          (ratSeqStep r hr m (seq m)).2.1
        rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
        exact (by simpa [seq] using h1.le : r - r / ((m : ℝ) + 2) ≤ ((seq (m + 1)).1 : ℝ))
      have hUnion : Metric.ball x (t * r) = ⋃ n : ℕ, Metric.ball x (t * ((seq n).1 : ℝ)) := by
        ext y; simp only [Metric.mem_ball, mem_iUnion]; constructor
        · intro hy
          obtain ⟨n, hn⟩ := ((tendsto_order.mp hseq_tend).1 (dist y x / t)
            ((div_lt_iff₀ (zero_lt_one.trans ht)).mpr (mul_comm t r ▸ hy))).exists
          exact ⟨n, mul_comm ((seq n).1 : ℝ) t ▸ (div_lt_iff₀ (zero_lt_one.trans ht)).mp hn⟩
        · rintro ⟨n, hn⟩; exact hn.trans (mul_lt_mul_of_pos_left (seq n).2.2 (zero_lt_one.trans ht))
      have hball_mono : Monotone fun n : ℕ ↦ Metric.ball x (t * ((seq n).1 : ℝ)) := fun i j hij ↦
        Metric.ball_subset_ball (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (hseq_mono hij))
          (zero_lt_one.trans ht).le)
      rw [ballOfKind_openBall, hUnion, hball_mono.measure_iUnion]
      refine iSup_le fun n ↦ (hx_rat (seq n).1 (seq n).2.1).trans ?_; gcongr; exact (seq n).2.2.le
    · let qex (n : ℕ) : ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < r + ((n : ℝ) + 1)⁻¹ :=
        exists_rat_btwn (lt_add_of_pos_right r (inv_pos.mpr
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)))
      let qseq : ℕ → ℚ := fun n ↦ (qex n).choose
      have hq_spec (n : ℕ) := (qex n).choose_spec
      have hq_tend : Tendsto (fun n : ℕ ↦ (qseq n : ℝ)) atTop (𝓝[>] r) := by
        rw [tendsto_nhdsWithin_iff]
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [add_zero] using tendsto_const_nhds.add hinv)
          (fun n ↦ (hq_spec n).1.le) (fun n ↦ (hq_spec n).2.le),
          Eventually.of_forall fun n ↦ (hq_spec n).1⟩
      have hmul_tend : Tendsto (fun n : ℕ ↦ (Cnn : ℝ≥0∞) * μ (Metric.closedBall x (qseq n : ℝ)))
          atTop (𝓝 ((Cnn : ℝ≥0∞) * μ (Metric.closedBall x r))) :=
        ENNReal.Tendsto.const_mul ((tendsto_measure_closedBall_nhdsGT μ
          (fun y s ↦ measure_ballOfKind_lt_top .closedBall μ y s)
          (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet) x r).comp hq_tend)
          (Or.inr ENNReal.coe_ne_top)
      refine ge_of_tendsto hmul_tend (Eventually.of_forall fun n ↦ ?_)
      exact (measure_mono (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
        (hq_spec n).1.le (zero_lt_one.trans ht).le))).trans
        (hx_rat (qseq n) (Rat.cast_pos.mp (hr.trans (hq_spec n).1)))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) ht; let C' : ℝ := max 2 ((Cnn : ℝ) ^ m)
  refine ⟨A, hA_meas, hA_null, C', by linarith [le_max_left (2 : ℝ) ((Cnn : ℝ) ^ m)],
    fun x hx r hr ↦ ?_⟩
  have hC_le : (Cnn : ℝ≥0∞) ^ m ≤ ENNReal.ofReal C' := by
    rw [show (Cnn : ℝ≥0∞) ^ m = ENNReal.ofReal ((Cnn : ℝ) ^ m) by
      rw [ENNReal.ofReal_pow Cnn.coe_nonneg, ENNReal.ofReal_coe_nnreal]]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact ((measure_mono (ballOfKind_mono k x (mul_le_mul_of_nonneg_right hm.le hr.le))).trans
    (doubling_iterate (hstep_t x hx) (zero_lt_one.trans ht) m hr)).trans (by gcongr)

/-- Almost-everywhere doubling characterization: `μ` is doubling a.e. iff for every `t > 1`,
`A_{t, r, μ}` is bounded on `L^∞(μ)` uniformly in `r > 0`. -/
theorem corollary_doub_repaired (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] :
    IsDoublingMeasureAE k μ ↔
      ∀ t : ℝ, 1 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ f : Lp ℝ ∞ μ,
        MemLp (modifiedAverage k μ t r f) ∞ μ ∧
          eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ ENNReal.ofReal C * eLpNorm f ∞ μ :=
  ⟨fun h ↦ isDoublingMeasureAE_imp_uniform_linfty h,
   fun h ↦ uniform_linfty_exists_imp_isDoublingMeasureAE ⟨2, by norm_num, h 2 (by norm_num)⟩⟩

/-- Single-parameter almost-everywhere doubling characterization: `μ` is doubling a.e. iff for
some `t > 1`, `A_{t, r, μ}` is bounded on `L^∞(μ)` uniformly in `r > 0`. -/
theorem corollary_doub_repaired_exists (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] :
    IsDoublingMeasureAE k μ ↔
      ∃ t : ℝ, 1 < t ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ f : Lp ℝ ∞ μ,
        MemLp (modifiedAverage k μ t r f) ∞ μ ∧
          eLpNorm (modifiedAverage k μ t r f) ∞ μ ≤ ENNReal.ofReal C * eLpNorm f ∞ μ :=
  ⟨fun h ↦ ⟨2, by norm_num, isDoublingMeasureAE_imp_uniform_linfty h 2 (by norm_num)⟩,
   uniform_linfty_exists_imp_isDoublingMeasureAE⟩

/-- Counterexample measure `∑_{n ≥ 0} 2^{(n+1)^2} δ_{3^{n+1}}` on `ℝ` showing that non-uniform
`L^∞` boundedness at each fixed `(t, r)` does not imply almost-everywhere doubling. -/
noncomputable def expDiracMeasure : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ ((n + 1) ^ 2)) • Measure.dirac ((3 : ℝ) ^ (n + 1))

private lemma expDiracMeasure_apply (s : Set ℝ) :
    expDiracMeasure s =
      ∑' n : ℕ, ((2 : ℝ≥0∞) ^ ((n + 1) ^ 2)) * s.indicator 1 ((3 : ℝ) ^ (n + 1)) := by
  rw [expDiracMeasure, Measure.sum_apply_of_countable]; simp [smul_apply, smul_eq_mul]

/-- `expDiracMeasure` is `τ`-additive. -/
theorem isTauAdditive_expDiracMeasure : IsTauAdditive expDiracMeasure := inferInstance

private lemma nat_add_one_le_three_pow (n : ℕ) : n + 1 ≤ 3 ^ (n + 1) := by
  induction n with | zero => norm_num | succ m ih =>
    have : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ 3 (m + 1)]; omega

/-- `expDiracMeasure` is finite on bounded sets. -/
theorem isFiniteMeasureOnBounded_expDiracMeasure : IsFiniteMeasureOnBounded expDiracMeasure := by
  refine ⟨fun s hs ↦ ?_⟩; rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩; · simp
  obtain ⟨R, hR⟩ := hs.subset_closedBall x₀
  have hsupp : ∀ n : ℕ, n ∉ Finset.range (Nat.floor (|x₀| + max R 0) + 1) →
      ((2 : ℝ≥0∞) ^ ((n + 1) ^ 2)) * s.indicator 1 ((3 : ℝ) ^ (n + 1)) = 0 := by
    intro n hn; by_cases hmem : (3 : ℝ) ^ (n + 1) ∈ s
    · exfalso; apply hn
      have hdist : dist ((3 : ℝ) ^ (n + 1)) x₀ ≤ R := Metric.mem_closedBall.mp (hR hmem)
      rw [Real.dist_eq] at hdist
      have hpow_le : (3 : ℝ) ^ (n + 1) ≤ |x₀| + max R 0 := by
        linarith [(abs_le.mp hdist).2, le_abs_self x₀, le_max_left R 0]
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        ((by exact_mod_cast Nat.le_of_succ_le (nat_add_one_le_three_pow n) :
          (n : ℝ) ≤ (3 : ℝ) ^ (n + 1)).trans hpow_le)))
    · rw [Set.indicator_of_notMem hmem, mul_zero]
  rw [expDiracMeasure_apply, tsum_eq_sum hsupp]
  refine ENNReal.sum_lt_top.mpr fun n _ ↦ ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
    (by by_cases hmem : (3 : ℝ) ^ (n + 1) ∈ s <;> simp [hmem])

/-- `expDiracMeasure` is nonzero. -/
theorem expDiracMeasure_ne_zero : expDiracMeasure ≠ 0 := by
  intro h0; have h1 : expDiracMeasure {(3 : ℝ) ^ 1} = 0 := by rw [h0]; rfl
  have hle : (2 : ℝ≥0∞) ^ (1 ^ 2) ≤ expDiracMeasure {(3 : ℝ) ^ 1} := by
    rw [expDiracMeasure_apply]; exact le_trans (by simp) (le_tsum (f := fun n : ℕ ↦
      ((2 : ℝ≥0∞) ^ ((n + 1) ^ 2)) * ({(3 : ℝ) ^ 1} : Set ℝ).indicator 1 ((3 : ℝ) ^ (n + 1))) 0)
  rw [h1] at hle; norm_num at hle

private lemma dist_three_pow_ge {m n : ℕ} (hne : m ≠ n) :
    2 * (3 : ℝ) ^ n ≤ dist ((3 : ℝ) ^ (m + 1)) ((3 : ℝ) ^ (n + 1)) := by
  rw [Real.dist_eq]; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    exact (by rw [pow_succ _ n]; linarith :
      2 * (3 : ℝ) ^ n ≤ -((3 : ℝ) ^ (m + 1) - (3 : ℝ) ^ (n + 1))).trans (neg_le_abs _)
  · have hm : (3 : ℝ) ^ (n + 2) ≤ (3 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3n : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
    exact (by rw [pow_succ _ (n + 1), pow_succ _ n] at *; linarith :
      2 * (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (m + 1) - (3 : ℝ) ^ (n + 1)).trans (le_abs_self _)

/-- For every fixed `t > 1` and `r > 0`, `A_{t, r, expDiracMeasure}` is bounded on
`L^∞(expDiracMeasure)` (for both open and closed balls). -/
theorem expDiracMeasure_linfty_bounded (k : BallKind) {t r : ℝ} (ht : 1 < t) (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ f : Lp ℝ ∞ expDiracMeasure,
      MemLp (modifiedAverage k expDiracMeasure t r f) ∞ expDiracMeasure ∧
        eLpNorm (modifiedAverage k expDiracMeasure t r f) ∞ expDiracMeasure ≤
          C * eLpNorm f ∞ expDiracMeasure := by
  have htau : IsTauAdditive expDiracMeasure := isTauAdditive_expDiracMeasure
  have hfin : IsFiniteMeasureOnBounded expDiracMeasure := isFiniteMeasureOnBounded_expDiracMeasure
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (t * r) (by norm_num : (1 : ℝ) < 3)
  have hmass_ge : ∀ n : ℕ, (2 : ℝ≥0∞) ^ ((n + 1) ^ 2) ≤
      expDiracMeasure (ballOfKind k ((3 : ℝ) ^ (n + 1)) r) := fun n ↦ by
    rw [expDiracMeasure_apply]
    refine le_trans (by simp [Set.indicator_of_mem (mem_ballOfKind_self k _ hr)])
      (le_tsum (f := fun m : ℕ ↦ ((2 : ℝ≥0∞) ^ ((m + 1) ^ 2)) *
        (ballOfKind k ((3 : ℝ) ^ (n + 1)) r).indicator 1 ((3 : ℝ) ^ (m + 1))) n)
  have hratio_one : ∀ n : ℕ, N ≤ n →
      ballMeasureRatio k expDiracMeasure t r ((3 : ℝ) ^ (n + 1)) = 1 := fun n hn ↦ by
    have h3n : t * r < 2 * (3 : ℝ) ^ n := by
      have hpow : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      linarith
    have hsingle : ∀ s : ℝ, 0 < s → s ≤ t * r →
        expDiracMeasure (ballOfKind k ((3 : ℝ) ^ (n + 1)) s) = (2 : ℝ≥0∞) ^ ((n + 1) ^ 2) := by
      intro s hs hst; rw [expDiracMeasure_apply, tsum_eq_single n]
      · simp [Set.indicator_of_mem (mem_ballOfKind_self k _ hs)]
      · intro m hm
        have hnot : (3 : ℝ) ^ (m + 1) ∉ ballOfKind k ((3 : ℝ) ^ (n + 1)) s := by
          have hd : s < dist ((3 : ℝ) ^ (m + 1)) ((3 : ℝ) ^ (n + 1)) :=
            (hst.trans_lt h3n).trans_le (dist_three_pow_ge hm)
          cases k <;> simp only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
            Metric.mem_closedBall, not_lt, not_le] <;> linarith
        rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [ballMeasureRatio_def, hsingle (t * r) (mul_pos (zero_lt_one.trans ht) hr) le_rfl,
      hsingle r hr (le_mul_of_one_le_left hr.le ht.le),
      ENNReal.div_self (pow_ne_zero _ (by norm_num)) (ENNReal.pow_lt_top (by norm_num)).ne]
  let Mfin : Finset ℝ≥0∞ :=
    (Finset.range N).image fun n ↦ ballMeasureRatio k expDiracMeasure t r ((3 : ℝ) ^ (n + 1))
  let M : ℝ≥0 := (max 1 (Mfin.sup id)).toNNReal
  have hsup_lt : max 1 (Mfin.sup id) < ⊤ := by
    refine max_lt ENNReal.one_lt_top ((Finset.sup_lt_iff WithTop.top_pos).mpr fun _ hmem ↦ ?_)
    rcases Finset.mem_image.mp hmem with ⟨n, _, rfl⟩; rw [ballMeasureRatio_def]
    exact ENNReal.div_lt_top (measure_ballOfKind_lt_top k expDiracMeasure _ _).ne
      (lt_of_lt_of_le (ENNReal.pow_pos (by norm_num) _) (hmass_ge n)).ne'
  refine ⟨M, (linfty_bound_iff_ballMeasureRatio_essSup_le k expDiracMeasure
    hr M).mpr (eLpNormEssSup_le_of_ae_eNorm_bound ?_)⟩
  have hae_pts : ∀ᵐ x ∂expDiracMeasure, ∃ n : ℕ, x = (3 : ℝ) ^ (n + 1) := by
    rw [ae_iff, expDiracMeasure_apply]; simp
  filter_upwards [hae_pts] with x hx; rcases hx with ⟨n, rfl⟩
  rw [eNorm_eq_self, show (M : ℝ≥0∞) = max 1 (Mfin.sup id) from ENNReal.coe_toNNReal hsup_lt.ne]
  by_cases hn : N ≤ n
  · rw [hratio_one n hn]; exact le_max_left 1 _
  · push Not at hn
    have hsup_mem : ballMeasureRatio k expDiracMeasure t r ((3 : ℝ) ^ (n + 1)) ≤ Mfin.sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))
    exact hsup_mem.trans (le_max_right 1 _)

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with | zero => simp | succ m _ => have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega

/-- `expDiracMeasure` is not doubling almost everywhere (for either open or closed balls). -/
theorem not_isDoublingMeasureAE_expDiracMeasure (k : BallKind) :
    ¬ IsDoublingMeasureAE k expDiracMeasure := by
  rintro ⟨A, _, hA, C, hC1, hC⟩
  have hnotA : ∀ n : ℕ, (3 : ℝ) ^ (n + 1) ∉ A := fun n hnA ↦ by
    have hle : (2 : ℝ≥0∞) ^ ((n + 1) ^ 2) ≤ expDiracMeasure A := by
      rw [expDiracMeasure_apply]
      exact le_trans (by simp [Set.indicator_of_mem hnA]) (le_tsum (f := fun m : ℕ ↦
        ((2 : ℝ≥0∞) ^ ((m + 1) ^ 2)) * A.indicator 1 ((3 : ℝ) ^ (m + 1))) n)
    rw [hA] at hle; exact (ENNReal.pow_pos (by norm_num) _).not_ge hle
  let n : ℕ := Nat.ceil C; let x : ℝ := (3 : ℝ) ^ (n + 1); let r : ℝ := (3 / 2 : ℝ) * x
  have hdoub := hC x (hnotA n) r (by dsimp [r, x]; positivity)
  have hlow : (2 : ℝ≥0∞) ^ ((n + 2) ^ 2) ≤ expDiracMeasure (ballOfKind k x (2 * r)) := by
    have hmem : (3 : ℝ) ^ (n + 2) ∈ ballOfKind k x (2 * r) := by
      refine ball_subset_ballOfKind k x (2 * r) (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (by omega)))]
      dsimp only [r, x]; rw [pow_succ _ (n + 1)]
      linarith [show (0 : ℝ) < (3 : ℝ) ^ (n + 1) by positivity]
    rw [expDiracMeasure_apply]
    exact le_trans (by simp [Set.indicator_of_mem hmem]) (le_tsum (f := fun m : ℕ ↦
      ((2 : ℝ≥0∞) ^ ((m + 1) ^ 2)) *
        (ballOfKind k x (2 * r)).indicator 1 ((3 : ℝ) ^ (m + 1))) (n + 1))
  have hup : expDiracMeasure (ballOfKind k x r) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ ((n + 1) ^ 2) := by
    have hsupp : ∀ m : ℕ, m ∉ Finset.range (n + 1) →
        ((2 : ℝ≥0∞) ^ ((m + 1) ^ 2)) * (ballOfKind k x r).indicator 1 ((3 : ℝ) ^ (m + 1)) = 0 := by
      intro m hm; have hmn : n + 1 ≤ m := Nat.not_lt.mp (Finset.mem_range.not.mp hm)
      have hnot : (3 : ℝ) ^ (m + 1) ∉ ballOfKind k x r := by
        have hd : r < dist ((3 : ℝ) ^ (m + 1)) x := by
          rw [Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (by omega)))]
          have hm_ge : (3 : ℝ) ^ (n + 2) ≤ (3 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          dsimp only [r, x]; rw [pow_succ _ (n + 1)] at hm_ge
          linarith [show (0 : ℝ) < (3 : ℝ) ^ (n + 1) by positivity]
        cases k <;> simp only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
          Metric.mem_closedBall, not_lt, not_le] <;> linarith
      rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [expDiracMeasure_apply, tsum_eq_sum hsupp]
    calc ∑ m ∈ Finset.range (n + 1),
          ((2 : ℝ≥0∞) ^ ((m + 1) ^ 2)) * (ballOfKind k x r).indicator 1 ((3 : ℝ) ^ (m + 1))
      _ ≤ ∑ _m ∈ Finset.range (n + 1), (2 : ℝ≥0∞) ^ ((n + 1) ^ 2) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hpow : (2 : ℝ≥0∞) ^ ((m + 1) ^ 2) ≤ (2 : ℝ≥0∞) ^ ((n + 1) ^ 2) :=
            pow_le_pow_right₀ (by norm_num)
              (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Finset.mem_range.mp hm)) 2)
          simpa only [mul_one] using mul_le_mul' hpow (indicator_one_le _ _)
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ ((n + 1) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcomb : (2 : ℝ≥0∞) ^ ((n + 2) ^ 2) ≤
      ENNReal.ofReal C * (((n + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ ((n + 1) ^ 2)) :=
    hlow.trans (hdoub.trans (by gcongr))
  rw [show (n + 2) ^ 2 = (2 * n + 3) + (n + 1) ^ 2 by ring, pow_add, ← mul_assoc] at hcomb
  have hcancel := (ENNReal.mul_le_mul_iff_left (pow_ne_zero _ (by norm_num))
    (ENNReal.pow_lt_top (by norm_num)).ne).mp hcomb
  have hC_nn : 0 ≤ C := zero_le_one.trans hC1.le
  have hreal : (2 : ℝ) ^ (2 * n + 3) ≤ C * ((n : ℝ) + 1) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (by positivity))).mp (by
      rw [ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_one,
        ENNReal.ofReal_natCast]; simpa only [Nat.cast_add, Nat.cast_one] using hcancel)
  have hpow_le1 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast nat_add_one_le_two_pow n
  have hC_lt : C < (2 : ℝ) ^ (n + 3) := by
    have hceil : C ≤ (n : ℝ) := Nat.le_ceil C
    have h2n_lt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 3) := by
      rw [pow_add]; linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    linarith
  have hstrict : C * ((n : ℝ) + 1) < (2 : ℝ) ^ (2 * n + 3) := calc
    C * ((n : ℝ) + 1) ≤ C * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow_le1 hC_nn
    _ < (2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hC_lt (by positivity)
    _ = (2 : ℝ) ^ (2 * n + 3) := by rw [← pow_add, show n + 3 + n = 2 * n + 3 by ring]
  linarith

/-- Counterexample to the non-uniform `L^∞` boundedness characterization of almost-everywhere
doubling: `expDiracMeasure` has `A_{t, r}` bounded on `L^∞` for each fixed `t > 1` and `r > 0`,
yet is not doubling almost everywhere. -/
theorem erratum_corollary_doub_counterexample (k : BallKind) :
    (∀ t : ℝ, 1 < t → ∀ r : ℝ, 0 < r → ∃ C : ℝ≥0, ∀ f : Lp ℝ ∞ expDiracMeasure,
      MemLp (modifiedAverage k expDiracMeasure t r f) ∞ expDiracMeasure ∧
        eLpNorm (modifiedAverage k expDiracMeasure t r f) ∞ expDiracMeasure ≤
          C * eLpNorm f ∞ expDiracMeasure) ∧ ¬ IsDoublingMeasureAE k expDiracMeasure :=
  ⟨fun _ ht _ hr ↦ expDiracMeasure_linfty_bounded k ht hr,
    not_isDoublingMeasureAE_expDiracMeasure k⟩

end CorollaryDoub

end Papers.arxiv_2403_10445
