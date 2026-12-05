module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Marchi, Jonathan Bunton,
   João Pedro Silvestre, and Paulo Tabuada, "A Framework for Time-Varying Optimization via
   Derivative Estimation", arXiv:2403.19088, https://arxiv.org/abs/2403.19088. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HybridSystem.Stability

import PaperLib.Analysis.ODE.BihariOsgood
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonlinear Input-to-State Stability, $\mathcal{K}_\infty$ Comparison, and Cascade Composition

Foundational nonlinear Input-to-State Stability (ISS), Input-to-State Practical Stability (ISpS),
and Input-to-Output Stability (IOS) tools for continuous-time optimization and estimation cascades:

1. **Essential supremum norms on compact intervals and forward rays**:
   `essSupNormOn` on `[t₀, t]` and `essSupNormIci` on `[t₀, ∞)`, with `@[simp]` identities,
   monotonicity, a.e.-bound comparisons, and pointwise domination for continuous signals.
2. **ISS and ISpS trajectory predicates**:
   `HasISSBound` and `HasISpSBound` matching the $\mathcal{KL} + \mathcal{K}$ trajectory
   bound and practical-stability threshold extensions.
3. **Nonlinear $\mathcal{K}_\infty$ Lyapunov comparison**:
   construction of the universal decay function `lyapunovDecayBeta α₃ hα₃` via inversion of
   `∫ s in 1..w, (min s (α₃ s / 2))⁻¹`, together with classical (`lyapunov_kInf_comparison`),
   a.e./absolutely-continuous (`lyapunov_kInf_comparison_ae`,
   `lyapunov_kInf_comparison_ac`), and ISpS (`lyapunov_kInf_isps_comparison`) comparison
   theorems, plus Lyapunov-to-ISS bridges (`hasISSBound_of_lyapunov`,
   `hasISSBound_of_lyapunov_ae`, `hasISpSBound_of_lyapunov`).
4. **Cascade ISS + exponential IOS composition**:
   `cascadeGain`, `cascadeBeta`, and `cascade_iss_exp_ios` on `WithLp 2 (E₁ × E₂)`,
   producing a gain `κ'` depending solely on `κ` (independent of `C_σ, γ, σ, D, xTilde, e, z₀`)
   via the `[0, t/2]` / `[t/2, t]` time-splitting argument.

## Main declarations

* `essSupNormOn`, `essSupNormIci`, `essSupNormOn_zero`, `essSupNormOn_self`,
  `essSupNormOn_const`, `essSupNormOn_le_of_ae_bound`, `essSupNormOn_le_essSupNormIci`,
  `essSupNormOn_mono`, `norm_le_toReal_essSupNormOn_of_continuousOn`,
  `ae_norm_le_toReal_essSupNormOn`.
* `HasISSBound`, `HasISpSBound`.
* `lyapunovDecayBeta`, `isClassKL_lyapunovDecayBeta`, `lyapunov_kInf_comparison`,
  `lyapunov_kInf_comparison_ae`, `lyapunov_kInf_comparison_ac`,
  `lyapunov_kInf_isps_comparison`, `hasISSBound_of_lyapunov`,
  `hasISSBound_of_lyapunov_ae`, `hasISpSBound_of_lyapunov`.
* `cascadeGain`, `cascadeBeta`, `isClassK_cascadeGain`, `isClassKL_cascadeBeta`,
  `norm_toLp_le_cascadeBeta_add_cascadeGain`, `cascade_iss_exp_ios`.

## Source correspondence

* Source preprint: `arXiv:2403.19088` (`main.tex`).
* `\eqref{eq:iss_condition}`: `HasISSBound`.
* `\eqref{eq:iss_lyapunov}` and Remark 2 (ISpS): `lyapunov_kInf_comparison`,
  `lyapunov_kInf_isps_comparison`, `hasISSBound_of_lyapunov`,
  `hasISpSBound_of_lyapunov`.
* Section 5 (`\label{cor:final}`, `\eqref{eq:main_contribution}`): `cascade_iss_exp_ios`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ODE Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_19088

/-! ## 1. Essential Supremum Norms on Intervals and Forward Rays -/

section EssSupNorm

variable {F : Type*} [NormedAddCommGroup F]

/-- Essential supremum of `‖u‖` on the closed interval `[t₀, t]` with respect to Lebesgue
measure. -/
noncomputable def essSupNormOn (u : ℝ → F) (t₀ t : ℝ) : ℝ≥0∞ :=
  MeasureTheory.eLpNormEssSup u (MeasureTheory.volume.restrict (Set.Icc t₀ t))

/-- Essential supremum of `‖u‖` on the forward ray `[t₀, ∞)` with respect to Lebesgue
measure. -/
noncomputable def essSupNormIci (u : ℝ → F) (t₀ : ℝ) : ℝ≥0∞ :=
  MeasureTheory.eLpNormEssSup u (MeasureTheory.volume.restrict (Set.Ici t₀))

/-- Definitional unfolding of `essSupNormOn`. -/
theorem essSupNormOn_def (u : ℝ → F) (t₀ t : ℝ) :
    essSupNormOn u t₀ t =
      MeasureTheory.eLpNormEssSup u (MeasureTheory.volume.restrict (Set.Icc t₀ t)) := rfl

/-- Definitional unfolding of `essSupNormIci`. -/
theorem essSupNormIci_def (u : ℝ → F) (t₀ : ℝ) :
    essSupNormIci u t₀ =
      MeasureTheory.eLpNormEssSup u (MeasureTheory.volume.restrict (Set.Ici t₀)) := rfl

@[simp] theorem essSupNormOn_zero (t₀ t : ℝ) : essSupNormOn (0 : ℝ → F) t₀ t = 0 :=
  MeasureTheory.eLpNormEssSup_zero
@[simp] theorem essSupNormIci_zero (t₀ : ℝ) : essSupNormIci (0 : ℝ → F) t₀ = 0 :=
  MeasureTheory.eLpNormEssSup_zero

theorem essSupNormOn_of_le {u : ℝ → F} {t₀ t : ℝ} (h : t ≤ t₀) :
    essSupNormOn u t₀ t = 0 := by
  have hzero : MeasureTheory.volume (Set.Icc t₀ t) = 0 := by
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
  have hμ : MeasureTheory.volume.restrict (Set.Icc t₀ t) = 0 :=
    MeasureTheory.Measure.restrict_eq_zero.mpr hzero
  rw [essSupNormOn_def, hμ, MeasureTheory.eLpNormEssSup_measure_zero]

@[simp] theorem essSupNormOn_self (u : ℝ → F) (t₀ : ℝ) : essSupNormOn u t₀ t₀ = 0 :=
  essSupNormOn_of_le le_rfl

@[simp] theorem essSupNormOn_neg (u : ℝ → F) (t₀ t : ℝ) :
    essSupNormOn (-u) t₀ t = essSupNormOn u t₀ t := by
  simp only [essSupNormOn_def, MeasureTheory.eLpNormEssSup_eq_essSup_eNorm, Pi.neg_apply,
    eNorm_neg]

@[simp] theorem essSupNormIci_neg (u : ℝ → F) (t₀ : ℝ) :
    essSupNormIci (-u) t₀ = essSupNormIci u t₀ := by
  simp only [essSupNormIci_def, MeasureTheory.eLpNormEssSup_eq_essSup_eNorm, Pi.neg_apply,
    eNorm_neg]

@[simp] theorem essSupNormOn_const (c : F) {t₀ t : ℝ} (ht : t₀ < t) :
    essSupNormOn (fun _ ↦ c) t₀ t = ‖c‖ₑ := by
  have hμ : MeasureTheory.volume.restrict (Set.Icc t₀ t) ≠ 0 := by
    rw [Ne, MeasureTheory.Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
    linarith
  exact MeasureTheory.eLpNormEssSup_const c hμ

theorem essSupNormIci_const (c : F) (t₀ : ℝ) :
    essSupNormIci (fun _ ↦ c) t₀ = ‖c‖ₑ := by
  have hμ : MeasureTheory.volume.restrict (Set.Ici t₀) ≠ 0 := by
    rw [Ne, MeasureTheory.Measure.restrict_eq_zero, Real.volume_Ici]
    exact ENNReal.top_ne_zero
  exact MeasureTheory.eLpNormEssSup_const c hμ

/-- An almost-everywhere norm bound `‖u s‖ ≤ M` on `[t₀, t]` implies
`essSupNormOn u t₀ t ≤ ENNReal.ofReal M`. -/
theorem essSupNormOn_le_of_ae_bound {u : ℝ → F} {t₀ t M : ℝ}
    (h : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), ‖u s‖ ≤ M) :
    essSupNormOn u t₀ t ≤ ENNReal.ofReal M :=
  MeasureTheory.eLpNormEssSup_le_of_ae_bound h

/-- An almost-everywhere norm bound `‖u s‖ ≤ M` on `[t₀, t]` ensures
`essSupNormOn u t₀ t ≠ ⊤`. -/
theorem essSupNormOn_ne_top_of_ae_bound {u : ℝ → F} {t₀ t M : ℝ}
    (h : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), ‖u s‖ ≤ M) :
    essSupNormOn u t₀ t ≠ ⊤ :=
  (essSupNormOn_le_of_ae_bound h).trans_lt ENNReal.ofReal_lt_top |>.ne

/-- An almost-everywhere norm bound `‖u s‖ ≤ M` (`0 ≤ M`) on `[t₀, t]` implies
`(essSupNormOn u t₀ t).toReal ≤ M`. -/
theorem toReal_essSupNormOn_le_of_ae_bound {u : ℝ → F} {t₀ t M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), ‖u s‖ ≤ M) :
    (essSupNormOn u t₀ t).toReal ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hM (essSupNormOn_le_of_ae_bound h)

/-- A pointwise norm bound `‖u s‖ ≤ M` on `[t₀, t]` implies
`essSupNormOn u t₀ t ≤ ENNReal.ofReal M`. -/
theorem essSupNormOn_le_of_forall_mem {u : ℝ → F} {t₀ t M : ℝ}
    (h : ∀ s ∈ Set.Icc t₀ t, ‖u s‖ ≤ M) :
    essSupNormOn u t₀ t ≤ ENNReal.ofReal M :=
  essSupNormOn_le_of_ae_bound (ae_restrict_of_forall_mem measurableSet_Icc h)

/-- A pointwise norm bound `‖u s‖ ≤ M` (`0 ≤ M`) on `[t₀, t]` implies
`(essSupNormOn u t₀ t).toReal ≤ M`. -/
theorem toReal_essSupNormOn_le_of_forall_mem {u : ℝ → F} {t₀ t M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc t₀ t, ‖u s‖ ≤ M) :
    (essSupNormOn u t₀ t).toReal ≤ M :=
  toReal_essSupNormOn_le_of_ae_bound hM (ae_restrict_of_forall_mem measurableSet_Icc h)

/-- An almost-everywhere norm bound `‖u s‖ ≤ M` on `[t₀, ∞)` implies
`essSupNormIci u t₀ ≤ ENNReal.ofReal M`. -/
theorem essSupNormIci_le_of_ae_bound {u : ℝ → F} {t₀ M : ℝ}
    (h : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici t₀), ‖u s‖ ≤ M) :
    essSupNormIci u t₀ ≤ ENNReal.ofReal M :=
  MeasureTheory.eLpNormEssSup_le_of_ae_bound h

/-- An almost-everywhere norm bound `‖u s‖ ≤ M` on `[t₀, ∞)` ensures
`essSupNormIci u t₀ ≠ ⊤`. -/
theorem essSupNormIci_ne_top_of_ae_bound {u : ℝ → F} {t₀ M : ℝ}
    (h : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici t₀), ‖u s‖ ≤ M) :
    essSupNormIci u t₀ ≠ ⊤ :=
  (essSupNormIci_le_of_ae_bound h).trans_lt ENNReal.ofReal_lt_top |>.ne

/-- An almost-everywhere norm bound `‖u s‖ ≤ M` (`0 ≤ M`) on `[t₀, ∞)` implies
`(essSupNormIci u t₀).toReal ≤ M`. -/
theorem toReal_essSupNormIci_le_of_ae_bound {u : ℝ → F} {t₀ M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici t₀), ‖u s‖ ≤ M) :
    (essSupNormIci u t₀).toReal ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hM (essSupNormIci_le_of_ae_bound h)

/-- The essential supremum norm on `[t₀, t]` is bounded by the essential supremum norm on
`[t₀, ∞)`. -/
theorem essSupNormOn_le_essSupNormIci (u : ℝ → F) (t₀ t : ℝ) :
    essSupNormOn u t₀ t ≤ essSupNormIci u t₀ :=
  MeasureTheory.eLpNormEssSup_mono_measure u
    (MeasureTheory.Measure.absolutelyContinuous_of_le
      (MeasureTheory.Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl))

/-- Monotonicity of `essSupNormOn` under interval inclusion `[t₀, t] ⊆ [t₀', t']`. -/
theorem essSupNormOn_mono {u : ℝ → F} {t₀ t₀' t t' : ℝ} (h₀ : t₀' ≤ t₀) (h₁ : t ≤ t') :
    essSupNormOn u t₀ t ≤ essSupNormOn u t₀' t' :=
  MeasureTheory.eLpNormEssSup_mono_measure u
    (MeasureTheory.Measure.absolutelyContinuous_of_le
      (MeasureTheory.Measure.restrict_mono (Set.Icc_subset_Icc h₀ h₁) le_rfl))

/-- Real-valued monotonicity of `essSupNormOn` under interval inclusion `[t₀, t] ⊆ [t₀', t']`
when the larger interval norm is finite. -/
theorem toReal_essSupNormOn_mono {u : ℝ → F} {t₀ t₀' t t' : ℝ}
    (h₀ : t₀' ≤ t₀) (h₁ : t ≤ t') (hu : essSupNormOn u t₀' t' ≠ ⊤) :
    (essSupNormOn u t₀ t).toReal ≤ (essSupNormOn u t₀' t').toReal :=
  ENNReal.toReal_mono hu (essSupNormOn_mono h₀ h₁)

/-- A function continuous on `[t₀, t]` has finite `essSupNormOn`. -/
theorem essSupNormOn_ne_top_of_continuousOn {u : ℝ → F} {t₀ t : ℝ}
    (hu : ContinuousOn u (Set.Icc t₀ t)) : essSupNormOn u t₀ t ≠ ⊤ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact essSupNormOn_ne_top_of_ae_bound (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- When `essSupNormOn u t₀ t ≠ ⊤`, `‖u s‖ ≤ (essSupNormOn u t₀ t).toReal` holds
Lebesgue-almost everywhere on `[t₀, t]`. -/
theorem ae_norm_le_toReal_essSupNormOn {u : ℝ → F} {t₀ t : ℝ}
    (hu : essSupNormOn u t₀ t ≠ ⊤) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
      ‖u s‖ ≤ (essSupNormOn u t₀ t).toReal := by
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := u)
    (μ := MeasureTheory.volume.restrict (Set.Icc t₀ t))] with s hs
  rw [← _root_.toReal_eNorm]
  exact (ENNReal.toReal_le_toReal eNorm_ne_top hu).mpr hs

/-- When `essSupNormIci u t₀ ≠ ⊤`, `‖u s‖ ≤ (essSupNormIci u t₀).toReal` holds
Lebesgue-almost everywhere on `[t₀, ∞)`. -/
theorem ae_norm_le_toReal_essSupNormIci {u : ℝ → F} {t₀ : ℝ}
    (hu : essSupNormIci u t₀ ≠ ⊤) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici t₀),
      ‖u s‖ ≤ (essSupNormIci u t₀).toReal := by
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := u)
    (μ := MeasureTheory.volume.restrict (Set.Ici t₀))] with s hs
  rw [← _root_.toReal_eNorm]
  exact (ENNReal.toReal_le_toReal eNorm_ne_top hu).mpr hs

/-- For `t₀ < t` and a function `u` continuous on `[t₀, t]`, the pointwise bound
`‖u s‖ ≤ (essSupNormOn u t₀ t).toReal` holds at every `s ∈ [t₀, t]`. -/
theorem norm_le_toReal_essSupNormOn_of_continuousOn {u : ℝ → F} {t₀ t s : ℝ}
    (ht : t₀ < t) (hu : ContinuousOn u (Set.Icc t₀ t)) (hs : s ∈ Set.Icc t₀ t) :
    ‖u s‖ ≤ (essSupNormOn u t₀ t).toReal := by
  by_contra hlt
  push Not at hlt
  have hne : essSupNormOn u t₀ t ≠ ⊤ := essSupNormOn_ne_top_of_continuousOn hu
  let M : ℝ := (essSupNormOn u t₀ t).toReal
  have hcont_norm : ContinuousWithinAt (fun r ↦ ‖u r‖) (Set.Icc t₀ t) s := hu.norm s hs
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont_norm (‖u s‖ - M) (sub_pos.mpr hlt)
  have hs_clos : s ∈ closure (Set.Ioo t₀ t) := by
    rwa [closure_Ioo ht.ne]
  obtain ⟨r₀, hr₀_ball, hr₀_oo⟩ :=
    mem_closure_iff_nhds.mp hs_clos (Metric.ball s δ) (Metric.ball_mem_nhds s hδ)
  let U : Set ℝ := Metric.ball s δ ∩ Set.Ioo t₀ t
  have hU_open : IsOpen U := Metric.isOpen_ball.inter isOpen_Ioo
  have hU_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos _ ⟨r₀, hr₀_ball, hr₀_oo⟩
  have hU_sub : U ⊆ Set.Icc t₀ t := fun _ hr ↦ Set.Ioo_subset_Icc_self hr.2
  have hU_gt : ∀ r ∈ U, M < ‖u r‖ := fun r hr ↦ by
    have hdist := hball (hU_sub hr) (Metric.mem_ball.mp hr.1)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hae : ∀ᵐ r ∂MeasureTheory.volume, r ∈ Set.Icc t₀ t → ‖u r‖ ≤ M :=
    (ae_restrict_iff' measurableSet_Icc).mp (ae_norm_le_toReal_essSupNormOn hne)
  have hnull : MeasureTheory.volume U = 0 := by
    rw [MeasureTheory.ae_iff] at hae
    refine measure_mono_null (fun r hr ↦ ?_) hae
    intro hmem
    exact not_le_of_gt (hU_gt r hr) (hmem (hU_sub hr))
  exact hU_pos.ne' hnull

end EssSupNorm

/-! ## 2. ISS and ISpS Trajectory Predicates -/

section TrajectoryPredicates

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Input-to-State Stability (ISS) trajectory predicate** from time `t₀`: for all `t ≥ t₀` on
which `u` is essentially bounded on `[t₀, t]`,
`‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal`. -/
def HasISSBound (β : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (xStar : ℝ → E) (u : ℝ → F)
    (x : ℝ → E) (t₀ : ℝ) : Prop :=
  ∀ t ≥ t₀, essSupNormOn u t₀ t ≠ ⊤ →
    ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal

/-- Definitional unfolding of `HasISSBound`. -/
theorem hasISSBound_def (β : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (xStar : ℝ → E) (u : ℝ → F)
    (x : ℝ → E) (t₀ : ℝ) :
    HasISSBound β κ xStar u x t₀ =
      (∀ t ≥ t₀, essSupNormOn u t₀ t ≠ ⊤ →
        ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal) := rfl

/-- Characterization of `HasISSBound`. -/
@[grind =]
theorem hasISSBound_iff {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} {xStar : ℝ → E} {u : ℝ → F}
    {x : ℝ → E} {t₀ : ℝ} :
    HasISSBound β κ xStar u x t₀ ↔
      ∀ t ≥ t₀, essSupNormOn u t₀ t ≠ ⊤ →
        ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal :=
  Iff.rfl

/-- Applying an `HasISSBound` hypothesis at time `t ≥ t₀`. -/
theorem HasISSBound.apply {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} {xStar : ℝ → E} {u : ℝ → F}
    {x : ℝ → E} {t₀ t : ℝ} (h : HasISSBound β κ xStar u x t₀) (ht : t₀ ≤ t)
    (hu : essSupNormOn u t₀ t ≠ ⊤) :
    ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal :=
  h t ht hu

/-- Pointwise upper monotonicity of `HasISSBound` in the comparison functions `β` and `κ`. -/
theorem HasISSBound.mono {β β' : ℝ → ℝ → ℝ} {κ κ' : ℝ → ℝ} {xStar : ℝ → E} {u : ℝ → F}
    {x : ℝ → E} {t₀ : ℝ} (h : HasISSBound β κ xStar u x t₀)
    (hβ : ∀ r ≥ 0, ∀ s ≥ 0, β r s ≤ β' r s) (hκ : ∀ r ≥ 0, κ r ≤ κ' r) :
    HasISSBound β' κ' xStar u x t₀ := fun t ht hu ↦
  (h t ht hu).trans (add_le_add
    (hβ _ (norm_nonneg _) _ (sub_nonneg.mpr ht)) (hκ _ ENNReal.toReal_nonneg))

/-- **Input-to-State Practical Stability (ISpS) trajectory predicate** from time `t₀` with
additive threshold `c₀`: for all `t ≥ t₀` on which `u` is essentially bounded on `[t₀, t]`,
`‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal + c₀`. -/
def HasISpSBound (β : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (c₀ : ℝ) (xStar : ℝ → E) (u : ℝ → F)
    (x : ℝ → E) (t₀ : ℝ) : Prop :=
  ∀ t ≥ t₀, essSupNormOn u t₀ t ≠ ⊤ →
    ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal + c₀

/-- Definitional unfolding of `HasISpSBound`. -/
theorem hasISpSBound_def (β : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (c₀ : ℝ) (xStar : ℝ → E) (u : ℝ → F)
    (x : ℝ → E) (t₀ : ℝ) :
    HasISpSBound β κ c₀ xStar u x t₀ =
      (∀ t ≥ t₀, essSupNormOn u t₀ t ≠ ⊤ →
        ‖x t - xStar t‖ ≤
          β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal + c₀) := rfl

/-- Characterization of `HasISpSBound`. -/
@[grind =]
theorem hasISpSBound_iff {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} {c₀ : ℝ} {xStar : ℝ → E} {u : ℝ → F}
    {x : ℝ → E} {t₀ : ℝ} :
    HasISpSBound β κ c₀ xStar u x t₀ ↔
      ∀ t ≥ t₀, essSupNormOn u t₀ t ≠ ⊤ →
        ‖x t - xStar t‖ ≤
          β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal + c₀ :=
  Iff.rfl

/-- Applying an `HasISpSBound` hypothesis at time `t ≥ t₀`. -/
theorem HasISpSBound.apply {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} {c₀ : ℝ} {xStar : ℝ → E} {u : ℝ → F}
    {x : ℝ → E} {t₀ t : ℝ} (h : HasISpSBound β κ c₀ xStar u x t₀) (ht : t₀ ≤ t)
    (hu : essSupNormOn u t₀ t ≠ ⊤) :
    ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) + κ (essSupNormOn u t₀ t).toReal + c₀ :=
  h t ht hu

/-- An ISS bound implies an ISpS bound with any nonnegative additive threshold `c₀ ≥ 0`. -/
theorem HasISSBound.hasISpSBound {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} {xStar : ℝ → E} {u : ℝ → F}
    {x : ℝ → E} {t₀ c₀ : ℝ} (h : HasISSBound β κ xStar u x t₀) (hc₀ : 0 ≤ c₀) :
    HasISpSBound β κ c₀ xStar u x t₀ := fun t ht hu ↦ by
  linarith [h t ht hu]

/-- An ISpS bound with zero threshold `c₀ = 0` is equivalent to `HasISSBound`. -/
@[simp]
theorem hasISpSBound_zero_iff {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} {xStar : ℝ → E} {u : ℝ → F}
    {x : ℝ → E} {t₀ : ℝ} :
    HasISpSBound β κ 0 xStar u x t₀ ↔ HasISSBound β κ xStar u x t₀ := by
  simp [hasISpSBound_iff, hasISSBound_iff]

/-- Monotonicity of `HasISpSBound` in the additive threshold `c₀`. -/
theorem HasISpSBound.mono_const {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} {c₀ c₁ : ℝ} {xStar : ℝ → E}
    {u : ℝ → F} {x : ℝ → E} {t₀ : ℝ} (h : HasISpSBound β κ c₀ xStar u x t₀) (hc : c₀ ≤ c₁) :
    HasISpSBound β κ c₁ xStar u x t₀ := fun t ht hu ↦ by
  linarith [h t ht hu]

end TrajectoryPredicates

/-! ## 3. Nonlinear $\mathcal{K}_\infty$ Lyapunov Comparison Theorem -/

section LyapunovComparisonKInf

/-- Scaled minorant `s ↦ min s (α₃ s / 2)` used to construct a globally invertible
`ODE.bihariPrimitive` integral for `lyapunovDecayBeta`. -/
noncomputable def lyapunovScale (α₃ : ℝ → ℝ) (s : ℝ) : ℝ := min s (α₃ s / 2)

/-- Definitional unfolding of `lyapunovScale`. -/
theorem lyapunovScale_def (α₃ : ℝ → ℝ) (s : ℝ) :
    lyapunovScale α₃ s = min s (α₃ s / 2) := rfl

@[simp, grind =]
theorem lyapunovScale_apply (α₃ : ℝ → ℝ) (s : ℝ) :
    lyapunovScale α₃ s = min s (α₃ s / 2) := rfl

/-- If `α₃` is class $\mathcal{K}_\infty$, then `lyapunovScale α₃` is class
$\mathcal{K}_\infty$. -/
theorem isClassKInf_lyapunovScale {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) :
    IsClassKInf (lyapunovScale α₃) := by
  refine ⟨⟨continuous_min.comp_continuousOn
    (continuousOn_id.prodMk (hα₃.isClassK.continuousOn.div_const 2)), ?_, ?_⟩, ?_⟩
  · simp [hα₃.isClassK.map_zero]
  · intro a ha b hb hab
    exact lt_min (min_lt_of_left_lt hab)
      (min_lt_of_right_lt (div_lt_div_of_pos_right (hα₃.isClassK.strictMonoOn ha hb hab)
        zero_lt_two))
  · refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    have hdiv : Tendsto (fun s ↦ α₃ s / 2) atTop atTop :=
      hα₃.tendsto_atTop.atTop_div_const zero_lt_two
    filter_upwards [tendsto_id.eventually_ge_atTop M, hdiv.eventually_ge_atTop M] with s hs1 hs2
    exact le_min hs1 hs2

/-- Primitive `w ↦ ∫ s in 1..w, (lyapunovScale α₃ s)⁻¹` on `(0, ∞)`. -/
noncomputable def lyapunovPhi (α₃ : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..w, (lyapunovScale α₃ s)⁻¹

/-- Definitional unfolding of `lyapunovPhi`. -/
theorem lyapunovPhi_def (α₃ : ℝ → ℝ) (w : ℝ) :
    lyapunovPhi α₃ w = ∫ s in (1 : ℝ)..w, (lyapunovScale α₃ s)⁻¹ := rfl

/-- Right inverse of `lyapunovPhi α₃` on `(0, ∞)`. -/
noncomputable def lyapunovPhiInv (α₃ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn (lyapunovPhi α₃) (Set.Ioi 0) y

/-- Definitional unfolding of `lyapunovPhiInv`. -/
theorem lyapunovPhiInv_def (α₃ : ℝ → ℝ) (y : ℝ) :
    lyapunovPhiInv α₃ y = Function.invFunOn (lyapunovPhi α₃) (Set.Ioi 0) y := rfl

/-- Canonical class-$\mathcal{KL}$ decay function `lyapunovDecayBeta α₃ hα₃` associated with
a class-$\mathcal{K}_\infty$ dissipation rate `α₃`, independent of any particular trajectory or
disturbance bound. -/
noncomputable def lyapunovDecayBeta (α₃ : ℝ → ℝ) (_ : IsClassKInf α₃) (r t : ℝ) : ℝ :=
  if r ≤ 0 then 0 else lyapunovPhiInv α₃ (lyapunovPhi α₃ r - t)

/-- Definitional unfolding of `lyapunovDecayBeta`. -/
theorem lyapunovDecayBeta_def (α₃ : ℝ → ℝ) (hα₃ : IsClassKInf α₃) (r t : ℝ) :
    lyapunovDecayBeta α₃ hα₃ r t =
      if r ≤ 0 then 0 else lyapunovPhiInv α₃ (lyapunovPhi α₃ r - t) := rfl

private lemma lyapunovPhi_eq_bihari (α₃ : ℝ → ℝ) :
    lyapunovPhi α₃ = bihariPrimitive (lyapunovScale α₃) 1 := by
  ext w; rw [lyapunovPhi_def, bihariPrimitive_def]

private lemma hasDerivAt_lyapunovPhi {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (lyapunovPhi α₃) (lyapunovScale α₃ w)⁻¹ w := by
  have hsc := isClassKInf_lyapunovScale hα₃
  rw [lyapunovPhi_eq_bihari]
  exact hasDerivAt_bihariPrimitive zero_lt_one hw
    (hsc.isClassK.continuousOn.mono Ioi_subset_Ici_self) fun _ hs ↦ hsc.isClassK.pos hs

private lemma strictMonoOn_lyapunovPhi {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) :
    StrictMonoOn (lyapunovPhi α₃) (Set.Ioi 0) := by
  have hsc := isClassKInf_lyapunovScale hα₃
  rw [lyapunovPhi_eq_bihari]
  exact strictMonoOn_bihariPrimitive zero_lt_one
    (hsc.isClassK.continuousOn.mono Ioi_subset_Ici_self) fun _ hs ↦ hsc.isClassK.pos hs

private lemma continuousOn_lyapunovPhi {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) :
    ContinuousOn (lyapunovPhi α₃) (Set.Ioi 0) := fun _ hw ↦
  (hasDerivAt_lyapunovPhi hα₃ hw).continuousAt.continuousWithinAt

private lemma intervalIntegrable_inv_lyapunovScale {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ (lyapunovScale α₃ s)⁻¹) MeasureTheory.volume a b := by
  have hsc := isClassKInf_lyapunovScale hα₃
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun s hs ↦ ha.trans_le hs.1
  exact ((hsc.isClassK.continuousOn.mono (hsub.trans Ioi_subset_Ici_self)).inv₀
    fun s hs ↦ (hsc.isClassK.pos (hsub hs)).ne').intervalIntegrable_of_Icc hab

private lemma intervalIntegrable_inv_id_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ s⁻¹) MeasureTheory.volume a b :=
  (continuousOn_id.inv₀ fun _ hs ↦
    (ha.trans_le (uIcc_of_le hab ▸ hs).1).ne').intervalIntegrable

private lemma log_le_lyapunovPhi_of_one_le {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {w : ℝ} (hw : 1 ≤ w) : Real.log w ≤ lyapunovPhi α₃ w := by
  have hsc := isClassKInf_lyapunovScale hα₃
  have hlog : Real.log w = ∫ s in (1 : ℝ)..w, s⁻¹ := by
    rw [integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hw), div_one]
  rw [hlog, lyapunovPhi_def]
  refine intervalIntegral.integral_mono_on hw (intervalIntegrable_inv_id_of_pos zero_lt_one hw)
    (intervalIntegrable_inv_lyapunovScale hα₃ zero_lt_one hw) fun s hs ↦ ?_
  exact inv_anti₀ (hsc.isClassK.pos (zero_lt_one.trans_le hs.1)) (min_le_left _ _)

private lemma lyapunovPhi_le_log_of_le_one {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {w : ℝ} (hw₀ : 0 < w) (hw₁ : w ≤ 1) : lyapunovPhi α₃ w ≤ Real.log w := by
  have hsc := isClassKInf_lyapunovScale hα₃
  have hlog : -Real.log w = ∫ s in w..(1 : ℝ), s⁻¹ := by
    rw [integral_inv_of_pos hw₀ zero_lt_one, one_div, Real.log_inv]
  have hint_le : (∫ s in w..(1 : ℝ), s⁻¹) ≤ ∫ s in w..(1 : ℝ), (lyapunovScale α₃ s)⁻¹ := by
    refine intervalIntegral.integral_mono_on hw₁ (intervalIntegrable_inv_id_of_pos hw₀ hw₁)
      (intervalIntegrable_inv_lyapunovScale hα₃ hw₀ hw₁) fun s hs ↦ ?_
    exact inv_anti₀ (hsc.isClassK.pos (hw₀.trans_le hs.1)) (min_le_left _ _)
  rw [lyapunovPhi_def, intervalIntegral.integral_symm]
  linarith

private lemma tendsto_lyapunovPhi_atTop {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) :
    Tendsto (lyapunovPhi α₃) atTop atTop :=
  Filter.tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hw ↦ log_le_lyapunovPhi_of_one_le hα₃ hw)
    Real.tendsto_log_atTop

private lemma tendsto_lyapunovPhi_nhdsGT_zero {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) :
    Tendsto (lyapunovPhi α₃) (𝓝[>] 0) atBot :=
  Filter.tendsto_atBot_mono' (𝓝[>] 0)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
      fun _ hw ↦ lyapunovPhi_le_log_of_le_one hα₃ hw.1 hw.2.le)
    Real.tendsto_log_nhdsGT_zero

private lemma exists_lyapunovPhi_eq {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) (y : ℝ) :
    ∃ w ∈ Set.Ioi (0 : ℝ), lyapunovPhi α₃ w = y := by
  obtain ⟨a, ha_le, ha_oo⟩ := ((tendsto_lyapunovPhi_nhdsGT_zero hα₃).eventually_le_atBot y |>.and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨b, hb_ge, hb_ge1⟩ := ((tendsto_lyapunovPhi_atTop hα₃).eventually_ge_atTop y |>.and
    (eventually_ge_atTop (1 : ℝ))).exists
  have hab : a ≤ b := ha_oo.2.le.trans hb_ge1
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hs ↦ ha_oo.1.trans_le hs.1
  obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc hab ((continuousOn_lyapunovPhi hα₃).mono hsub)
    ⟨ha_le, hb_ge⟩
  exact ⟨w, hsub hw, hweq⟩

private lemma lyapunovPhiInv_pos {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) (y : ℝ) :
    0 < lyapunovPhiInv α₃ y := by
  rw [lyapunovPhiInv_def]
  exact Function.invFunOn_mem (exists_lyapunovPhi_eq hα₃ y)

private lemma lyapunovPhi_lyapunovPhiInv {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) (y : ℝ) :
    lyapunovPhi α₃ (lyapunovPhiInv α₃ y) = y := by
  rw [lyapunovPhiInv_def]
  exact Function.invFunOn_eq (exists_lyapunovPhi_eq hα₃ y)

private lemma lyapunovPhiInv_lyapunovPhi {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {w : ℝ} (hw : 0 < w) : lyapunovPhiInv α₃ (lyapunovPhi α₃ w) = w :=
  (strictMonoOn_lyapunovPhi hα₃).injOn (lyapunovPhiInv_pos hα₃ _) hw
    (lyapunovPhi_lyapunovPhiInv hα₃ _)

private lemma strictMono_lyapunovPhiInv {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) :
    StrictMono (lyapunovPhiInv α₃) := by
  intro y₁ y₂ hlt
  by_contra hnot
  have hmono := (strictMonoOn_lyapunovPhi hα₃).monotoneOn
    (lyapunovPhiInv_pos hα₃ y₂) (lyapunovPhiInv_pos hα₃ y₁) (not_lt.mp hnot)
  rw [lyapunovPhi_lyapunovPhiInv hα₃ y₂, lyapunovPhi_lyapunovPhiInv hα₃ y₁] at hmono
  linarith

private lemma continuous_lyapunovPhiInv {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) :
    Continuous (lyapunovPhiInv α₃) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let w₀ : ℝ := lyapunovPhiInv α₃ y₀
  have hw₀ : 0 < w₀ := lyapunovPhiInv_pos hα₃ y₀
  let a : ℝ := max (w₀ / 2) (w₀ - ε / 2)
  let b : ℝ := w₀ + ε / 2
  have ha0 : 0 < a := lt_of_lt_of_le (half_pos hw₀) (le_max_left _ _)
  have haw₀ : a < w₀ := max_lt (half_lt_self hw₀) (by linarith)
  have hw₀b : w₀ < b := by dsimp [b]; linarith
  have hΦa : lyapunovPhi α₃ a < y₀ := by
    simpa [w₀, lyapunovPhi_lyapunovPhiInv hα₃ y₀] using
      strictMonoOn_lyapunovPhi hα₃ ha0 hw₀ haw₀
  have hΦb : y₀ < lyapunovPhi α₃ b := by
    simpa [w₀, lyapunovPhi_lyapunovPhiInv hα₃ y₀] using
      strictMonoOn_lyapunovPhi hα₃ hw₀ (hw₀.trans hw₀b) hw₀b
  refine ⟨min (y₀ - lyapunovPhi α₃ a) (lyapunovPhi α₃ b - y₀),
    lt_min (sub_pos.mpr hΦa) (sub_pos.mpr hΦb), fun y hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hlo : lyapunovPhi α₃ a < y := by
    linarith [min_le_left (y₀ - lyapunovPhi α₃ a) (lyapunovPhi α₃ b - y₀)]
  have hhi : y < lyapunovPhi α₃ b := by
    linarith [min_le_right (y₀ - lyapunovPhi α₃ a) (lyapunovPhi α₃ b - y₀)]
  have hinv_lo : a < lyapunovPhiInv α₃ y := by
    simpa [lyapunovPhiInv_lyapunovPhi hα₃ ha0] using strictMono_lyapunovPhiInv hα₃ hlo
  have hinv_hi : lyapunovPhiInv α₃ y < b := by
    simpa [lyapunovPhiInv_lyapunovPhi hα₃ (hw₀.trans hw₀b)] using
      strictMono_lyapunovPhiInv hα₃ hhi
  rw [Real.dist_eq, abs_lt]
  have ha_ge : w₀ - ε / 2 ≤ a := le_max_right _ _
  exact ⟨by linarith, by dsimp [b] at hinv_hi; linarith⟩

private lemma tendsto_lyapunovPhiInv_atBot {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) :
    Tendsto (lyapunovPhiInv α₃) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atBot]
  let w : ℝ := min (ε / 2) 1
  have hw : 0 < w := lt_min (half_pos hε) zero_lt_one
  refine ⟨lyapunovPhi α₃ w, fun y hy ↦ ?_⟩
  have hpos : 0 < lyapunovPhiInv α₃ y := lyapunovPhiInv_pos hα₃ y
  have hle : lyapunovPhiInv α₃ y ≤ w := by
    simpa [lyapunovPhiInv_lyapunovPhi hα₃ hw] using (strictMono_lyapunovPhiInv hα₃).monotone hy
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- For `r ≤ 0`, `lyapunovDecayBeta α₃ hα₃ r t = 0`. -/
@[simp]
theorem lyapunovDecayBeta_zero_left {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {r : ℝ} (hr : r ≤ 0) (t : ℝ) : lyapunovDecayBeta α₃ hα₃ r t = 0 := by
  simp [lyapunovDecayBeta_def, hr]

/-- For `0 < r`, `lyapunovDecayBeta α₃ hα₃ r t > 0` for all `t : ℝ`. -/
theorem lyapunovDecayBeta_pos {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < lyapunovDecayBeta α₃ hα₃ r t := by
  rw [lyapunovDecayBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h)]
  exact lyapunovPhiInv_pos hα₃ _

/-- `lyapunovDecayBeta α₃ hα₃ r t` is everywhere nonnegative. -/
theorem lyapunovDecayBeta_nonneg {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) (r t : ℝ) :
    0 ≤ lyapunovDecayBeta α₃ hα₃ r t := by
  rcases le_or_gt r 0 with hr | hr
  · rw [lyapunovDecayBeta_zero_left hα₃ hr t]
  · exact (lyapunovDecayBeta_pos hα₃ hr t).le

/-- At `t = 0`, `lyapunovDecayBeta α₃ hα₃ r 0 = max r 0`. -/
@[simp]
theorem lyapunovDecayBeta_zero_right {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) (r : ℝ) :
    lyapunovDecayBeta α₃ hα₃ r 0 = max r 0 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [lyapunovDecayBeta_zero_left hα₃ hr 0, max_eq_right hr]
  · rw [lyapunovDecayBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h), sub_zero,
      lyapunovPhiInv_lyapunovPhi hα₃ hr, max_eq_left hr.le]

/-- At `t = 0` and `0 ≤ r`, `lyapunovDecayBeta α₃ hα₃ r 0 = r`. -/
theorem lyapunovDecayBeta_zero_right_of_nonneg {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {r : ℝ} (hr : 0 ≤ r) : lyapunovDecayBeta α₃ hα₃ r 0 = r := by
  rw [lyapunovDecayBeta_zero_right hα₃ r, max_eq_left hr]

/-- For every `r > 0`, `t ↦ lyapunovDecayBeta α₃ hα₃ r t` is strictly decreasing on `[0, ∞)`. -/
theorem lyapunovDecayBeta_strictAntiOn {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (fun t ↦ lyapunovDecayBeta α₃ hα₃ r t) (Set.Ici 0) := by
  intro t₁ _ t₂ _ hlt
  simp only [lyapunovDecayBeta_def, not_le.mpr hr, ↓reduceIte]
  exact strictMono_lyapunovPhiInv hα₃ (by linarith)

/-- `lyapunovDecayBeta α₃ hα₃` belongs to `ODE.IsClassKL`. -/
theorem isClassKL_lyapunovDecayBeta {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃) :
    IsClassKL (lyapunovDecayBeta α₃ hα₃) := by
  refine ⟨fun t _ ↦ ⟨?_, lyapunovDecayBeta_zero_left hα₃ le_rfl t, ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩
  · intro r₀ hr₀
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hsub_bot : Tendsto (fun r ↦ lyapunovPhi α₃ r - t) (𝓝[>] 0) atBot := by
        simpa only [sub_eq_add_neg] using
          (tendsto_lyapunovPhi_nhdsGT_zero hα₃).atBot_add (tendsto_const_nhds (x := -t))
      have hcomp : Tendsto (fun r ↦ lyapunovPhiInv α₃ (lyapunovPhi α₃ r - t)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_lyapunovPhiInv_atBot hα₃).comp hsub_bot
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcomp ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa [lyapunovDecayBeta_zero_left hα₃ le_rfl t] using hε
      · have hdist' : dist r 0 < δ := by simpa using hdist
        have hlt := hball hr_pos hdist'
        simpa [lyapunovDecayBeta_def, not_le.mpr hr_pos,
          lyapunovDecayBeta_zero_left hα₃ le_rfl t] using hlt
    · have hcont_Ioi : ContinuousAt (fun r ↦ lyapunovPhiInv α₃ (lyapunovPhi α₃ r - t)) r₀ :=
        (continuous_lyapunovPhiInv hα₃).continuousAt.comp
          (((hasDerivAt_lyapunovPhi hα₃ hr₀_pos).continuousAt).sub continuousAt_const)
      have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ici 0] r₀ :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr₀_pos)
      refine (hcont_Ioi.continuousWithinAt.congr_of_eventuallyEq ?_ ?_).mono_of_mem_nhdsWithin
        hmem
      · filter_upwards [self_mem_nhdsWithin] with r hr_pos
        rw [lyapunovDecayBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hr_pos)
          (not_lt.mpr h)]
      · rw [lyapunovDecayBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd hr₀_pos (not_lt.mpr h)]
  · intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · rw [lyapunovDecayBeta_zero_left hα₃ le_rfl t]
      exact lyapunovDecayBeta_pos hα₃ hlt t
    · simp only [lyapunovDecayBeta_def, not_le.mpr hr₁_pos, not_le.mpr (hr₁_pos.trans hlt),
        ↓reduceIte]
      exact strictMono_lyapunovPhiInv hα₃
        (sub_lt_sub_right (strictMonoOn_lyapunovPhi hα₃ hr₁_pos (hr₁_pos.trans hlt) hlt) t)
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · intro t₁ _ t₂ _ _; simp
    · exact (lyapunovDecayBeta_strictAntiOn hα₃ hr_pos).antitoneOn
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp
    · have hsub : Tendsto (fun t ↦ lyapunovPhi α₃ r - t) atTop atBot := by
        simpa only [sub_eq_add_neg, Function.comp_def, id_eq] using
          tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp tendsto_id)
      have hlim := (tendsto_lyapunovPhiInv_atBot hα₃).comp hsub
      refine hlim.congr fun t ↦ ?_
      simp [lyapunovDecayBeta_def, not_le.mpr hr_pos]

private lemma exists_last_le_barrier {V : ℝ → ℝ} {a b R : ℝ} (hab : a ≤ b)
    (hV : ContinuousOn V (Set.Icc a b)) (hVa : V a ≤ R) (hVb : R < V b) :
    ∃ tstar ∈ Set.Ico a b, V tstar = R ∧ ∀ s ∈ Set.Ioc tstar b, R < V s := by
  let S : Set ℝ := {s ∈ Set.Icc a b | V s ≤ R}
  have hS_eq : S = Set.Icc a b ∩ (fun s ↦ V s - R) ⁻¹' Set.Iic 0 := by
    ext s; simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact (hV.sub continuousOn_const).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hVa⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hgt : ∀ s ∈ Set.Ioc tstar b, R < V s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hge : R ≤ V tstar := by
    have hcont : ContinuousWithinAt V (Set.Ioc tstar b) tstar :=
      (hV tstar hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (𝓝[Set.Ioc tstar b] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
  exact ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, hgt⟩

private lemma le_barrier_of_eventually_Ioo {V : ℝ → ℝ} {t₀ t₁ t tstar R : ℝ}
    (hV_cont : ContinuousOn V (Set.Icc t₀ t)) (ht₁ : t₁ ∈ Set.Icc t₀ t)
    (htstar : tstar ∈ Set.Ico t₁ t) (hVstar : V tstar = R)
    (hle_right : ∀ a' ∈ Set.Ioo tstar t, V t ≤ V a') : V t ≤ R := by
  have hcont_right : ContinuousWithinAt V (Set.Ioi tstar) tstar :=
    (hV_cont tstar ⟨ht₁.1.trans htstar.1, htstar.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht₁.1.trans htstar.1, htstar.2⟩)
  have hVt_le : V t ≤ V tstar :=
    ge_of_tendsto hcont_right.tendsto
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT htstar.2) fun a' ha' ↦ hle_right a' ha')
  linarith

private lemma le_of_le_barrier_within {V V' : ℝ → ℝ} {t₀ t R : ℝ}
    (hV_cont : ContinuousOn V (Set.Icc t₀ t))
    (hVd : ∀ s ∈ Set.Ico t₀ t, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hdec : ∀ s ∈ Set.Ico t₀ t, R < V s → V' s ≤ 0)
    (h_hit : ∃ t₁ ∈ Set.Icc t₀ t, V t₁ ≤ R) : V t ≤ R := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, hVt₁⟩ := h_hit
  have hsub₁ : Set.Icc t₁ t ⊆ Set.Icc t₀ t := Set.Icc_subset_Icc_left ht₁.1
  obtain ⟨tstar, htstar, hVstar, hgt⟩ :=
    exists_last_le_barrier ht₁.2 (hV_cont.mono hsub₁) hVt₁ hnot
  have hle_right : ∀ a' ∈ Set.Ioo tstar t, V t ≤ V a' := fun a' ha' ↦ by
    have hsub_a : Set.Icc a' t ⊆ Set.Icc t₀ t :=
      Set.Icc_subset_Icc_left (ht₁.1.trans (htstar.1.trans ha'.1.le))
    have hV_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hV_cont.mono hsub_a)
      (fun s hs ↦ hVd s ⟨ht₁.1.trans (htstar.1.trans (ha'.1.le.trans hs.1)), hs.2⟩)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Ico t₀ t := ⟨ht₁.1.trans (htstar.1.trans (ha'.1.le.trans hs.1)), hs.2⟩
        have hs_gt : R < V s := hgt s ⟨ha'.1.trans_le hs.1, hs.2.le⟩
        simpa using hdec s hs' hs_gt)
      ⟨ha'.2.le, le_rfl⟩
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using hV_le
  exact not_lt_of_ge (le_barrier_of_eventually_Ioo hV_cont ht₁ htstar hVstar hle_right) hnot

private lemma phi_sub_le_within {α₃ V V' : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {t₀ t : ℝ} (ht : t₀ ≤ t) (hV_pos : ∀ s ∈ Set.Icc t₀ t, 0 < V s)
    (hV_cont : ContinuousOn V (Set.Icc t₀ t))
    (hVd : ∀ s ∈ Set.Ico t₀ t, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hdec : ∀ s ∈ Set.Ico t₀ t, V' s ≤ -lyapunovScale α₃ (V s)) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) := by
  have hsc := isClassKInf_lyapunovScale hα₃
  let W : ℝ → ℝ := fun s ↦ lyapunovPhi α₃ (V s) + s
  have hW_cont : ContinuousOn W (Set.Icc t₀ t) :=
    ((continuousOn_lyapunovPhi hα₃).comp hV_cont fun s hs ↦ hV_pos s hs).add continuousOn_id
  have hW_deriv : ∀ s ∈ Set.Ico t₀ t,
      HasDerivWithinAt W ((lyapunovScale α₃ (V s))⁻¹ * V' s + 1) (Set.Ici s) s := by
    intro s hs
    have hs_pos : 0 < V s := hV_pos s (Ico_subset_Icc_self hs)
    exact ((hasDerivAt_lyapunovPhi hα₃ hs_pos).comp_hasDerivWithinAt s (hVd s hs)).add
      (hasDerivAt_id s).hasDerivWithinAt
  have hW_le : ∀ s ∈ Set.Ico t₀ t, (lyapunovScale α₃ (V s))⁻¹ * V' s + 1 ≤ -0 * W s := by
    intro s hs
    have hsc_pos : 0 < lyapunovScale α₃ (V s) :=
      hsc.isClassK.pos (hV_pos s (Ico_subset_Icc_self hs))
    have hmul : (lyapunovScale α₃ (V s))⁻¹ * V' s ≤
        (lyapunovScale α₃ (V s))⁻¹ * (-lyapunovScale α₃ (V s)) :=
      mul_le_mul_of_nonneg_left (hdec s hs) (inv_nonneg.mpr hsc_pos.le)
    rw [mul_neg, inv_mul_cancel₀ hsc_pos.ne'] at hmul
    linarith
  have hbound := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le ⟨ht, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, W] at hbound
  have hphi_le : lyapunovPhi α₃ (V t) ≤ lyapunovPhi α₃ (V t₀) - (t - t₀) := by linarith
  have ht0_pos : 0 < V t₀ := hV_pos t₀ (left_mem_Icc.mpr ht)
  have ht_pos : 0 < V t := hV_pos t (right_mem_Icc.mpr ht)
  simpa only [lyapunovDecayBeta_def, not_le.mpr ht0_pos, ↓reduceIte,
    lyapunovPhiInv_lyapunovPhi hα₃ ht_pos] using
    (strictMono_lyapunovPhiInv hα₃).monotone hphi_le

private lemma le_of_le_barrier_ac {V V' : ℝ → ℝ} {t₀ t R : ℝ}
    (ht : t₀ ≤ t) (hV_ac : AbsolutelyContinuousOnInterval V t₀ t)
    (hVd : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), HasDerivAt V (V' s) s)
    (hdec : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), R < V s → V' s ≤ 0)
    (h_hit : ∃ t₁ ∈ Set.Icc t₀ t, V t₁ ≤ R) : V t ≤ R := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, hVt₁⟩ := h_hit
  have hV_cont : ContinuousOn V (Set.Icc t₀ t) := uIcc_of_le ht ▸ hV_ac.continuousOn
  have hsub₁ : Set.Icc t₁ t ⊆ Set.Icc t₀ t := Set.Icc_subset_Icc_left ht₁.1
  obtain ⟨tstar, htstar, hVstar, hgt⟩ :=
    exists_last_le_barrier ht₁.2 (hV_cont.mono hsub₁) hVt₁ hnot
  have hle_right : ∀ a' ∈ Set.Ioo tstar t, V t ≤ V a' := fun a' ha' ↦ by
    have hsub_a : Set.Icc a' t ⊆ Set.Icc t₀ t :=
      Set.Icc_subset_Icc_left (ht₁.1.trans (htstar.1.trans ha'.1.le))
    have hV_ac' : AbsolutelyContinuousOnInterval V a' t :=
      hV_ac.mono (by rw [uIcc_of_le ha'.2.le, uIcc_of_le ht]; exact hsub_a)
    have hVd' := ae_restrict_of_ae_restrict_of_subset hsub_a hVd
    have hdec' := ae_restrict_of_ae_restrict_of_subset hsub_a hdec
    have hae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a' t), deriv V s ≤ 0 := by
      filter_upwards [hVd', hdec', ae_restrict_mem measurableSet_Icc] with s hds hle hs
      rw [hds.deriv]
      exact hle (hgt s ⟨ha'.1.trans_le hs.1, hs.2⟩)
    have hint := intervalIntegral.integral_mono_ae_restrict ha'.2.le
      hV_ac'.intervalIntegrable_deriv intervalIntegrable_const hae
    rw [hV_ac'.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint
    linarith
  exact not_lt_of_ge (le_barrier_of_eventually_Ioo hV_cont ht₁ htstar hVstar hle_right) hnot

private lemma phi_sub_le_ac {α₃ V V' : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {t₀ t : ℝ} (ht : t₀ ≤ t) (hV_pos : ∀ s ∈ Set.Icc t₀ t, 0 < V s)
    (hV_ac : AbsolutelyContinuousOnInterval V t₀ t)
    (hVd : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), HasDerivAt V (V' s) s)
    (hdec : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), V' s ≤ -lyapunovScale α₃ (V s)) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) := by
  have hsc := isClassKInf_lyapunovScale hα₃
  have hV_cont : ContinuousOn V (Set.Icc t₀ t) := uIcc_of_le ht ▸ hV_ac.continuousOn
  obtain ⟨sMin, hsMin, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₀, left_mem_Icc.mpr ht⟩ hV_cont
  let m : ℝ := V sMin
  have hm_pos : 0 < m := hV_pos sMin hsMin
  let K : ℝ≥0 := ⟨(lyapunovScale α₃ m)⁻¹, inv_nonneg.mpr (hsc.isClassK.pos hm_pos).le⟩
  have hΦ_lip : LipschitzOnWith K (lyapunovPhi α₃) (Set.Ici m) := by
    refine (convex_Ici m).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun w hw ↦ (hasDerivAt_lyapunovPhi hα₃ (hm_pos.trans_le hw)).hasDerivWithinAt)
      fun w hw ↦ ?_
    have hmw : lyapunovScale α₃ m ≤ lyapunovScale α₃ w :=
      hsc.isClassK.monotoneOn hm_pos.le (hm_pos.trans_le hw).le hw
    have hinv : (lyapunovScale α₃ w)⁻¹ ≤ (lyapunovScale α₃ m)⁻¹ :=
      inv_anti₀ (hsc.isClassK.pos hm_pos) hmw
    change ‖(lyapunovScale α₃ w)⁻¹‖₊ ≤ K
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg
      (inv_nonneg.mpr (hsc.isClassK.pos (hm_pos.trans_le hw)).le)]
    exact hinv
  have hΦV_ac : AbsolutelyContinuousOnInterval (lyapunovPhi α₃ ∘ V) t₀ t :=
    hΦ_lip.comp_absolutelyContinuousOnInterval
      (by rw [uIcc_of_le ht]; exact fun s hs ↦ hmin hs) hV_ac
  have hae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
      deriv (lyapunovPhi α₃ ∘ V) s ≤ -1 := by
    filter_upwards [hVd, hdec, ae_restrict_mem measurableSet_Icc] with s hds hle hs
    have hs_pos : 0 < V s := hV_pos s hs
    have hcomp : HasDerivAt (lyapunovPhi α₃ ∘ V) ((lyapunovScale α₃ (V s))⁻¹ * V' s) s :=
      (hasDerivAt_lyapunovPhi hα₃ hs_pos).comp s hds
    have hsc_pos : 0 < lyapunovScale α₃ (V s) := hsc.isClassK.pos hs_pos
    rw [hcomp.deriv]
    calc (lyapunovScale α₃ (V s))⁻¹ * V' s
      _ ≤ (lyapunovScale α₃ (V s))⁻¹ * (-lyapunovScale α₃ (V s)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsc_pos.le)
      _ = -1 := by rw [mul_neg, inv_mul_cancel₀ hsc_pos.ne']
  have hint := intervalIntegral.integral_mono_ae_restrict ht
    hΦV_ac.intervalIntegrable_deriv intervalIntegrable_const hae
  rw [hΦV_ac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hphi_le : lyapunovPhi α₃ (V t) ≤ lyapunovPhi α₃ (V t₀) - (t - t₀) := by
    dsimp [Function.comp_def] at hint; linarith
  have ht0_pos : 0 < V t₀ := hV_pos t₀ (left_mem_Icc.mpr ht)
  have ht_pos : 0 < V t := hV_pos t (right_mem_Icc.mpr ht)
  simpa only [lyapunovDecayBeta_def, not_le.mpr ht0_pos, ↓reduceIte,
    lyapunovPhiInv_lyapunovPhi hα₃ ht_pos] using
    (strictMono_lyapunovPhiInv hα₃).monotone hphi_le

private lemma decay_bound_of_above_barrier {α₃ : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {Vbar c v v' : ℝ} (hVbar : 0 ≤ Vbar) (hc : 0 ≤ c)
    (hgt : max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c)) < v)
    (hdec : Vbar < v → v' ≤ -α₃ v + c) :
    v' ≤ -lyapunovScale α₃ v ∧ v' ≤ 0 := by
  have hR_ge_Vbar : Vbar ≤ max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c)) := le_max_left _ _
  have hR_ge_inv : Dynamics.invClassKInf α₃ hα₃ (2 * c) ≤
      max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c)) := le_max_right _ _
  have hv_pos : 0 < v := (hVbar.trans hR_ge_Vbar).trans_lt hgt
  have hinv_le : Dynamics.invClassKInf α₃ hα₃ (2 * c) ≤ v := (hR_ge_inv.trans_lt hgt).le
  have hα₃_ge : 2 * c ≤ α₃ v := by
    have hmono := hα₃.isClassK.monotoneOn
      (Dynamics.invClassKInf_mem_Ici hα₃ (by positivity : 0 ≤ 2 * c)) hv_pos.le hinv_le
    rwa [Dynamics.apply_invClassKInf hα₃ (by positivity : 0 ≤ 2 * c)] at hmono
  have hv' : v' ≤ -α₃ v + c := hdec (hR_ge_Vbar.trans_lt hgt)
  have h1 : v' ≤ -(α₃ v / 2) := by linarith
  have h2 : -(α₃ v / 2) ≤ -lyapunovScale α₃ v := neg_le_neg (min_le_right _ _)
  exact ⟨h1.trans h2, by linarith⟩

/-- **Nonlinear $\mathcal{K}_\infty$ ISpS Lyapunov comparison theorem (compact-interval form)**.
If `V` is continuous on `[t₀, t]`, right-differentiable with derivative `V'` on `[t₀, t)`, and
satisfies `V s > Vbar → V' s ≤ -α₃ (V s) + c` on `[t₀, t)` (`Vbar ≥ 0`, `c ≥ 0`), then
`V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) +
max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c))`. -/
theorem lyapunov_kInf_isps_comparison_Icc {α₃ V V' : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {Vbar c t₀ t : ℝ} (hVbar : 0 ≤ Vbar) (hc : 0 ≤ c) (ht : t₀ ≤ t)
    (hV_cont : ContinuousOn V (Set.Icc t₀ t))
    (hVd : ∀ s ∈ Set.Ico t₀ t, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hdec : ∀ s ∈ Set.Ico t₀ t, Vbar < V s → V' s ≤ -α₃ (V s) + c) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) +
      max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c)) := by
  let R : ℝ := max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c))
  have hR : 0 ≤ R := hVbar.trans (le_max_left _ _)
  by_cases h_hit : ∃ t₁ ∈ Set.Icc t₀ t, V t₁ ≤ R
  · have hVt_le : V t ≤ R := le_of_le_barrier_within hV_cont hVd
      (fun s hs hgt ↦ (decay_bound_of_above_barrier hα₃ hVbar hc hgt (hdec s hs)).2) h_hit
    linarith [lyapunovDecayBeta_nonneg hα₃ (V t₀) (t - t₀)]
  · push Not at h_hit
    have hV_pos : ∀ s ∈ Set.Icc t₀ t, 0 < V s := fun s hs ↦ hR.trans_lt (h_hit s hs)
    have hV_decay := phi_sub_le_within hα₃ ht hV_pos hV_cont hVd
      (fun s hs ↦ (decay_bound_of_above_barrier hα₃ hVbar hc
        (h_hit s (Ico_subset_Icc_self hs)) (hdec s hs)).1)
    linarith

/-- **Nonlinear $\mathcal{K}_\infty$ ISpS Lyapunov comparison theorem** on `[t₀, ∞)`:
if `V` is continuous with right derivative `V' s` on `[t₀, ∞)` satisfying
`Vbar < V s → V' s ≤ -α₃ (V s) + c` on `[t₀, t]` (`Vbar ≥ 0`, `c ≥ 0`, `t₀ ≤ t`), then
`V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) +
max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c))`. -/
theorem lyapunov_kInf_isps_comparison {α₃ V V' : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {Vbar c t₀ t : ℝ} (hVbar : 0 ≤ Vbar) (hc : 0 ≤ c) (ht : t₀ ≤ t)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hVd : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hdec : ∀ s ∈ Set.Icc t₀ t, Vbar < V s → V' s ≤ -α₃ (V s) + c) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) +
      max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c)) :=
  lyapunov_kInf_isps_comparison_Icc hα₃ hVbar hc ht
    (hV_cont.mono Set.Icc_subset_Ici_self) (fun s hs ↦ hVd s hs.1)
    (fun s hs ↦ hdec s (Ico_subset_Icc_self hs))

/-- **Nonlinear $\mathcal{K}_\infty$ Lyapunov comparison theorem** on `[t₀, ∞)`:
if `V` is continuous with right derivative `V' s` on `[t₀, ∞)` satisfying
`V' s ≤ -α₃ (V s) + c` on `[t₀, t]` (`c ≥ 0`, `t₀ ≤ t`), then
`V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) + Dynamics.invClassKInf α₃ hα₃ (2 * c)`. -/
theorem lyapunov_kInf_comparison {α₃ V V' : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {c t₀ t : ℝ} (hc : 0 ≤ c) (ht : t₀ ≤ t)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hVd : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hdec : ∀ s ∈ Set.Icc t₀ t, V' s ≤ -α₃ (V s) + c) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) +
      Dynamics.invClassKInf α₃ hα₃ (2 * c) := by
  have h := lyapunov_kInf_isps_comparison hα₃ le_rfl hc ht hV_cont hVd (fun s hs _ ↦ hdec s hs)
  rwa [max_eq_right (Dynamics.invClassKInf_mem_Ici hα₃ (by positivity : 0 ≤ 2 * c))] at h

/-- **Nonlinear $\mathcal{K}_\infty$ ISpS Lyapunov comparison theorem (absolutely continuous / a.e.
form)** on `[t₀, t]`. -/
theorem lyapunov_kInf_isps_comparison_ac {α₃ V V' : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {Vbar c t₀ t : ℝ} (hVbar : 0 ≤ Vbar) (hc : 0 ≤ c) (ht : t₀ ≤ t)
    (hV_ac : AbsolutelyContinuousOnInterval V t₀ t)
    (hVd : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), HasDerivAt V (V' s) s)
    (hdec : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
      Vbar < V s → V' s ≤ -α₃ (V s) + c) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) +
      max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c)) := by
  let R : ℝ := max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c))
  have hR : 0 ≤ R := hVbar.trans (le_max_left _ _)
  by_cases h_hit : ∃ t₁ ∈ Set.Icc t₀ t, V t₁ ≤ R
  · have hdec_bar : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), R < V s → V' s ≤ 0 :=
      hdec.mono fun s hs hgt ↦ (decay_bound_of_above_barrier hα₃ hVbar hc hgt hs).2
    have hVt_le : V t ≤ R := le_of_le_barrier_ac ht hV_ac hVd hdec_bar h_hit
    linarith [lyapunovDecayBeta_nonneg hα₃ (V t₀) (t - t₀)]
  · push Not at h_hit
    have hV_pos : ∀ s ∈ Set.Icc t₀ t, 0 < V s := fun s hs ↦ hR.trans_lt (h_hit s hs)
    have hdec_sc : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
        V' s ≤ -lyapunovScale α₃ (V s) := by
      filter_upwards [hdec, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
      exact (decay_bound_of_above_barrier hα₃ hVbar hc (h_hit s hs_mem) hs).1
    have hV_decay := phi_sub_le_ac hα₃ ht hV_pos hV_ac hVd hdec_sc
    linarith

/-- **Nonlinear $\mathcal{K}_\infty$ Lyapunov comparison theorem (absolutely continuous / a.e.
form)** on `[t₀, t]`. -/
theorem lyapunov_kInf_comparison_ac {α₃ V V' : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {c t₀ t : ℝ} (hc : 0 ≤ c) (ht : t₀ ≤ t)
    (hV_ac : AbsolutelyContinuousOnInterval V t₀ t)
    (hVd : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), HasDerivAt V (V' s) s)
    (hdec : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), V' s ≤ -α₃ (V s) + c) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) +
      Dynamics.invClassKInf α₃ hα₃ (2 * c) := by
  have h := lyapunov_kInf_isps_comparison_ac hα₃ le_rfl hc ht hV_ac hVd
    (hdec.mono fun s hs _ ↦ hs)
  rwa [max_eq_right (Dynamics.invClassKInf_mem_Ici hα₃ (by positivity : 0 ≤ 2 * c))] at h

private lemma ac_and_ae_deriv_of_continuousOn_hasDerivAt {V V' : ℝ → ℝ} {t₀ t : ℝ}
    (ht : t₀ ≤ t) (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hVd : ∀ s ∈ Set.Ici t₀, HasDerivAt V (V' s) s)
    (hV'_int : IntervalIntegrable V' MeasureTheory.volume t₀ t) :
    AbsolutelyContinuousOnInterval V t₀ t ∧
      ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), HasDerivAt V (V' s) s :=
  ⟨ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (hV_cont.mono (uIcc_of_le ht ▸ Set.Icc_subset_Ici_self)) countable_empty
      (fun s hs ↦ hVd s ((min_eq_left ht ▸ hs.1.1).le)) hV'_int,
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ hVd s hs.1⟩

/-- **Nonlinear $\mathcal{K}_\infty$ ISpS Lyapunov comparison theorem (a.e. dissipation
inequality)** for `V` continuous and differentiable on `[t₀, ∞)` with interval-integrable
derivative `V'`. -/
theorem lyapunov_kInf_isps_comparison_ae {α₃ V V' : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {Vbar c t₀ t : ℝ} (hVbar : 0 ≤ Vbar) (hc : 0 ≤ c) (ht : t₀ ≤ t)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hVd : ∀ s ∈ Set.Ici t₀, HasDerivAt V (V' s) s)
    (hV'_int : IntervalIntegrable V' MeasureTheory.volume t₀ t)
    (hdec : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
      Vbar < V s → V' s ≤ -α₃ (V s) + c) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) +
      max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * c)) := by
  obtain ⟨hV_ac, hVd_ae⟩ := ac_and_ae_deriv_of_continuousOn_hasDerivAt ht hV_cont hVd hV'_int
  exact lyapunov_kInf_isps_comparison_ac hα₃ hVbar hc ht hV_ac hVd_ae hdec

/-- **Nonlinear $\mathcal{K}_\infty$ Lyapunov comparison theorem (a.e. dissipation inequality)**
for `V` continuous and differentiable on `[t₀, ∞)` with interval-integrable derivative `V'`. -/
theorem lyapunov_kInf_comparison_ae {α₃ V V' : ℝ → ℝ} (hα₃ : IsClassKInf α₃)
    {c t₀ t : ℝ} (hc : 0 ≤ c) (ht : t₀ ≤ t)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hVd : ∀ s ∈ Set.Ici t₀, HasDerivAt V (V' s) s)
    (hV'_int : IntervalIntegrable V' MeasureTheory.volume t₀ t)
    (hdec : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t), V' s ≤ -α₃ (V s) + c) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) +
      Dynamics.invClassKInf α₃ hα₃ (2 * c) := by
  obtain ⟨hV_ac, hVd_ae⟩ := ac_and_ae_deriv_of_continuousOn_hasDerivAt ht hV_cont hVd hV'_int
  exact lyapunov_kInf_comparison_ac hα₃ hc ht hV_ac hVd_ae hdec

private lemma isClassK_add_le {γ : ℝ → ℝ} (hγ : IsClassK γ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : γ (a + b) ≤ γ (2 * a) + γ (2 * b) := by
  rcases le_total a b with hab | hba
  · have h1 : γ (a + b) ≤ γ (2 * b) :=
      hγ.monotoneOn (add_nonneg ha hb) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    exact h1.trans (le_add_of_nonneg_left (hγ.nonneg (by linarith)))
  · have h1 : γ (a + b) ≤ γ (2 * a) :=
      hγ.monotoneOn (add_nonneg ha hb) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    exact h1.trans (le_add_of_nonneg_right (hγ.nonneg (by linarith)))

private lemma lyapunov_iss_gains {α₁ α₂ α₃ α₄ : ℝ → ℝ}
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassK α₂) (hα₃ : IsClassKInf α₃) (hα₄ : IsClassK α₄) :
    IsClassK (Dynamics.invClassKInf α₁ hα₁) ∧
      IsClassKL (fun r s ↦
        Dynamics.invClassKInf α₁ hα₁ (2 * lyapunovDecayBeta α₃ hα₃ (α₂ r) s)) ∧
      IsClassK (fun r ↦
        Dynamics.invClassKInf α₁ hα₁ (2 * Dynamics.invClassKInf α₃ hα₃ (2 * α₄ r))) := by
  have hinv₁ := (Dynamics.isClassKInf_invClassKInf hα₁).isClassK
  have hinv₃ := (Dynamics.isClassKInf_invClassKInf hα₃).isClassK
  exact ⟨hinv₁,
    (((isClassKL_lyapunovDecayBeta hα₃).comp_left hα₂).const_mul zero_lt_two).comp_outer hinv₁,
    (hinv₁.comp (isClassK_mul_left zero_lt_two)).comp
      ((hinv₃.comp (isClassK_mul_left zero_lt_two)).comp hα₄)⟩

private lemma lyapunov_iss_finish {E : Type*} [NormedAddCommGroup E]
    {α₁ α₃ : ℝ → ℝ} {V : ℝ → ℝ} {x xStar : ℝ → E} {t₀ t r₀ R₀ : ℝ}
    (hα₁ : IsClassKInf α₁) (hα₃ : IsClassKInf α₃)
    (hinv₁ : IsClassK (Dynamics.invClassKInf α₁ hα₁))
    (hlow : α₁ ‖x t - xStar t‖ ≤ V t) (hR₀ : 0 ≤ R₀)
    (hV_bound : V t ≤ lyapunovDecayBeta α₃ hα₃ r₀ (t - t₀) + R₀) :
    ‖x t - xStar t‖ ≤
      Dynamics.invClassKInf α₁ hα₁ (2 * lyapunovDecayBeta α₃ hα₃ r₀ (t - t₀)) +
        Dynamics.invClassKInf α₁ hα₁ (2 * R₀) :=
  (Dynamics.le_invClassKInf_of_le hα₁ (norm_nonneg _)
    (add_nonneg (lyapunovDecayBeta_nonneg hα₃ _ _) hR₀) (hlow.trans hV_bound)).trans
    (isClassK_add_le hinv₁ (lyapunovDecayBeta_nonneg hα₃ _ _) hR₀)

private lemma lyapunov_isps_V_bound_continuous {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {α₁ α₂ α₃ α₄ V V' : ℝ → ℝ} {x xStar : ℝ → E} {u : ℝ → F}
    {Vbar t₀ t : ℝ} (hVbar : 0 ≤ Vbar) (ht : t₀ ≤ t)
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassK α₂) (hα₃ : IsClassKInf α₃) (hα₄ : IsClassK α₄)
    (hlow0 : α₁ ‖x t₀ - xStar t₀‖ ≤ V t₀) (hup0 : V t₀ ≤ α₂ ‖x t₀ - xStar t₀‖)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hVd : ∀ s ≥ t₀, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hdec : ∀ s ≥ t₀, Vbar < V s → V' s ≤ -α₃ (V s) + α₄ ‖u s‖) :
    V t ≤ lyapunovDecayBeta α₃ hα₃ (α₂ ‖x t₀ - xStar t₀‖) (t - t₀) +
      max Vbar (Dynamics.invClassKInf α₃ hα₃ (2 * α₄ (essSupNormOn u t₀ t).toReal)) := by
  have hV_nn : 0 ≤ V t₀ := (hα₁.isClassK.nonneg (norm_nonneg _)).trans hlow0
  have h2α₄_nn : 0 ≤ 2 * α₄ (essSupNormOn u t₀ t).toReal :=
    mul_nonneg zero_le_two (hα₄.nonneg ENNReal.toReal_nonneg)
  have hR₀ := Dynamics.invClassKInf_mem_Ici hα₃ h2α₄_nn
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [sub_self, lyapunovDecayBeta_zero_right_of_nonneg hα₃ (hα₂.nonneg (norm_nonneg _))]
    have hR₀_nn : 0 ≤ Dynamics.invClassKInf α₃ hα₃ (2 * α₄ (essSupNormOn u t₀ t₀).toReal) := hR₀
    have hmax := le_max_right Vbar
      (Dynamics.invClassKInf α₃ hα₃ (2 * α₄ (essSupNormOn u t₀ t₀).toReal))
    linarith
  · have hc : 0 ≤ α₄ (essSupNormOn u t₀ t).toReal := hα₄.nonneg ENNReal.toReal_nonneg
    have hdec_t : ∀ s ∈ Set.Icc t₀ t,
        Vbar < V s → V' s ≤ -α₃ (V s) + α₄ (essSupNormOn u t₀ t).toReal := fun s hs hgt ↦ by
      have hns := norm_le_toReal_essSupNormOn_of_continuousOn hlt
        (hu_cont.mono Set.Icc_subset_Ici_self) hs
      linarith [hdec s hs.1 hgt, hα₄.monotoneOn (norm_nonneg _) ENNReal.toReal_nonneg hns]
    have hcmp := lyapunov_kInf_isps_comparison hα₃ hVbar hc hlt.le hV_cont hVd hdec_t
    have hbeta_mono : lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) ≤
        lyapunovDecayBeta α₃ hα₃ (α₂ ‖x t₀ - xStar t₀‖) (t - t₀) :=
      ((isClassKL_lyapunovDecayBeta hα₃).isClassK_left (sub_nonneg.mpr hlt.le)).monotoneOn
        hV_nn (hα₂.nonneg (norm_nonneg _)) hup0
    linarith

/-- **ISS Lyapunov-to-trajectory bridge (continuous-input right-derivative form)**:
class-$\mathcal{K}_\infty$ / $\mathcal{K}$ sandwich `α₁ ‖x - x*‖ ≤ V ≤ α₂ ‖x - x*‖` and
dissipation `V' ≤ -α₃ V + α₄ ‖u‖` imply `HasISSBound` with explicit `ODE.IsClassKL` and
`ODE.IsClassK` gains depending only on `(α₁, α₂, α₃, α₄)`. -/
theorem hasISSBound_of_lyapunov {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α₁ α₂ α₃ α₄ V V' : ℝ → ℝ} {x xStar : ℝ → E} {u : ℝ → F} {t₀ : ℝ}
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassK α₂) (hα₃ : IsClassKInf α₃) (hα₄ : IsClassK α₄)
    (hlow : ∀ s ≥ t₀, α₁ ‖x s - xStar s‖ ≤ V s)
    (hup : ∀ s ≥ t₀, V s ≤ α₂ ‖x s - xStar s‖)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hVd : ∀ s ≥ t₀, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hdec : ∀ s ≥ t₀, V' s ≤ -α₃ (V s) + α₄ ‖u s‖) :
    let β : ℝ → ℝ → ℝ := fun r s ↦
      Dynamics.invClassKInf α₁ hα₁ (2 * lyapunovDecayBeta α₃ hα₃ (α₂ r) s)
    let κ : ℝ → ℝ := fun r ↦
      Dynamics.invClassKInf α₁ hα₁ (2 * Dynamics.invClassKInf α₃ hα₃ (2 * α₄ r))
    IsClassKL β ∧ IsClassK κ ∧ HasISSBound β κ xStar u x t₀ := by
  intro β κ
  obtain ⟨hinv₁, hβ_kl, hκ_k⟩ := lyapunov_iss_gains hα₁ hα₂ hα₃ hα₄
  refine ⟨hβ_kl, hκ_k, fun t ht _ ↦ ?_⟩
  have h2α₄_nn : 0 ≤ 2 * α₄ (essSupNormOn u t₀ t).toReal :=
    mul_nonneg zero_le_two (hα₄.nonneg ENNReal.toReal_nonneg)
  have hR₀ := Dynamics.invClassKInf_mem_Ici hα₃ h2α₄_nn
  have hV_bound := lyapunov_isps_V_bound_continuous le_rfl ht hα₁ hα₂ hα₃ hα₄
    (hlow t₀ le_rfl) (hup t₀ le_rfl) hV_cont hVd hu_cont (fun s hs _ ↦ hdec s hs)
  rw [max_eq_right hR₀] at hV_bound
  exact lyapunov_iss_finish hα₁ hα₃ hinv₁ (hlow t ht) hR₀ hV_bound

/-- **ISS Lyapunov-to-trajectory bridge (a.e. dissipation form)** without continuity of `u`. -/
theorem hasISSBound_of_lyapunov_ae {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α₁ α₂ α₃ α₄ V V' : ℝ → ℝ} {x xStar : ℝ → E} {u : ℝ → F} {t₀ : ℝ}
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassK α₂) (hα₃ : IsClassKInf α₃) (hα₄ : IsClassK α₄)
    (hlow : ∀ s ≥ t₀, α₁ ‖x s - xStar s‖ ≤ V s)
    (hup : ∀ s ≥ t₀, V s ≤ α₂ ‖x s - xStar s‖)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hVd : ∀ s ≥ t₀, HasDerivAt V (V' s) s)
    (hV'_int : ∀ t ≥ t₀, IntervalIntegrable V' MeasureTheory.volume t₀ t)
    (hdec : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici t₀), V' s ≤ -α₃ (V s) + α₄ ‖u s‖) :
    let β : ℝ → ℝ → ℝ := fun r s ↦
      Dynamics.invClassKInf α₁ hα₁ (2 * lyapunovDecayBeta α₃ hα₃ (α₂ r) s)
    let κ : ℝ → ℝ := fun r ↦
      Dynamics.invClassKInf α₁ hα₁ (2 * Dynamics.invClassKInf α₃ hα₃ (2 * α₄ r))
    IsClassKL β ∧ IsClassK κ ∧ HasISSBound β κ xStar u x t₀ := by
  intro β κ
  obtain ⟨hinv₁, hβ_kl, hκ_k⟩ := lyapunov_iss_gains hα₁ hα₂ hα₃ hα₄
  refine ⟨hβ_kl, hκ_k, fun t ht hu_fin ↦ ?_⟩
  have hV_nn : 0 ≤ V t₀ := (hα₁.isClassK.nonneg (norm_nonneg _)).trans (hlow t₀ le_rfl)
  have hc : 0 ≤ α₄ (essSupNormOn u t₀ t).toReal := hα₄.nonneg ENNReal.toReal_nonneg
  have h2α₄_nn : 0 ≤ 2 * α₄ (essSupNormOn u t₀ t).toReal := mul_nonneg zero_le_two hc
  have hdec_ae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
      V' s ≤ -α₃ (V s) + α₄ (essSupNormOn u t₀ t).toReal := by
    have hsub : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
        V' s ≤ -α₃ (V s) + α₄ ‖u s‖ :=
      ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hdec
    filter_upwards [hsub, ae_norm_le_toReal_essSupNormOn hu_fin] with s hs_dec hs_u
    linarith [hα₄.monotoneOn (norm_nonneg _) ENNReal.toReal_nonneg hs_u]
  have hcmp := lyapunov_kInf_comparison_ae hα₃ hc ht hV_cont hVd (hV'_int t ht) hdec_ae
  have hbeta_mono : lyapunovDecayBeta α₃ hα₃ (V t₀) (t - t₀) ≤
      lyapunovDecayBeta α₃ hα₃ (α₂ ‖x t₀ - xStar t₀‖) (t - t₀) :=
    ((isClassKL_lyapunovDecayBeta hα₃).isClassK_left (sub_nonneg.mpr ht)).monotoneOn
      hV_nn (hα₂.nonneg (norm_nonneg _)) (hup t₀ le_rfl)
  exact lyapunov_iss_finish hα₁ hα₃ hinv₁ (hlow t ht)
    (Dynamics.invClassKInf_mem_Ici hα₃ h2α₄_nn) (by linarith)

/-- **ISpS Lyapunov-to-trajectory bridge** with threshold `Vbar ≥ 0`: yields
`HasISpSBound` with explicit additive offset `Dynamics.invClassKInf α₁ hα₁ (2 * Vbar)`. -/
theorem hasISpSBound_of_lyapunov {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α₁ α₂ α₃ α₄ V V' : ℝ → ℝ} {x xStar : ℝ → E} {u : ℝ → F} {Vbar t₀ : ℝ}
    (hVbar : 0 ≤ Vbar) (hα₁ : IsClassKInf α₁) (hα₂ : IsClassK α₂) (hα₃ : IsClassKInf α₃)
    (hα₄ : IsClassK α₄)
    (hlow : ∀ s ≥ t₀, α₁ ‖x s - xStar s‖ ≤ V s)
    (hup : ∀ s ≥ t₀, V s ≤ α₂ ‖x s - xStar s‖)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hVd : ∀ s ≥ t₀, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hdec : ∀ s ≥ t₀, Vbar < V s → V' s ≤ -α₃ (V s) + α₄ ‖u s‖) :
    let β : ℝ → ℝ → ℝ := fun r s ↦
      Dynamics.invClassKInf α₁ hα₁ (2 * lyapunovDecayBeta α₃ hα₃ (α₂ r) s)
    let κ : ℝ → ℝ := fun r ↦
      Dynamics.invClassKInf α₁ hα₁ (2 * Dynamics.invClassKInf α₃ hα₃ (2 * α₄ r))
    let c₀ : ℝ := Dynamics.invClassKInf α₁ hα₁ (2 * Vbar)
    IsClassKL β ∧ IsClassK κ ∧ 0 ≤ c₀ ∧ HasISpSBound β κ c₀ xStar u x t₀ := by
  intro β κ c₀
  obtain ⟨hinv₁, hβ_kl, hκ_k⟩ := lyapunov_iss_gains hα₁ hα₂ hα₃ hα₄
  have hc₀ : 0 ≤ c₀ := Dynamics.invClassKInf_mem_Ici hα₁ (by positivity : 0 ≤ 2 * Vbar)
  refine ⟨hβ_kl, hκ_k, hc₀, fun t ht _ ↦ ?_⟩
  let R₀ : ℝ := Dynamics.invClassKInf α₃ hα₃ (2 * α₄ (essSupNormOn u t₀ t).toReal)
  have h2α₄_nn : 0 ≤ 2 * α₄ (essSupNormOn u t₀ t).toReal :=
    mul_nonneg zero_le_two (hα₄.nonneg ENNReal.toReal_nonneg)
  have hR₀ : 0 ≤ R₀ := Dynamics.invClassKInf_mem_Ici hα₃ h2α₄_nn
  have hmax_nn : 0 ≤ max Vbar R₀ := hVbar.trans (le_max_left _ _)
  have hV_bound := lyapunov_isps_V_bound_continuous hVbar ht hα₁ hα₂ hα₃ hα₄
    (hlow t₀ le_rfl) (hup t₀ le_rfl) hV_cont hVd hu_cont hdec
  have hsplit1 := lyapunov_iss_finish hα₁ hα₃ hinv₁ (hlow t ht) hmax_nn hV_bound
  have hsplit2 : Dynamics.invClassKInf α₁ hα₁ (2 * max Vbar R₀) ≤
      Dynamics.invClassKInf α₁ hα₁ (2 * R₀) + c₀ := by
    rw [mul_max_of_nonneg _ _ zero_le_two]
    rcases le_total (2 * Vbar) (2 * R₀) with hle | hle
    · rw [max_eq_right hle]; linarith [hc₀]
    · rw [max_eq_left hle]; linarith [hinv₁.nonneg (show (0 : ℝ) ≤ 2 * R₀ by positivity)]
  dsimp only [β, κ, c₀, R₀] at hsplit1 hsplit2 ⊢
  linarith

end LyapunovComparisonKInf

/-! ## 4. Cascade ISS + Exponential IOS Composition Lemma -/

section CascadeIOS

/-- Pointwise addition preserves `ODE.IsClassKL`. -/
theorem isClassKL_add {β₁ β₂ : ℝ → ℝ → ℝ} (h₁ : IsClassKL β₁) (h₂ : IsClassKL β₂) :
    IsClassKL (fun r t ↦ β₁ r t + β₂ r t) := by
  refine ⟨fun t ht ↦ (h₁.isClassK_left ht).add (h₂.isClassK_left ht), fun r hr ↦ ⟨?_, ?_⟩⟩
  · intro t₁ ht₁ t₂ ht₂ hle
    exact add_le_add (h₁.antitoneOn_right hr ht₁ ht₂ hle)
      (h₂.antitoneOn_right hr ht₁ ht₂ hle)
  · simpa only [add_zero] using (h₁.tendsto_right hr).add (h₂.tendsto_right hr)

/-- Gain function `d ↦ κ (2 * d) + 2 * d` for an ISS–exponential-IOS cascade, depending solely
on `κ`. -/
def cascadeGain (κ : ℝ → ℝ) (d : ℝ) : ℝ := κ (2 * d) + 2 * d

/-- Definitional unfolding of `cascadeGain`. -/
theorem cascadeGain_def (κ : ℝ → ℝ) (d : ℝ) : cascadeGain κ d = κ (2 * d) + 2 * d := rfl
@[simp, grind =] theorem cascadeGain_apply (κ : ℝ → ℝ) (d : ℝ) :
    cascadeGain κ d = κ (2 * d) + 2 * d := rfl

/-- `cascadeGain κ` belongs to `ODE.IsClassK` whenever `κ` does. -/
theorem isClassK_cascadeGain {κ : ℝ → ℝ} (hκ : IsClassK κ) : IsClassK (cascadeGain κ) :=
  (hκ.comp (isClassK_mul_left zero_lt_two)).add (isClassK_mul_left zero_lt_two)

/-- Explicit class-$\mathcal{KL}$ transient decay function for the cascade of an ISS system `(β, κ)`
with an exponentially decaying IOS system of parameters `(C_σ, γ, σ)`. -/
noncomputable def cascadeBeta (β : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (C_σ γ σ r t : ℝ) : ℝ :=
  β r t + β (β r (t / 2) + κ (2 * C_σ * r)) (t / 2) +
    κ (2 * C_σ * r * Real.exp (-γ * σ * (t / 2))) + C_σ * r * Real.exp (-γ * σ * t)

/-- Definitional unfolding of `cascadeBeta`. -/
theorem cascadeBeta_def (β : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (C_σ γ σ r t : ℝ) :
    cascadeBeta β κ C_σ γ σ r t =
      β r t + β (β r (t / 2) + κ (2 * C_σ * r)) (t / 2) +
        κ (2 * C_σ * r * Real.exp (-γ * σ * (t / 2))) + C_σ * r * Real.exp (-γ * σ * t) := rfl
@[simp, grind =] theorem cascadeBeta_apply (β : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (C_σ γ σ r t : ℝ) :
    cascadeBeta β κ C_σ γ σ r t =
      β r t + β (β r (t / 2) + κ (2 * C_σ * r)) (t / 2) +
        κ (2 * C_σ * r * Real.exp (-γ * σ * (t / 2))) + C_σ * r * Real.exp (-γ * σ * t) := rfl

/-- `cascadeBeta β κ C_σ γ σ` belongs to `ODE.IsClassKL` whenever `IsClassKL β`, `IsClassK κ`,
`0 < C_σ`, `0 < γ`, and `0 < σ`. -/
theorem isClassKL_cascadeBeta {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} {C_σ γ σ : ℝ}
    (hβ : IsClassKL β) (hκ : IsClassK κ) (hC : 0 < C_σ) (hγ : 0 < γ) (hσ : 0 < σ) :
    IsClassKL (cascadeBeta β κ C_σ γ σ) := by
  let g : ℝ → ℝ → ℝ := fun r t ↦ β r (t / 2) + κ (2 * C_σ * r)
  have hg_k : ∀ t ≥ 0, IsClassK (fun r ↦ g r t) := fun t ht ↦
    (hβ.isClassK_left (by linarith)).add
      (hκ.comp (isClassK_mul_left (by positivity : 0 < 2 * C_σ)))
  have hg_nn : ∀ {r t : ℝ}, 0 ≤ r → 0 ≤ t → 0 ≤ g r t := fun {r t} hr ht ↦
    (hg_k t ht).nonneg hr
  have h2 : IsClassKL (fun r t ↦ β (g r t) (t / 2)) := by
    refine ⟨fun t ht ↦ (hβ.isClassK_left (by linarith)).comp (hg_k t ht), fun r hr ↦ ⟨?_, ?_⟩⟩
    · intro t₁ ht₁ t₂ ht₂ ht₁₂
      have ht₁_half : (0 : ℝ) ≤ t₁ / 2 := by linarith [Set.mem_Ici.mp ht₁]
      have ht₂_half : (0 : ℝ) ≤ t₂ / 2 := by linarith [Set.mem_Ici.mp ht₂]
      have hg_le : g r t₂ ≤ g r t₁ := by
        dsimp only [g]
        exact add_le_add (hβ.antitoneOn_right hr ht₁_half ht₂_half (by linarith)) le_rfl
      have hmono1 := (hβ.isClassK_left ht₂_half).monotoneOn
        (hg_nn hr ht₂) (hg_nn hr ht₁) hg_le
      have hmono2 := hβ.antitoneOn_right (hg_nn hr ht₁) ht₁_half ht₂_half (by linarith)
      exact hmono1.trans hmono2
    · refine squeeze_zero' ?_ ?_
        ((hβ.tendsto_right (hg_nn hr le_rfl)).comp (tendsto_id.atTop_div_const zero_lt_two))
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact hβ.nonneg (hg_nn hr ht) (by linarith)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have ht_half : (0 : ℝ) ≤ t / 2 := by linarith
        have hg_le : g r t ≤ g r 0 := by
          dsimp only [g]
          rw [zero_div]
          exact add_le_add (hβ.antitoneOn_right hr le_rfl ht_half ht_half) le_rfl
        exact (hβ.isClassK_left ht_half).monotoneOn (hg_nn hr ht) (hg_nn hr le_rfl) hg_le
  have h3 : IsClassKL (fun r t ↦ κ (2 * C_σ * r * Real.exp (-γ * σ * (t / 2)))) := by
    have hmul : IsClassKL (fun r t ↦ (2 * C_σ) * r * Real.exp (-(γ * σ / 2) * t)) :=
      isClassKL_mul_exp (by positivity : 0 < 2 * C_σ) (by positivity : 0 < γ * σ / 2)
    simpa only [Function.comp_def, show ∀ r t : ℝ,
      (2 * C_σ) * r * Real.exp (-(γ * σ / 2) * t) =
        2 * C_σ * r * Real.exp (-γ * σ * (t / 2)) by intro r t; congr 2; ring] using
      hmul.comp_outer hκ
  have h4 : IsClassKL (fun r t ↦ C_σ * r * Real.exp (-γ * σ * t)) := by
    simpa only [neg_mul] using isClassKL_mul_exp hC (mul_pos hγ hσ)
  exact isClassKL_add (isClassKL_add (isClassKL_add hβ h2) h3) h4

private lemma norm_toLp_le_add {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (a : E₁) (b : E₂) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [← Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg a, norm_nonneg b])

/-- **Explicit cascade ISS + exponential IOS composition bound (a.e. interval-norm form)** on
`WithLp 2 (E₁ × E₂)`, with gain `cascadeGain κ` depending solely on `κ`. -/
theorem norm_toLp_le_cascadeBeta_add_cascadeGain_ae {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {xTilde : ℝ → E₁} {e : ℝ → E₂} {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ}
    {C_σ γ σ D : ℝ} (z₀ : E₃)
    (hβ : IsClassKL β) (hκ : IsClassK κ)
    (hC : 0 < C_σ) (hγ : 0 < γ) (hσ : 0 < σ) (hD : 0 ≤ D)
    (hx : ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → essSupNormOn e t₀ t ≠ ⊤ →
      ‖xTilde t‖ ≤ β ‖xTilde t₀‖ (t - t₀) + κ (essSupNormOn e t₀ t).toReal)
    (he_ae : ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t →
      ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
        ‖e s‖ ≤ C_σ * ‖z₀‖ * Real.exp (-γ * σ * t₀) + D)
    (he_pt : ∀ t ≥ 0, ‖e t‖ ≤ C_σ * ‖z₀‖ * Real.exp (-γ * σ * t) + D) :
    ∀ t ≥ 0, ‖WithLp.toLp 2 (xTilde t, e t)‖ ≤
      cascadeBeta β κ C_σ γ σ ‖WithLp.toLp 2 (xTilde 0, z₀)‖ t + cascadeGain κ D := by
  intro t ht
  let r : ℝ := ‖WithLp.toLp 2 (xTilde 0, z₀)‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hx0_le : ‖xTilde 0‖ ≤ r := WithLp.norm_fst_le _ (WithLp.toLp 2 (xTilde 0, z₀))
  have hz0_le : ‖z₀‖ ≤ r := WithLp.norm_snd_le _ (WithLp.toLp 2 (xTilde 0, z₀))
  have hess_bd : ∀ t₀ t₁, 0 ≤ t₀ → t₀ ≤ t₁ →
      essSupNormOn e t₀ t₁ ≠ ⊤ ∧
        (essSupNormOn e t₀ t₁).toReal ≤ C_σ * r * Real.exp (-γ * σ * t₀) + D := by
    intro t₀ t₁ ht₀ ht₀₁
    have hM_nn : 0 ≤ C_σ * r * Real.exp (-γ * σ * t₀) + D := by positivity
    have hae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t₁),
        ‖e s‖ ≤ C_σ * r * Real.exp (-γ * σ * t₀) + D :=
      (he_ae t₀ t₁ ht₀ ht₀₁).mono fun s hs ↦ hs.trans (by gcongr)
    exact ⟨essSupNormOn_ne_top_of_ae_bound hae, toReal_essSupNormOn_le_of_ae_bound hM_nn hae⟩
  have het_le : ‖e t‖ ≤ C_σ * r * Real.exp (-γ * σ * t) + D :=
    (he_pt t ht).trans (by gcongr)
  have hnorm_sum := norm_toLp_le_add (xTilde t) (e t)
  rcases le_or_gt (C_σ * r) D with hCr_le | hD_lt
  · obtain ⟨hfin0, hess0⟩ := hess_bd 0 t le_rfl ht
    simp only [mul_zero, Real.exp_zero, mul_one] at hess0
    have hxt : ‖xTilde t‖ ≤ β r t + κ (2 * D) := by
      have h1 := hx 0 t le_rfl ht hfin0
      rw [sub_zero] at h1
      have hβ_le : β ‖xTilde 0‖ t ≤ β r t :=
        (hβ.isClassK_left ht).monotoneOn (norm_nonneg _) hr_nn hx0_le
      have hκ_le : κ (essSupNormOn e 0 t).toReal ≤ κ (2 * D) :=
        hκ.monotoneOn ENNReal.toReal_nonneg (show (0 : ℝ) ≤ 2 * D by positivity) (by linarith)
      linarith
    have het2 : ‖e t‖ ≤ 2 * D := by
      have hexp1 : Real.exp (-γ * σ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hγ hσ])
      have hmul : C_σ * r * Real.exp (-γ * σ * t) ≤ C_σ * r := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp1 (by positivity)
      linarith
    have h2_nn : 0 ≤ β (β r (t / 2) + κ (2 * C_σ * r)) (t / 2) :=
      hβ.nonneg (add_nonneg (hβ.nonneg hr_nn (by linarith)) (hκ.nonneg (by positivity)))
        (by linarith)
    have h3_nn : 0 ≤ κ (2 * C_σ * r * Real.exp (-γ * σ * (t / 2))) :=
      hκ.nonneg (by positivity)
    have h4_nn : 0 ≤ C_σ * r * Real.exp (-γ * σ * t) := by positivity
    rw [cascadeBeta_apply, cascadeGain_apply]
    linarith
  · have ht2_nn : 0 ≤ t / 2 := by linarith
    have ht2_le : t / 2 ≤ t := by linarith
    obtain ⟨hfin1, hess1⟩ := hess_bd 0 (t / 2) le_rfl ht2_nn
    simp only [mul_zero, Real.exp_zero, mul_one] at hess1
    have hx_mid : ‖xTilde (t / 2)‖ ≤ β r (t / 2) + κ (2 * C_σ * r) := by
      have h1 := hx 0 (t / 2) le_rfl ht2_nn hfin1
      rw [sub_zero] at h1
      have hβ_le : β ‖xTilde 0‖ (t / 2) ≤ β r (t / 2) :=
        (hβ.isClassK_left ht2_nn).monotoneOn (norm_nonneg _) hr_nn hx0_le
      have hκ_le : κ (essSupNormOn e 0 (t / 2)).toReal ≤ κ (2 * C_σ * r) :=
        hκ.monotoneOn ENNReal.toReal_nonneg (show (0 : ℝ) ≤ 2 * C_σ * r by positivity)
          (by linarith)
      linarith
    obtain ⟨hfin2, hess2⟩ := hess_bd (t / 2) t ht2_nn ht2_le
    have hxt : ‖xTilde t‖ ≤ β (β r (t / 2) + κ (2 * C_σ * r)) (t / 2) +
        κ (2 * C_σ * r * Real.exp (-γ * σ * (t / 2))) + κ (2 * D) := by
      have h1 := hx (t / 2) t ht2_nn ht2_le hfin2
      have ht_sub : t - t / 2 = t / 2 := by ring
      rw [ht_sub] at h1
      have hβ_le : β ‖xTilde (t / 2)‖ (t / 2) ≤ β (β r (t / 2) + κ (2 * C_σ * r)) (t / 2) :=
        (hβ.isClassK_left ht2_nn).monotoneOn (norm_nonneg _)
          (add_nonneg (hβ.nonneg hr_nn ht2_nn) (hκ.nonneg (by positivity))) hx_mid
      have hκ_le : κ (essSupNormOn e (t / 2) t).toReal ≤
          κ (C_σ * r * Real.exp (-γ * σ * (t / 2)) + D) :=
        hκ.monotoneOn ENNReal.toReal_nonneg
          (show (0 : ℝ) ≤ C_σ * r * Real.exp (-γ * σ * (t / 2)) + D by positivity) hess2
      have hκ_split := isClassK_add_le hκ
        (show (0 : ℝ) ≤ C_σ * r * Real.exp (-γ * σ * (t / 2)) by positivity) hD
      have hκ_mul : 2 * (C_σ * r * Real.exp (-γ * σ * (t / 2))) =
          2 * C_σ * r * Real.exp (-γ * σ * (t / 2)) := by ring
      rw [hκ_mul] at hκ_split
      linarith
    have hβ_nn : 0 ≤ β r t := hβ.nonneg hr_nn ht
    rw [cascadeBeta_apply, cascadeGain_apply]
    linarith

/-- **Explicit cascade ISS + exponential IOS composition bound** on `WithLp 2 (E₁ × E₂)`,
with gain `cascadeGain κ` depending solely on `κ`. -/
theorem norm_toLp_le_cascadeBeta_add_cascadeGain {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {xTilde : ℝ → E₁} {e : ℝ → E₂} {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ}
    {C_σ γ σ D : ℝ} (z₀ : E₃)
    (hβ : IsClassKL β) (hκ : IsClassK κ)
    (hC : 0 < C_σ) (hγ : 0 < γ) (hσ : 0 < σ) (hD : 0 ≤ D)
    (hx : ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → essSupNormOn e t₀ t ≠ ⊤ →
      ‖xTilde t‖ ≤ β ‖xTilde t₀‖ (t - t₀) + κ (essSupNormOn e t₀ t).toReal)
    (he : ∀ t ≥ 0, ‖e t‖ ≤ C_σ * ‖z₀‖ * Real.exp (-γ * σ * t) + D) :
    ∀ t ≥ 0, ‖WithLp.toLp 2 (xTilde t, e t)‖ ≤
      cascadeBeta β κ C_σ γ σ ‖WithLp.toLp 2 (xTilde 0, z₀)‖ t + cascadeGain κ D := by
  refine norm_toLp_le_cascadeBeta_add_cascadeGain_ae z₀ hβ hκ hC hγ hσ hD hx ?_ he
  intro t₀ t ht₀ _
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
  refine (he s (ht₀.trans hs.1)).trans (add_le_add ?_ le_rfl)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC.le (norm_nonneg _))
  nlinarith [hs.1, mul_pos hγ hσ]

/-- **Cascade ISS + exponential IOS composition theorem**:
if `xTilde` is ISS with respect to `e` with gains `(β, κ)` and `e` decays exponentially as
`‖e t‖ ≤ C_σ * ‖z₀‖ * exp (-γ * σ * t) + D`, then the composite state `(xTilde t, e t)` in
`WithLp 2 (E₁ × E₂)` satisfies an IOS bound with a class-$\mathcal{K}$ gain `κ'` depending
**only on `κ`** (independent of `C_σ, γ, σ, D, xTilde, e, z₀`) and a class-$\mathcal{KL}$
transient `β'`. -/
theorem cascade_iss_exp_ios {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} (hβ : IsClassKL β) (hκ : IsClassK κ) :
    ∃ κ' : ℝ → ℝ, IsClassK κ' ∧
      ∀ {C_σ γ σ D : ℝ}, 0 < C_σ → 0 < γ → 0 < σ → 0 ≤ D →
      ∀ {xTilde : ℝ → E₁} {e : ℝ → E₂} {z₀ : E₃},
        (∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → essSupNormOn e t₀ t ≠ ⊤ →
          ‖xTilde t‖ ≤ β ‖xTilde t₀‖ (t - t₀) + κ (essSupNormOn e t₀ t).toReal) →
        (∀ t ≥ 0, ‖e t‖ ≤ C_σ * ‖z₀‖ * Real.exp (-γ * σ * t) + D) →
        ∃ β' : ℝ → ℝ → ℝ, IsClassKL β' ∧
          ∀ t ≥ 0, ‖WithLp.toLp 2 (xTilde t, e t)‖ ≤
            β' ‖WithLp.toLp 2 (xTilde 0, z₀)‖ t + κ' D :=
  ⟨cascadeGain κ, isClassK_cascadeGain hκ,
    fun {_ _ _ _} hC hγ hσ hD {_ _ _} hx he ↦
      ⟨cascadeBeta β κ _ _ _, isClassKL_cascadeBeta hβ hκ hC hγ hσ,
        norm_toLp_le_cascadeBeta_add_cascadeGain _ hβ hκ hC hγ hσ hD hx he⟩⟩

/-- **Cascade ISS + exponential IOS composition theorem (a.e. interval-norm form)**:
version using `∀ᵐ s ∂volume.restrict (Icc t₀ t)` exponential bounds on `e` alongside the
pointwise terminal bound at `t ≥ 0`. -/
theorem cascade_iss_exp_ios_ae {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {β : ℝ → ℝ → ℝ} {κ : ℝ → ℝ} (hβ : IsClassKL β) (hκ : IsClassK κ) :
    ∃ κ' : ℝ → ℝ, IsClassK κ' ∧
      ∀ {C_σ γ σ D : ℝ}, 0 < C_σ → 0 < γ → 0 < σ → 0 ≤ D →
      ∀ {xTilde : ℝ → E₁} {e : ℝ → E₂} {z₀ : E₃},
        (∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → essSupNormOn e t₀ t ≠ ⊤ →
          ‖xTilde t‖ ≤ β ‖xTilde t₀‖ (t - t₀) + κ (essSupNormOn e t₀ t).toReal) →
        (∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t →
          ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
            ‖e s‖ ≤ C_σ * ‖z₀‖ * Real.exp (-γ * σ * t₀) + D) →
        (∀ t ≥ 0, ‖e t‖ ≤ C_σ * ‖z₀‖ * Real.exp (-γ * σ * t) + D) →
        ∃ β' : ℝ → ℝ → ℝ, IsClassKL β' ∧
          ∀ t ≥ 0, ‖WithLp.toLp 2 (xTilde t, e t)‖ ≤
            β' ‖WithLp.toLp 2 (xTilde 0, z₀)‖ t + κ' D :=
  ⟨cascadeGain κ, isClassK_cascadeGain hκ,
    fun {_ _ _ _} hC hγ hσ hD {_ _ _} hx he_ae he_pt ↦
      ⟨cascadeBeta β κ _ _ _, isClassKL_cascadeBeta hβ hκ hC hγ hσ,
        norm_toLp_le_cascadeBeta_add_cascadeGain_ae _ hβ hκ hC hγ hσ hD hx he_ae he_pt⟩⟩

end CascadeIOS

/-! ## 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Active witness for `lyapunov_kInf_comparison` with the nonlinear dissipation rate
`α₃(r) = r ^ 3` on a constant trajectory `V ≡ 0`. -/
theorem lyapunov_kInf_comparison_pow_three_witness :
    IsClassKInf (fun r : ℝ ↦ r ^ 3) ∧
      IsClassKL (lyapunovDecayBeta (fun r : ℝ ↦ r ^ 3) (isClassKInf_pow (by decide))) :=
  ⟨isClassKInf_pow (by decide), isClassKL_lyapunovDecayBeta (isClassKInf_pow (by decide))⟩

/-- Active witness for `cascade_iss_exp_ios` on exponential scalar trajectories
`xTilde t = exp (-t)` and `e t = exp (-2 * t)`. -/
theorem cascade_iss_exp_ios_active_witness :
    ∃ β' : ℝ → ℝ → ℝ, IsClassKL β' ∧
      ∀ t ≥ (0 : ℝ), ‖WithLp.toLp 2 (Real.exp (-t), Real.exp (-2 * t))‖ ≤
        β' ‖WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))‖ t + cascadeGain id 0 := by
  have hβ : IsClassKL (fun r t : ℝ ↦ 1 * r * Real.exp (-1 * t)) :=
    isClassKL_mul_exp zero_lt_one zero_lt_one
  refine ⟨cascadeBeta (fun r t : ℝ ↦ 1 * r * Real.exp (-1 * t)) id 1 1 2,
    isClassKL_cascadeBeta hβ isClassK_id zero_lt_one zero_lt_one zero_lt_two, fun t ht ↦ ?_⟩
  have hbound := norm_toLp_le_cascadeBeta_add_cascadeGain (E₁ := ℝ) (E₂ := ℝ) (E₃ := ℝ)
    (xTilde := fun s ↦ Real.exp (-s)) (e := fun s ↦ Real.exp (-2 * s)) (1 : ℝ) hβ
    isClassK_id zero_lt_one zero_lt_one zero_lt_two le_rfl ?_ ?_ t ht
  · simpa only [neg_zero, Real.exp_zero] using hbound
  · intro t₀ t₁ ht₀ ht₀₁ _
    have h1 : Real.exp (-t₁) ≤ Real.exp (-t₀) * Real.exp (-(t₁ - t₀)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hnn : 0 ≤ Real.exp (-t₁) := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [id] using h1.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  · intro s _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one, one_mul, add_zero]
    exact Real.exp_le_exp.mpr (by linarith)

end Witnesses

end Papers.arxiv_2403_19088
