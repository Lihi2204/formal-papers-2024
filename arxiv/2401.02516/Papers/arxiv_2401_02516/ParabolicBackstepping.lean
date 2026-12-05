/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis,
   Miroslav Krstic, James B. Rawlings, "Moving-Horizon Estimators for Hyperbolic and Parabolic
   PDEs in 1-D", arXiv:2401.02516 (v1), https://arxiv.org/abs/2401.02516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import PaperLib.Analysis.PDE.DirichletHeat.SpectralH2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2401_02516.Defs
public import Papers.arxiv_2401_02516.ParabolicKernel

import PaperLib.Analysis.IntegralEquation.Volterra.SobolevMapping
import PaperLib.Analysis.IntegralEquation.Volterra.TriangularInversion
import PaperLib.Analysis.PDE.DirichletHeat.StrongSolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Parabolic Backstepping Operators on $L^2((0, 1))$ and $H^2((0, 1))$ (`arXiv:2401.02516`)

Bounded linear forward and inverse backstepping operators $(I + V_l^*)$ and $(I - V_k^*)$ on
`DirichletHeat.L2₀` and `DirichletHeat.H2₀`, their operator-norm estimates, two-sided inversion,
trace formulas, and almost-everywhere weak second derivatives.

## Main declarations

* `Papers.arxiv_2401_02516.backsteppingForwardL2`,
  `Papers.arxiv_2401_02516.backsteppingInverseL2`,
  `Papers.arxiv_2401_02516.coeFn_backsteppingForwardL2`,
  `Papers.arxiv_2401_02516.coeFn_backsteppingInverseL2`,
  `Papers.arxiv_2401_02516.norm_backsteppingForwardL2_le`,
  `Papers.arxiv_2401_02516.norm_backsteppingInverseL2_le`,
  `Papers.arxiv_2401_02516.backsteppingInverseL2_forward`,
  `Papers.arxiv_2401_02516.backsteppingForwardL2_inverse`.
* `Papers.arxiv_2401_02516.backsteppingForwardH2`,
  `Papers.arxiv_2401_02516.backsteppingInverseH2`,
  `Papers.arxiv_2401_02516.value_backsteppingForwardH2`,
  `Papers.arxiv_2401_02516.value_backsteppingInverseH2`,
  `Papers.arxiv_2401_02516.backsteppingInverseH2_forward`,
  `Papers.arxiv_2401_02516.backsteppingForwardH2_inverse`,
  `Papers.arxiv_2401_02516.h2Rep_backsteppingForwardH2`,
  `Papers.arxiv_2401_02516.h2Rep_backsteppingInverseH2`,
  `Papers.arxiv_2401_02516.h2Rep_backsteppingForwardH2_zero`,
  `Papers.arxiv_2401_02516.h2Rep_backsteppingForwardH2_one`,
  `Papers.arxiv_2401_02516.h2Rep_backsteppingInverseH2_zero`,
  `Papers.arxiv_2401_02516.h2Rep_backsteppingInverseH2_one`,
  `Papers.arxiv_2401_02516.h2DerivRep_backsteppingInverseH2`,
  `Papers.arxiv_2401_02516.h2DerivRep_backsteppingInverseH2_one`,
  `Papers.arxiv_2401_02516.ae_h2SecondDerivLp_backsteppingForwardH2`,
  `Papers.arxiv_2401_02516.ae_h2SecondDerivLp_backsteppingInverseH2`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v1`, Section III):
  * Error backstepping transformation (`\label{eq:parabolicError1}`--
    `\label{eq:parabolicWError3}`, L357-372), inverse transform (L400), and observer
    backstepping transform (`\label{eq:parabolicUhatBckstep}`, L440).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set Topology intervalIntegral DirichletHeat TauCeti
open scoped ContDiff ENNReal InnerProductSpace Interval Real

/-! ### 1. Bounded Backstepping Operators on $L^2((0, 1))$ and $H^2((0, 1))$ -/

section BacksteppingOperators

private lemma isFiniteMeasure_Ioo_zero_one :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma memLp_two_Ioo_of_continuousOn' {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
    M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hM x (Ioo_subset_Icc_self hx))

private lemma integrableOn_Icc_of_memLp_Ioo' {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn u (Icc (0 : ℝ) 1) volume := by
  have := isFiniteMeasure_Ioo_zero_one
  have h1 : IntegrableOn u (Ioo (0 : ℝ) 1) volume := hu.integrable one_le_two
  rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma intervalIntegrable_kernel_mul_of_memLp {m : ℝ → ℝ → ℝ}
    (hm : ContinuousOn m.uncurry (triangleIcc 0 1))
    {M : ℝ} (hM : ∀ p ∈ triangleIcc (0 : ℝ) 1, |m p.1 p.2| ≤ M)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y ↦ m y x * u y) volume x 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo x 1)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2]
  have hm_c : ContinuousOn (fun y ↦ m y x) (Icc x 1) :=
    hm.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ mem_triangleIcc.2 ⟨hx.1, hy.1, hy.2⟩
  have hm_lp : MemLp (fun y ↦ m y x) 2 (volume.restrict (Ioo x 1)) :=
    MemLp.of_bound ((hm_c.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self) M
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          exact hM (y, x) (mem_triangleIcc.2 ⟨hx.1, hy.1.le, hy.2.le⟩))
  have hu_lp : MemLp u 2 (volume.restrict (Ioo x 1)) :=
    hu.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hx.1) le_rfl)
  exact hm_lp.integrable_mul hu_lp

private lemma memLp_backsteppingStep {m : ℝ → ℝ → ℝ}
    (hm : ContinuousOn m.uncurry (triangleIcc 0 1)) (σ : ℝ) (f : L2₀) :
    MemLp (fun x ↦ (f : ℝ → ℝ) x + σ * volterraUpperIntegral m 1 (f : ℝ → ℝ) x) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hc : ContinuousOn (volterraUpperIntegral m 1 (f : ℝ → ℝ)) (Icc 0 1) :=
    continuousOn_volterraUpperIntegral_of_integrableOn hm
      (integrableOn_Icc_of_memLp_Ioo' (Lp.memLp f))
  exact (Lp.memLp f).add ((memLp_two_Ioo_of_continuousOn' hc).const_smul σ)

private def backsteppingStepL2 (m : ℝ → ℝ → ℝ) (hm : ContinuousOn m.uncurry (triangleIcc 0 1))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ p ∈ triangleIcc (0 : ℝ) 1, |m p.1 p.2| ≤ M)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : L2₀ →L[ℝ] L2₀ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_backsteppingStep hm σ f).toLp _
      map_add' := fun f g ↦ by
        ext1
        have hae : ((f + g : L2₀) : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
            fun y ↦ (f : ℝ → ℝ) y + (g : ℝ → ℝ) y := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]; exact Lp.coeFn_add f g
        filter_upwards [(memLp_backsteppingStep hm σ (f + g)).coeFn_toLp,
          (memLp_backsteppingStep hm σ f).coeFn_toLp,
          (memLp_backsteppingStep hm σ g).coeFn_toLp,
          Lp.coeFn_add ((memLp_backsteppingStep hm σ f).toLp _)
            ((memLp_backsteppingStep hm σ g).toLp _),
          Lp.coeFn_add f g, ae_restrict_mem measurableSet_Ioo] with x hfg hf hg hsum hadd hx
        have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
        have hcongr : volterraUpperIntegral m 1 ((f + g : L2₀) : ℝ → ℝ) x =
            volterraUpperIntegral m 1 (fun y ↦ (f : ℝ → ℝ) y + (g : ℝ → ℝ) y) x := by
          rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae] with y hy hyI
          rw [uIoc_of_le hxI.2] at hyI; rw [hy ⟨hxI.1.trans hyI.1.le, hyI.2⟩]
        have hVadd : volterraUpperIntegral m 1 (fun y ↦ (f : ℝ → ℝ) y + (g : ℝ → ℝ) y) x =
            volterraUpperIntegral m 1 (f : ℝ → ℝ) x + volterraUpperIntegral m 1 (g : ℝ → ℝ) x := by
          rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply, volterraUpperIntegral_apply]
          simp_rw [mul_add]
          exact intervalIntegral.integral_add
            (intervalIntegrable_kernel_mul_of_memLp hm hM (Lp.memLp f) hxI)
            (intervalIntegrable_kernel_mul_of_memLp hm hM (Lp.memLp g) hxI)
        rw [hfg, hsum, Pi.add_apply, hf, hg, hadd, Pi.add_apply, hcongr, hVadd]; ring
      map_smul' := fun c f ↦ by
        ext1
        have hae : ((c • f : L2₀) : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
            fun y ↦ c * (f : ℝ → ℝ) y := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          exact (Lp.coeFn_smul c f).mono fun _ h ↦ h
        filter_upwards [(memLp_backsteppingStep hm σ (c • f)).coeFn_toLp,
          (memLp_backsteppingStep hm σ f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_backsteppingStep hm σ f).toLp _),
          Lp.coeFn_smul c f, ae_restrict_mem measurableSet_Ioo] with x hcf hf hsm hsmf hx
        have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
        have hcongr : volterraUpperIntegral m 1 ((c • f : L2₀) : ℝ → ℝ) x =
            c * volterraUpperIntegral m 1 (f : ℝ → ℝ) x := by
          rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply,
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae] with y hy hyI
          rw [uIoc_of_le hxI.2] at hyI; rw [hy ⟨hxI.1.trans hyI.1.le, hyI.2⟩]; ring
        dsimp only [RingHom.id_apply]
        rw [hcf, hsm, Pi.smul_apply, smul_eq_mul, hf, hsmf, Pi.smul_apply, smul_eq_mul, hcongr]
        ring }
    (1 + M) fun f ↦ by
      let v : L2₀ := (memLp_backsteppingStep hm σ f).toLp _
      have hsq_v : ‖v‖ ^ 2 = ∫ x in (0 : ℝ)..1,
          ((f : ℝ → ℝ) x + σ * volterraUpperIntegral m 1 (f : ℝ → ℝ) x) ^ 2 := by
        rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq v,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ((memLp_backsteppingStep hm σ f).coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢; rw [hx, Real.norm_eq_abs, sq_abs]
      have hsq_f : ‖f‖ ^ 2 = ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x ^ 2 := by
        rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])
      have hbound : ‖v‖ ^ 2 ≤ ((1 + M) * ‖f‖) ^ 2 := by
        rw [hsq_v, mul_pow, hsq_f]
        rcases hσ with rfl | rfl
        · simpa using integral_sq_add_volterraUpperIntegral_le (a := (0 : ℝ)) (b := 1)
            zero_le_one hm hM (Lp.memLp f)
        · simpa [sub_eq_add_neg] using integral_sq_sub_volterraUpperIntegral_le (a := (0 : ℝ))
            (b := 1) zero_le_one hm hM (Lp.memLp f)
      change ‖v‖ ≤ (1 + M) * ‖f‖
      rw [← abs_of_nonneg (norm_nonneg v),
        ← abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg f))]
      exact sq_le_sq.1 hbound

private lemma coeFn_backsteppingStepL2 (m : ℝ → ℝ → ℝ)
    (hm : ContinuousOn m.uncurry (triangleIcc 0 1)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ triangleIcc (0 : ℝ) 1, |m p.1 p.2| ≤ M) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (f : L2₀) :
    (backsteppingStepL2 m hm M hM0 hM σ hσ f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (f : ℝ → ℝ) x + σ * volterraUpperIntegral m 1 (f : ℝ → ℝ) x :=
  (memLp_backsteppingStep hm σ f).coeFn_toLp

private lemma norm_backsteppingStepL2_le (m : ℝ → ℝ → ℝ)
    (hm : ContinuousOn m.uncurry (triangleIcc 0 1)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ triangleIcc (0 : ℝ) 1, |m p.1 p.2| ≤ M) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ‖backsteppingStepL2 m hm M hM0 hM σ hσ‖ ≤ 1 + M :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Bounded linear forward backstepping operator $(I + V_l^*)$ on $L^2((0, 1))$, mapping
$\tilde{u} \mapsto \tilde{w} = \tilde{u} + \int_x^1 l(y, x) \tilde{u}(y)\,dy$. -/
def backsteppingForwardL2 (lam : ℝ → ℝ) (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    L2₀ →L[ℝ] L2₀ :=
  let K := lamBar lam * Real.exp (2 * lamBar lam)
  have hK : 0 ≤ K := mul_nonneg (lamBar_nonneg hlam.continuousOn) (Real.exp_pos _).le
  backsteppingStepL2 (parabolicInvKernel lam) (contDiffOn_two_parabolicInvKernel hlam).continuousOn
    (K * Real.exp K) (mul_nonneg hK (Real.exp_pos _).le)
    (fun _ hp ↦ parabolicInvKernel_abs_le hlam hp) 1 (Or.inl rfl)

/-- Bounded linear inverse backstepping operator $(I - V_k^*)$ on $L^2((0, 1))$, mapping
$\tilde{w} \mapsto \tilde{u} = \tilde{w} - \int_x^1 k(y, x) \tilde{w}(y)\,dy$. -/
def backsteppingInverseL2 (lam : ℝ → ℝ) (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    L2₀ →L[ℝ] L2₀ :=
  let K := lamBar lam * Real.exp (2 * lamBar lam)
  have hK : 0 ≤ K := mul_nonneg (lamBar_nonneg hlam.continuousOn) (Real.exp_pos _).le
  backsteppingStepL2 (parabolicKernel lam) (parabolicKernel_spec hlam).c2.continuousOn
    K hK (fun _ hp ↦ parabolicKernel_abs_le_one hlam hp) (-1) (Or.inr rfl)

/-- Almost-everywhere action of `backsteppingForwardL2 lam hlam` on `(0, 1)`. -/
theorem coeFn_backsteppingForwardL2 {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (f : L2₀) :
    (backsteppingForwardL2 lam hlam f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (f : ℝ → ℝ) x + volterraUpperIntegral (parabolicInvKernel lam) 1 (f : ℝ → ℝ) x := by
  dsimp only [backsteppingForwardL2]
  exact (coeFn_backsteppingStepL2 (parabolicInvKernel lam)
    (contDiffOn_two_parabolicInvKernel hlam).continuousOn _
    (mul_nonneg (mul_nonneg (lamBar_nonneg hlam.continuousOn) (Real.exp_pos _).le)
      (Real.exp_pos _).le)
    (fun _ hp ↦ parabolicInvKernel_abs_le hlam hp) 1 (Or.inl rfl) f).mono
    fun _ hx ↦ by simpa only [one_mul] using hx

/-- Almost-everywhere action of `backsteppingInverseL2 lam hlam` on `(0, 1)`. -/
theorem coeFn_backsteppingInverseL2 {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (f : L2₀) :
    (backsteppingInverseL2 lam hlam f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (f : ℝ → ℝ) x - volterraUpperIntegral (parabolicKernel lam) 1 (f : ℝ → ℝ) x := by
  dsimp only [backsteppingInverseL2]
  exact (coeFn_backsteppingStepL2 (parabolicKernel lam)
    (parabolicKernel_spec hlam).c2.continuousOn _
    (mul_nonneg (lamBar_nonneg hlam.continuousOn) (Real.exp_pos _).le)
    (fun _ hp ↦ parabolicKernel_abs_le_one hlam hp) (-1) (Or.inr rfl) f).mono
    fun _ hx ↦ by dsimp only at hx ⊢; linarith

/-- Operator norm bound for `backsteppingForwardL2`:
$\Vert I + V_l^* \Vert \le (1 + \bar{\lambda} e^{2\bar{\lambda}})
e^{\bar{\lambda} e^{2\bar{\lambda}}}$. -/
theorem norm_backsteppingForwardL2_le {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    ‖backsteppingForwardL2 lam hlam‖ ≤
      (1 + lamBar lam * Real.exp (2 * lamBar lam)) *
        Real.exp (lamBar lam * Real.exp (2 * lamBar lam)) := by
  let K := lamBar lam * Real.exp (2 * lamBar lam)
  have hK : 0 ≤ K := mul_nonneg (lamBar_nonneg hlam.continuousOn) (Real.exp_pos _).le
  have h1 : ‖backsteppingForwardL2 lam hlam‖ ≤ 1 + K * Real.exp K := by
    dsimp only [backsteppingForwardL2]
    exact norm_backsteppingStepL2_le _ (contDiffOn_two_parabolicInvKernel hlam).continuousOn
      _ (mul_nonneg hK (Real.exp_pos _).le) (fun _ hp ↦ parabolicInvKernel_abs_le hlam hp)
      1 (Or.inl rfl)
  have hle : 1 + K * Real.exp K ≤ (1 + K) * Real.exp K := by nlinarith [Real.one_le_exp hK]
  exact h1.trans hle

/-- Operator norm bound for `backsteppingInverseL2`:
$\Vert I - V_k^* \Vert \le 1 + \bar{\lambda} e^{2\bar{\lambda}}$. -/
theorem norm_backsteppingInverseL2_le {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    ‖backsteppingInverseL2 lam hlam‖ ≤ 1 + lamBar lam * Real.exp (2 * lamBar lam) := by
  dsimp only [backsteppingInverseL2]
  exact norm_backsteppingStepL2_le _ (parabolicKernel_spec hlam).c2.continuousOn
    _ (mul_nonneg (lamBar_nonneg hlam.continuousOn) (Real.exp_pos _).le)
    (fun _ hp ↦ parabolicKernel_abs_le_one hlam hp) (-1) (Or.inr rfl)

private lemma clm_eq_id_of_eq_on_sineBasis (T : L2₀ →L[ℝ] L2₀)
    (hT : ∀ k : ℕ, T (TauCeti.PDE.unitIntervalSineHilbertBasis k) =
      TauCeti.PDE.unitIntervalSineHilbertBasis k) (f : L2₀) : T f = f := by
  let B := TauCeti.PDE.unitIntervalSineHilbertBasis
  have hs := B.hasSum_repr f
  have h2 : Tendsto (fun s : Finset ℕ ↦ T (∑ k ∈ s, B.repr f k • B k)) atTop (𝓝 (T f)) :=
    (T.continuous.tendsto f).comp hs
  have hEq : (fun s : Finset ℕ ↦ T (∑ k ∈ s, B.repr f k • B k)) =
      fun s : Finset ℕ ↦ ∑ k ∈ s, B.repr f k • B k := funext fun s ↦ by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hT k]
  rw [hEq] at h2; exact tendsto_nhds_unique h2 hs

private lemma backstepping_volterra_ae_congr {m : ℝ → ℝ → ℝ} {f : L2₀} {φ : ℝ → ℝ}
    (hae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    volterraUpperIntegral m 1 (f : ℝ → ℝ) x = volterraUpperIntegral m 1 φ x := by
  have hae' : (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] φ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae'] with y hy hyI
  rw [uIoc_of_le hx.2.le] at hyI; rw [hy ⟨hx.1.le.trans hyI.1.le, hyI.2⟩]

/-- Left inversion on $L^2((0, 1))$: $(I - V_k^*)(I + V_l^*) f = f$. -/
theorem backsteppingInverseL2_forward {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (f : L2₀) :
    backsteppingInverseL2 lam hlam (backsteppingForwardL2 lam hlam f) = f := by
  refine clm_eq_id_of_eq_on_sineBasis
    ((backsteppingInverseL2 lam hlam).comp (backsteppingForwardL2 lam hlam)) (fun k ↦ ?_) f
  let B := TauCeti.PDE.unitIntervalSineHilbertBasis
  let φ : ℝ → ℝ := fun x ↦ Real.sqrt 2 * TauCeti.PDE.dirichletSineMode k x
  have hφ_c : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuous_const.mul (TauCeti.PDE.isDirichletTestFun_dirichletSineMode k).1.continuous
      ).continuousOn
  have hek : (B k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ :=
    TauCeti.PDE.coeFn_unitIntervalSineHilbertBasis k
  let ψ : ℝ → ℝ := fun x ↦ φ x + volterraUpperIntegral (parabolicInvKernel lam) 1 φ x
  have hfwd :
      (backsteppingForwardL2 lam hlam (B k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ψ := by
    filter_upwards [coeFn_backsteppingForwardL2 hlam (B k), hek,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
    rw [hx1, hx2, backstepping_volterra_ae_congr hek hxI]
  ext1
  dsimp only [ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_backsteppingInverseL2 hlam (backsteppingForwardL2 lam hlam (B k)), hfwd,
    hek, ae_restrict_mem measurableSet_Ioo] with x hinv hfx hφx hxI
  have hinv_eq := eq_sub_volterraUpperIntegral_of_eq_add (parabolicKernel_spec hlam).c2.continuousOn
    hφ_c (fun _ _ ↦ rfl) (Ioo_subset_Icc_self hxI)
  rw [← parabolicInvKernel_def] at hinv_eq
  rw [hinv, hfx, backstepping_volterra_ae_congr hfwd hxI]
  dsimp only [ψ]; rw [← hinv_eq, hφx]

/-- Right inversion on $L^2((0, 1))$: $(I + V_l^*)(I - V_k^*) f = f$. -/
theorem backsteppingForwardL2_inverse {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (f : L2₀) :
    backsteppingForwardL2 lam hlam (backsteppingInverseL2 lam hlam f) = f := by
  refine clm_eq_id_of_eq_on_sineBasis
    ((backsteppingForwardL2 lam hlam).comp (backsteppingInverseL2 lam hlam)) (fun k ↦ ?_) f
  let B := TauCeti.PDE.unitIntervalSineHilbertBasis
  let φ : ℝ → ℝ := fun x ↦ Real.sqrt 2 * TauCeti.PDE.dirichletSineMode k x
  have hφ_c : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuous_const.mul (TauCeti.PDE.isDirichletTestFun_dirichletSineMode k).1.continuous
      ).continuousOn
  have hek : (B k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ :=
    TauCeti.PDE.coeFn_unitIntervalSineHilbertBasis k
  let ψ : ℝ → ℝ := fun x ↦ φ x - volterraUpperIntegral (parabolicKernel lam) 1 φ x
  have hinv :
      (backsteppingInverseL2 lam hlam (B k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ψ := by
    filter_upwards [coeFn_backsteppingInverseL2 hlam (B k), hek,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
    rw [hx1, hx2, backstepping_volterra_ae_congr hek hxI]
  ext1
  dsimp only [ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_backsteppingForwardL2 hlam (backsteppingInverseL2 lam hlam (B k)), hinv,
    hek, ae_restrict_mem measurableSet_Ioo] with x hfwd hix hφx hxI
  have hfwd_eq := eq_add_volterraUpperIntegral_of_eq_sub (parabolicKernel_spec hlam).c2.continuousOn
    hφ_c (fun _ _ ↦ rfl) (Ioo_subset_Icc_self hxI)
  rw [← parabolicInvKernel_def] at hfwd_eq
  rw [hfwd, hix, backstepping_volterra_ae_congr hinv hxI]
  dsimp only [ψ]; rw [← hfwd_eq, hφx]

private noncomputable def upperVolterraH2 (m : ℝ → ℝ → ℝ)
    (hm : ContDiffOn ℝ 2 m.uncurry (triangleIcc 0 1)) : H2₀ →L[ℝ] H2₀ :=
  let uRep : H2₀ → ℝ → ℝ := fun u x ↦ h2Rep u (projIcc 0 1 zero_le_one x)
  let duRep : H2₀ → ℝ → ℝ := fun u x ↦ h2DerivRep u (projIcc 0 1 zero_le_one x)
  let mx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ m.uncurry (triangleIcc 0 1) p (1, 0)
  let my : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ m.uncurry (triangleIcc 0 1) p (0, 1)
  let myy : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ my (triangleIcc 0 1) p (0, 1)
  have hm_fd : ContDiffOn ℝ 1 (fderivWithin ℝ m.uncurry (triangleIcc 0 1)) (triangleIcc 0 1) :=
    hm.fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one) (by norm_num)
  have hmy_c1 : ContDiffOn ℝ 1 my (triangleIcc 0 1) := hm_fd.clm_apply contDiffOn_const
  have hmx_c0 : ContinuousOn mx (triangleIcc 0 1) :=
    ((hm.of_le one_le_two).continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one)
      le_rfl).clm_apply continuousOn_const
  have hmyy_c0 : ContinuousOn myy (triangleIcc 0 1) :=
    (hmy_c1.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply
      continuousOn_const
  have hM0_ex := (isCompact_triangleIcc 0 1).exists_bound_of_continuousOn hm.continuousOn
  have hM1_ex := (isCompact_triangleIcc 0 1).exists_bound_of_continuousOn hmx_c0
  have hM2_ex := (isCompact_triangleIcc 0 1).exists_bound_of_continuousOn hmy_c1.continuousOn
  have hM3_ex := (isCompact_triangleIcc 0 1).exists_bound_of_continuousOn hmyy_c0
  let M0 := max (Classical.choose hM0_ex) 0
  let M1 := max (Classical.choose hM1_ex) 0
  let M2 := max (Classical.choose hM2_ex) 0
  let M3 := max (Classical.choose hM3_ex) 0
  have hM0_b : ∀ p ∈ triangleIcc (0 : ℝ) 1, |m p.1 p.2| ≤ M0 := fun p hp ↦
    (Classical.choose_spec hM0_ex p hp).trans (le_max_left _ 0)
  have hM1_b : ∀ p ∈ triangleIcc (0 : ℝ) 1, |mx p| ≤ M1 := fun p hp ↦
    (Classical.choose_spec hM1_ex p hp).trans (le_max_left _ 0)
  have hM2_b : ∀ p ∈ triangleIcc (0 : ℝ) 1, |my p| ≤ M2 := fun p hp ↦
    (Classical.choose_spec hM2_ex p hp).trans (le_max_left _ 0)
  have hM3_b : ∀ p ∈ triangleIcc (0 : ℝ) 1, |myy p| ≤ M3 := fun p hp ↦
    (Classical.choose_spec hM3_ex p hp).trans (le_max_left _ 0)
  have hC_ex := exists_norm_h2_le_norm_value_add_norm_h2SecondDerivLp
  let DRepL : H2₀ →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) := Wkp.derivIntervalRepresentativeL zero_lt_one
  let C0 := Classical.choose hC_ex
  let K_R : ℝ := (M1 + 2 * M2 + M3) * ‖h2RepL‖ + M0 * ‖DRepL‖
  let C : ℝ := C0 * ((1 + M0) + ‖h2SecondDerivLpL‖ + K_R)
  have hstep : ∀ u : H2₀,
      let v := Classical.choose (exists_wkp_two_add_volterraUpperIntegral zero_lt_one hm u)
      Wkp.value 2 v = backsteppingStepL2 m hm.continuousOn M0 (le_max_right _ 0) hM0_b 1
        (Or.inl rfl) (Wkp.value 2 u) := fun u ↦ by
    have hsp := Classical.choose_spec (exists_wkp_two_add_volterraUpperIntegral zero_lt_one hm u)
    ext1
    filter_upwards [hsp.1, coeFn_backsteppingStepL2 m hm.continuousOn M0 (le_max_right _ 0) hM0_b 1
      (Or.inl rfl) (Wkp.value 2 u), h2Rep_ae_eq_value u,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hrep hxI
    have hcongr := backstepping_volterra_ae_congr (m := m) (h2Rep_ae_eq_value u).symm hxI
    rw [hx1, hx2, one_mul, hcongr, ← hrep]; simp only [h2Rep_apply]
  have h_add : ∀ a b : H2₀, Wkp.value 2 (a + b) = Wkp.value 2 a + Wkp.value 2 b := fun a b ↦ by
    rw [← Wkp.valueL_apply 2, map_add, Wkp.valueL_apply, Wkp.valueL_apply]
  have h_smul : ∀ (c : ℝ) (a : H2₀), Wkp.value 2 (c • a) = c • Wkp.value 2 a := fun c a ↦ by
    rw [← Wkp.valueL_apply 2, map_smul, Wkp.valueL_apply]
  LinearMap.mkContinuous
    { toFun := fun u ↦
        Classical.choose (exists_wkp_two_add_volterraUpperIntegral zero_lt_one hm u)
      map_add' := fun u₁ u₂ ↦ by
        apply Wkp.ext 2
        rw [h_add, hstep (u₁ + u₂), hstep u₁, hstep u₂, h_add, map_add]
      map_smul' := fun c u ↦ by
        apply Wkp.ext 2
        dsimp only [RingHom.id_apply]
        rw [h_smul, hstep (c • u), hstep u, h_smul, map_smul] }
    C fun u ↦ by
      let v := Classical.choose (exists_wkp_two_add_volterraUpperIntegral zero_lt_one hm u)
      have hsp := Classical.choose_spec (exists_wkp_two_add_volterraUpperIntegral zero_lt_one hm u)
      have hC0 : 0 ≤ C0 := (Classical.choose_spec hC_ex).1
      have hval_le : ‖Wkp.value 2 v‖ ≤ (1 + M0) * ‖u‖ := by
        rw [hstep u]
        have hn : ‖backsteppingStepL2 m hm.continuousOn M0 (le_max_right _ 0) hM0_b 1
            (Or.inl rfl)‖ ≤ 1 + M0 := norm_backsteppingStepL2_le _ _ _ _ _ _ _
        calc ‖backsteppingStepL2 m hm.continuousOn M0 (le_max_right _ 0) hM0_b 1
                (Or.inl rfl) (Wkp.value 2 u)‖
            ≤ (1 + M0) * ‖Wkp.value 2 u‖ := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
          _ ≤ (1 + M0) * ‖u‖ := mul_le_mul_of_nonneg_left (Wkp.norm_value_le 2 u)
              (by dsimp only [M0]; positivity)
      let R : ℝ → ℝ := fun x ↦
        -((mx (x, x) + 2 * my (x, x)) * uRep u x + m x x * duRep u x) +
          ∫ y in x..1, myy (y, x) * uRep u y
      have hu_c : ContinuousOn (uRep u) (Icc (0 : ℝ) 1) :=
        ((h2Rep u).continuous.comp continuous_projIcc).continuousOn
      have hR_c : ContinuousOn R (Icc (0 : ℝ) 1) := by
        have hdiag_c : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (triangleIcc 0 1) →
            ContinuousOn (fun x ↦ g (x, x)) (Icc (0 : ℝ) 1) := fun hg ↦
          hg.comp (continuous_id.prodMk continuous_id).continuousOn
            fun x hx ↦ mem_triangleIcc.2 ⟨hx.1, le_rfl, hx.2⟩
        have hdu_c : ContinuousOn (duRep u) (Icc (0 : ℝ) 1) :=
          ((h2DerivRep u).continuous.comp continuous_projIcc).continuousOn
        have hint_c : ContinuousOn (fun x ↦ ∫ y in x..1, myy (y, x) * uRep u y) (Icc 0 1) := by
          have heq : (fun x ↦ ∫ y in x..1, myy (y, x) * uRep u y) =
              volterraUpperIntegral (Function.curry myy) 1 (uRep u) := by
            ext x; rw [volterraUpperIntegral_apply]; rfl
          rw [heq]
          exact continuousOn_volterraUpperIntegral (by simpa [Function.uncurry] using hmyy_c0) hu_c
        exact ((((hdiag_c hmx_c0).add ((hdiag_c hmy_c1.continuousOn).const_mul 2)).mul hu_c).add
          ((hdiag_c hm.continuousOn).mul hdu_c)).neg.add hint_c
      have hdd_eq : h2SecondDerivLp v = h2SecondDerivLp u + spatialSliceLp R := by
        ext1
        filter_upwards [coeFn_h2SecondDerivLp v, coeFn_h2SecondDerivLp u, hsp.2.2,
          Lp.coeFn_add (h2SecondDerivLp u) (spatialSliceLp R),
          coeFn_spatialSliceLp hR_c, ae_restrict_mem measurableSet_Ioo] with x hv hu hsp3 hadd hR hx
        rw [hv, hadd, Pi.add_apply, hu, hR, hsp3]
        dsimp only [R, uRep, duRep, mx, my, myy]; simp only [h2Rep_apply, h2DerivRep_apply]
      have hR_le : ‖spatialSliceLp R‖ ≤ K_R * ‖u‖ := by
        refine norm_spatialSliceLp_le hR_c (by positivity) fun x hx ↦ ?_
        have hxx : (x, x) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2 ⟨hx.1, le_rfl, hx.2⟩
        have hu_x : ∀ y ∈ Icc (0 : ℝ) 1, |uRep u y| ≤ ‖h2RepL‖ * ‖u‖ := fun y hy ↦ by
          dsimp only [uRep]; rw [projIcc_of_mem zero_le_one hy]
          exact ((h2Rep u).norm_coe_le_norm ⟨y, hy⟩).trans
            (by rw [← h2RepL_apply]; exact h2RepL.le_opNorm u)
        have hdu_x : |duRep u x| ≤ ‖DRepL‖ * ‖u‖ := by
          dsimp only [duRep]
          rw [projIcc_of_mem zero_le_one hx, h2DerivRep_apply, ← Real.norm_eq_abs]
          exact ((Wkp.derivIntervalRepresentativeL zero_lt_one u).norm_coe_le_norm ⟨x, hx⟩).trans
            (DRepL.le_opNorm u)
        have hint_b : |∫ y in x..1, myy (y, x) * uRep u y| ≤ M3 * (‖h2RepL‖ * ‖u‖) := by
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 1)
            (f := fun y ↦ myy (y, x) * uRep u y) (C := M3 * (‖h2RepL‖ * ‖u‖)) fun y hy ↦ by
            rw [uIoc_of_le hx.2] at hy; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hM3_b (y, x) (mem_triangleIcc.2 ⟨hx.1, hy.1.le, hy.2⟩))
              (hu_x y ⟨hx.1.trans hy.1.le, hy.2⟩) (abs_nonneg _) (le_max_right _ 0)
          have h1x : |1 - x| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.2 hx.2)]; linarith [hx.1]
          rw [Real.norm_eq_abs] at hle
          exact hle.trans (mul_le_of_le_one_right (by positivity) h1x)
        have h1 : |mx (x, x) + 2 * my (x, x)| ≤ M1 + 2 * M2 := (abs_add_le _ _).trans
          (add_le_add (hM1_b _ hxx)
            (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [hM2_b _ hxx]))
        have h2 : |(mx (x, x) + 2 * my (x, x)) * uRep u x| ≤
            (M1 + 2 * M2) * (‖h2RepL‖ * ‖u‖) := by
          rw [abs_mul]; exact mul_le_mul h1 (hu_x x hx) (abs_nonneg _) (by positivity)
        have h3 : |m x x * duRep u x| ≤ M0 * (‖DRepL‖ * ‖u‖) := by
          rw [abs_mul]; exact mul_le_mul (hM0_b _ hxx) hdu_x (abs_nonneg _) (le_max_right _ 0)
        dsimp only [K_R]
        calc |R x|
            ≤ |(mx (x, x) + 2 * my (x, x)) * uRep u x + m x x * duRep u x| +
              |∫ y in x..1, myy (y, x) * uRep u y| := by
                dsimp only [R]
                rw [← abs_neg ((mx (x, x) + 2 * my (x, x)) * uRep u x + m x x * duRep u x)]
                exact abs_add_le _ _
          _ ≤ (|(mx (x, x) + 2 * my (x, x)) * uRep u x| + |m x x * duRep u x|) +
              M3 * (‖h2RepL‖ * ‖u‖) := add_le_add (abs_add_le _ _) hint_b
          _ ≤ _ := by linarith
      have hdd_le : ‖h2SecondDerivLp v‖ ≤ (‖h2SecondDerivLpL‖ + K_R) * ‖u‖ := by
        rw [hdd_eq]
        exact (norm_add_le _ _).trans
          ((add_le_add (by rw [← h2SecondDerivLpL_apply]; exact h2SecondDerivLpL.le_opNorm u)
            hR_le).trans_eq (add_mul _ _ _).symm)
      dsimp only
      change ‖v‖ ≤ C * ‖u‖
      have hsum : ‖Wkp.value 2 v‖ + ‖h2SecondDerivLp v‖ ≤
          ((1 + M0) + ‖h2SecondDerivLpL‖ + K_R) * ‖u‖ :=
        (add_le_add hval_le hdd_le).trans_eq (by ring)
      exact ((Classical.choose_spec hC_ex).2 v).trans
        ((mul_le_mul_of_nonneg_left hsum hC0).trans_eq (by dsimp only [C, C0]; ring))

private lemma coe_upperVolterraH2 (m : ℝ → ℝ → ℝ)
    (hm : ContDiffOn ℝ 2 m.uncurry (triangleIcc 0 1)) (u : H2₀) :
    Wkp.value 2 (upperVolterraH2 m hm u) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ h2Rep u (projIcc 0 1 zero_le_one x) +
        volterraUpperIntegral m 1 (fun t ↦ h2Rep u (projIcc 0 1 zero_le_one t)) x := by
  dsimp only [upperVolterraH2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (Classical.choose_spec (exists_wkp_two_add_volterraUpperIntegral zero_lt_one hm u)).1.mono
    fun _ hx ↦ by simpa only [h2Rep_apply] using hx

private lemma deriv_upperVolterraH2 (m : ℝ → ℝ → ℝ)
    (hm : ContDiffOn ℝ 2 m.uncurry (triangleIcc 0 1)) (u : H2₀) :
    (W1p.gradient (Wkp.lowerOrder 1 (upperVolterraH2 m hm u)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ h2DerivRep u (projIcc 0 1 zero_le_one x) +
        (-(m x x * h2Rep u (projIcc 0 1 zero_le_one x)) +
          ∫ y in x..1, fderivWithin ℝ m.uncurry (triangleIcc 0 1) (y, x) (0, 1) *
            h2Rep u (projIcc 0 1 zero_le_one y)) := by
  dsimp only [upperVolterraH2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (Classical.choose_spec (exists_wkp_two_add_volterraUpperIntegral zero_lt_one hm u)).2.1.mono
    fun _ hx ↦ by simpa only [h2Rep_apply, h2DerivRep_apply] using hx

private lemma second_deriv_upperVolterraH2 (m : ℝ → ℝ → ℝ)
    (hm : ContDiffOn ℝ 2 m.uncurry (triangleIcc 0 1)) (u : H2₀) :
    (fun x ↦ Wkp.iteratedGradient 1 (upperVolterraH2 m hm u) x 1) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 +
        (-((fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (1, 0) +
              2 * fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (0, 1)) *
            h2Rep u (projIcc 0 1 zero_le_one x) +
            m x x * h2DerivRep u (projIcc 0 1 zero_le_one x)) +
          ∫ y in x..1, fderivWithin ℝ
            (fun p ↦ fderivWithin ℝ m.uncurry (triangleIcc 0 1) p (0, 1))
            (triangleIcc 0 1) (y, x) (0, 1) * h2Rep u (projIcc 0 1 zero_le_one y)) := by
  dsimp only [upperVolterraH2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (Classical.choose_spec (exists_wkp_two_add_volterraUpperIntegral zero_lt_one hm u)).2.2.mono
    fun _ hx ↦ by simpa only [h2Rep_apply, h2DerivRep_apply] using hx

private lemma contDiffOn_neg_parabolicKernel {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (Function.uncurry fun x y ↦ -parabolicKernel lam x y) (triangleIcc 0 1) :=
  (parabolicKernel_spec hlam).c2.neg

/-- Bounded linear forward backstepping operator $(I + V_l^*) : H^2((0, 1)) \to H^2((0, 1))$. -/
def backsteppingForwardH2 (lam : ℝ → ℝ) (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    H2₀ →L[ℝ] H2₀ :=
  upperVolterraH2 (parabolicInvKernel lam) (contDiffOn_two_parabolicInvKernel hlam)

/-- Bounded linear inverse backstepping operator $(I - V_k^*) : H^2((0, 1)) \to H^2((0, 1))$. -/
def backsteppingInverseH2 (lam : ℝ → ℝ) (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    H2₀ →L[ℝ] H2₀ :=
  upperVolterraH2 (fun x y ↦ -parabolicKernel lam x y) (contDiffOn_neg_parabolicKernel hlam)

/-- Compatibility of `backsteppingForwardH2` and `backsteppingForwardL2` with `Wkp.value 2`. -/
theorem value_backsteppingForwardH2 {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (u : H2₀) :
    Wkp.value 2 (backsteppingForwardH2 lam hlam u) =
      backsteppingForwardL2 lam hlam (Wkp.value 2 u) := by
  ext1; dsimp only [backsteppingForwardH2]
  filter_upwards [coe_upperVolterraH2 _ (contDiffOn_two_parabolicInvKernel hlam) u,
    coeFn_backsteppingForwardL2 hlam (Wkp.value 2 u), h2Rep_ae_eq_value u,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 hxI
  rw [h1, h2, h3, backstepping_volterra_ae_congr (h2Rep_ae_eq_value u).symm hxI]

/-- Compatibility of `backsteppingInverseH2` and `backsteppingInverseL2` with `Wkp.value 2`. -/
theorem value_backsteppingInverseH2 {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (w : H2₀) :
    Wkp.value 2 (backsteppingInverseH2 lam hlam w) =
      backsteppingInverseL2 lam hlam (Wkp.value 2 w) := by
  ext1; dsimp only [backsteppingInverseH2]
  filter_upwards [coe_upperVolterraH2 _ (contDiffOn_neg_parabolicKernel hlam) w,
    coeFn_backsteppingInverseL2 hlam (Wkp.value 2 w), h2Rep_ae_eq_value w,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 hxI
  have hneg : volterraUpperIntegral (fun x y ↦ -parabolicKernel lam x y) 1
      (fun t ↦ h2Rep w (projIcc 0 1 zero_le_one t)) x =
      -volterraUpperIntegral (parabolicKernel lam) 1
        (fun t ↦ h2Rep w (projIcc 0 1 zero_le_one t)) x := by
    rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [h1, h2, h3, hneg, backstepping_volterra_ae_congr (h2Rep_ae_eq_value w).symm hxI]; ring

/-- Left inversion on $H^2((0, 1))$: $(I - V_k^*)(I + V_l^*) u = u$. -/
theorem backsteppingInverseH2_forward {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (u : H2₀) :
    backsteppingInverseH2 lam hlam (backsteppingForwardH2 lam hlam u) = u := by
  apply Wkp.ext 2
  rw [value_backsteppingInverseH2, value_backsteppingForwardH2, backsteppingInverseL2_forward]

/-- Right inversion on $H^2((0, 1))$: $(I + V_l^*)(I - V_k^*) w = w$. -/
theorem backsteppingForwardH2_inverse {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (w : H2₀) :
    backsteppingForwardH2 lam hlam (backsteppingInverseH2 lam hlam w) = w := by
  apply Wkp.ext 2
  rw [value_backsteppingForwardH2, value_backsteppingInverseH2, backsteppingForwardL2_inverse]

/-- Continuous representative formula for `backsteppingForwardH2 lam hlam u` on `[0, 1]`. -/
theorem h2Rep_backsteppingForwardH2 {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (u : H2₀) (x : Icc (0 : ℝ) 1) :
    h2Rep (backsteppingForwardH2 lam hlam u) x =
      h2Rep u x + volterraUpperIntegral (parabolicInvKernel lam) 1
        (fun t ↦ h2Rep u (projIcc 0 1 zero_le_one t)) x.1 := by
  let h : ℝ → ℝ := fun t ↦ h2Rep u (projIcc 0 1 zero_le_one t) +
    volterraUpperIntegral (parabolicInvKernel lam) 1
      (fun s ↦ h2Rep u (projIcc 0 1 zero_le_one s)) t
  have hu_c : ContinuousOn (fun s ↦ h2Rep u (projIcc 0 1 zero_le_one s)) (Icc (0 : ℝ) 1) :=
    ((h2Rep u).continuous.comp continuous_projIcc).continuousOn
  have hc : ContinuousOn h (Icc (0 : ℝ) 1) :=
    hu_c.add (continuousOn_volterraUpperIntegral
      (contDiffOn_two_parabolicInvKernel hlam).continuousOn hu_c)
  simpa [h, projIcc_of_mem zero_le_one x.2] using
    h2Rep_eq_of_continuousOn (backsteppingForwardH2 lam hlam u) hc
      (coe_upperVolterraH2 _ (contDiffOn_two_parabolicInvKernel hlam) u) x

/-- Continuous representative formula for `backsteppingInverseH2 lam hlam w` on `[0, 1]`. -/
theorem h2Rep_backsteppingInverseH2 {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (w : H2₀) (x : Icc (0 : ℝ) 1) :
    h2Rep (backsteppingInverseH2 lam hlam w) x =
      h2Rep w x - volterraUpperIntegral (parabolicKernel lam) 1
        (fun t ↦ h2Rep w (projIcc 0 1 zero_le_one t)) x.1 := by
  let h : ℝ → ℝ := fun t ↦ h2Rep w (projIcc 0 1 zero_le_one t) -
    volterraUpperIntegral (parabolicKernel lam) 1
      (fun s ↦ h2Rep w (projIcc 0 1 zero_le_one s)) t
  have hw_c : ContinuousOn (fun s ↦ h2Rep w (projIcc 0 1 zero_le_one s)) (Icc (0 : ℝ) 1) :=
    ((h2Rep w).continuous.comp continuous_projIcc).continuousOn
  have hc : ContinuousOn h (Icc (0 : ℝ) 1) :=
    hw_c.sub (continuousOn_volterraUpperIntegral (parabolicKernel_spec hlam).c2.continuousOn hw_c)
  have hae :
      Wkp.value 2 (backsteppingInverseH2 lam hlam w) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h := by
    dsimp only [backsteppingInverseH2]
    refine (coe_upperVolterraH2 _ (contDiffOn_neg_parabolicKernel hlam) w).mono fun t ht ↦ ?_
    dsimp only [h] at ht ⊢; rw [ht, sub_eq_add_neg]; congr 1
    rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  simpa [h, projIcc_of_mem zero_le_one x.2] using
    h2Rep_eq_of_continuousOn (backsteppingInverseH2 lam hlam w) hc hae x

/-- Left Dirichlet trace preservation: `(backsteppingForwardH2 lam hlam u)(0) = u(0)`. -/
theorem h2Rep_backsteppingForwardH2_zero {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (u : H2₀) :
    h2Rep (backsteppingForwardH2 lam hlam u) ⟨0, by norm_num⟩ = h2Rep u ⟨0, by norm_num⟩ := by
  rw [h2Rep_backsteppingForwardH2, volterraUpperIntegral_apply,
    show (∫ y in (0 : ℝ)..1, parabolicInvKernel lam y 0 *
        h2Rep u (projIcc 0 1 zero_le_one y)) = 0 from by
      rw [intervalIntegral.integral_congr (fun y hy ↦ by
        rw [uIcc_of_le zero_le_one] at hy
        rw [(parabolicInvKernel_pde hlam).2.1 y hy, zero_mul] :
          ∀ y ∈ uIcc 0 1, parabolicInvKernel lam y 0 * _ = 0), intervalIntegral.integral_zero],
    add_zero]

/-- Right Dirichlet trace preservation: `(backsteppingForwardH2 lam hlam u)(1) = u(1)`. -/
theorem h2Rep_backsteppingForwardH2_one {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (u : H2₀) :
    h2Rep (backsteppingForwardH2 lam hlam u) ⟨1, by norm_num⟩ = h2Rep u ⟨1, by norm_num⟩ := by
  rw [h2Rep_backsteppingForwardH2, volterraUpperIntegral_apply, intervalIntegral.integral_same,
    add_zero]

/-- Left Dirichlet trace preservation: `(backsteppingInverseH2 lam hlam w)(0) = w(0)`. -/
theorem h2Rep_backsteppingInverseH2_zero {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (w : H2₀) :
    h2Rep (backsteppingInverseH2 lam hlam w) ⟨0, by norm_num⟩ = h2Rep w ⟨0, by norm_num⟩ := by
  rw [h2Rep_backsteppingInverseH2, volterraUpperIntegral_apply,
    show (∫ y in (0 : ℝ)..1, parabolicKernel lam y 0 *
        h2Rep w (projIcc 0 1 zero_le_one y)) = 0 from by
      rw [intervalIntegral.integral_congr (fun y hy ↦ by
        rw [uIcc_of_le zero_le_one] at hy
        rw [(parabolicKernel_spec hlam).bc_zero y hy, zero_mul] :
          ∀ y ∈ uIcc 0 1, parabolicKernel lam y 0 * _ = 0), intervalIntegral.integral_zero],
    sub_zero]

/-- Right Dirichlet trace preservation: `(backsteppingInverseH2 lam hlam w)(1) = w(1)`. -/
theorem h2Rep_backsteppingInverseH2_one {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (w : H2₀) :
    h2Rep (backsteppingInverseH2 lam hlam w) ⟨1, by norm_num⟩ = h2Rep w ⟨1, by norm_num⟩ := by
  rw [h2Rep_backsteppingInverseH2, volterraUpperIntegral_apply, intervalIntegral.integral_same,
    sub_zero]

/-- Continuous first-derivative representative formula for `backsteppingInverseH2 lam hlam w`. -/
theorem h2DerivRep_backsteppingInverseH2 {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    (w : H2₀) (x : Icc (0 : ℝ) 1) :
    h2DerivRep (backsteppingInverseH2 lam hlam w) x =
      h2DerivRep w x + parabolicKernel lam x.1 x.1 * h2Rep w x -
        ∫ y in x.1..1, fderivWithin ℝ (parabolicKernel lam).uncurry (triangleIcc 0 1) (y, x.1)
          (0, 1) * h2Rep w (projIcc 0 1 zero_le_one y) := by
  let hw_rep : ℝ → ℝ := fun t ↦ h2Rep w (projIcc 0 1 zero_le_one t)
  let ky : ℝ × ℝ → ℝ := fun p ↦
    fderivWithin ℝ (parabolicKernel lam).uncurry (triangleIcc 0 1) p (0, 1)
  let rhs : ℝ → ℝ := fun t ↦ h2DerivRep w (projIcc 0 1 zero_le_one t) +
    parabolicKernel lam t t * hw_rep t - ∫ y in t..1, ky (y, t) * hw_rep y
  have hw_c : ContinuousOn hw_rep (Icc (0 : ℝ) 1) :=
    ((h2Rep w).continuous.comp continuous_projIcc).continuousOn
  have hky_c : ContinuousOn ky (triangleIcc 0 1) :=
    (((parabolicKernel_spec hlam).c2.of_le one_le_two).continuousOn_fderivWithin
      (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const
  have hint_c : ContinuousOn (fun t ↦ ∫ y in t..1, ky (y, t) * hw_rep y) (Icc (0 : ℝ) 1) := by
    have heq : (fun t ↦ ∫ y in t..1, ky (y, t) * hw_rep y) =
        volterraUpperIntegral (Function.curry ky) 1 hw_rep := by
      ext t; rw [volterraUpperIntegral_apply]; rfl
    rw [heq]
    exact continuousOn_volterraUpperIntegral (by simpa [Function.uncurry] using hky_c) hw_c
  have hrhs_c : ContinuousOn rhs (Icc (0 : ℝ) 1) :=
    (((h2DerivRep w).continuous.comp continuous_projIcc).continuousOn.add
      (((parabolicKernel_spec hlam).c2.continuousOn.comp
        (continuous_id.prodMk continuous_id).continuousOn
        (fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) ↦
          mem_triangleIcc.2 ⟨ht.1, le_rfl, ht.2⟩)).mul hw_c)).sub hint_c
  have hae : (W1p.gradient (Wkp.lowerOrder 1 (backsteppingInverseH2 lam hlam w)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] rhs := by
    dsimp only [backsteppingInverseH2]
    filter_upwards [deriv_upperVolterraH2 _ (contDiffOn_neg_parabolicKernel hlam) w,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hneg_k : ∀ y ∈ uIcc t 1,
        fderivWithin ℝ (Function.uncurry fun a b ↦ -parabolicKernel lam a b)
          (triangleIcc 0 1) (y, t) (0, 1) = -ky (y, t) := fun y hy ↦ by
      rw [uIcc_of_le (Ioo_subset_Icc_self htI).2] at hy
      have h1 : (Function.uncurry fun a b ↦ -parabolicKernel lam a b) =
          -(parabolicKernel lam).uncurry := rfl
      rw [h1, fderivWithin_neg (uniqueDiffOn_triangleIcc zero_lt_one _
        (mem_triangleIcc.2 ⟨(Ioo_subset_Icc_self htI).1, hy.1, hy.2⟩))]; simp [ky]
    have hint_neg :
        (∫ y in t..1, fderivWithin ℝ (Function.uncurry fun a b ↦ -parabolicKernel lam a b)
            (triangleIcc 0 1) (y, t) (0, 1) * h2Rep w (projIcc 0 1 zero_le_one y)) =
          -∫ y in t..1, ky (y, t) * hw_rep y := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [hneg_k y hy]; dsimp only [hw_rep]; ring
    rw [ht, hint_neg]
    dsimp only [rhs, hw_rep]; ring
  simpa [rhs, hw_rep, projIcc_of_mem zero_le_one x.2] using
    h2DerivRep_eq_of_continuousOn _ hrhs_c hae x

/-- Right Neumann trace identity for `backsteppingInverseH2`:
$(I - V_k^*)w'(1) = w'(1) + k(1, 1) w(1)$. -/
theorem h2DerivRep_backsteppingInverseH2_one {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) (w : H2₀) :
    h2DerivRep (backsteppingInverseH2 lam hlam w) ⟨1, by norm_num⟩ =
      h2DerivRep w ⟨1, by norm_num⟩ + parabolicKernel lam 1 1 * h2Rep w ⟨1, by norm_num⟩ := by
  rw [h2DerivRep_backsteppingInverseH2, intervalIntegral.integral_same, sub_zero]

/-- Almost-everywhere weak second-derivative formula for `backsteppingForwardH2 lam hlam u` in
terms of `parabolicInvKernel lam` and its within-domain derivatives. -/
theorem ae_h2SecondDerivLp_backsteppingForwardH2 {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) (u : H2₀) :
    (h2SecondDerivLp (backsteppingForwardH2 lam hlam u) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (h2SecondDerivLp u : ℝ → ℝ) x +
        (-((fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (x, x) (1, 0) +
              2 * fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (x, x) (0, 1)) *
            h2Rep u (projIcc 0 1 zero_le_one x) +
            parabolicInvKernel lam x x * h2DerivRep u (projIcc 0 1 zero_le_one x)) +
          ∫ y in x..1, fderivWithin ℝ
            (fun p ↦ fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) p (0, 1))
            (triangleIcc 0 1) (y, x) (0, 1) * h2Rep u (projIcc 0 1 zero_le_one y)) := by
  dsimp only [backsteppingForwardH2]
  filter_upwards [coeFn_h2SecondDerivLp (upperVolterraH2 (parabolicInvKernel lam)
      (contDiffOn_two_parabolicInvKernel hlam) u),
    second_deriv_upperVolterraH2 _ (contDiffOn_two_parabolicInvKernel hlam) u,
    coeFn_h2SecondDerivLp u] with x h1 h2 h3
  rw [h1, h2, h3]

/-- Almost-everywhere weak second-derivative formula for `backsteppingInverseH2 lam hlam w` in
terms of `parabolicKernel lam` and its within-domain derivatives. -/
theorem ae_h2SecondDerivLp_backsteppingInverseH2 {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) (w : H2₀) :
    (h2SecondDerivLp (backsteppingInverseH2 lam hlam w) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (h2SecondDerivLp w : ℝ → ℝ) x +
        ((fderivWithin ℝ (parabolicKernel lam).uncurry (triangleIcc 0 1) (x, x) (1, 0) +
            2 * fderivWithin ℝ (parabolicKernel lam).uncurry (triangleIcc 0 1) (x, x) (0, 1)) *
          h2Rep w (projIcc 0 1 zero_le_one x) +
          parabolicKernel lam x x * h2DerivRep w (projIcc 0 1 zero_le_one x)) -
        ∫ y in x..1, fderivWithin ℝ
          (fun p ↦ fderivWithin ℝ (parabolicKernel lam).uncurry (triangleIcc 0 1) p (0, 1))
          (triangleIcc 0 1) (y, x) (0, 1) * h2Rep w (projIcc 0 1 zero_le_one y) := by
  let k := parabolicKernel lam
  let ky : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) p (0, 1)
  let kyy : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ ky (triangleIcc 0 1) p (0, 1)
  dsimp only [backsteppingInverseH2]
  filter_upwards [coeFn_h2SecondDerivLp (upperVolterraH2 (fun x y ↦ -parabolicKernel lam x y)
      (contDiffOn_neg_parabolicKernel hlam) w),
    second_deriv_upperVolterraH2 _ (contDiffOn_neg_parabolicKernel hlam) w,
    coeFn_h2SecondDerivLp w, ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 hxI
  have hneg_pt : ∀ v : ℝ × ℝ, fderivWithin ℝ (Function.uncurry fun a b ↦ -k a b)
      (triangleIcc 0 1) (x, x) v = -fderivWithin ℝ k.uncurry (triangleIcc 0 1) (x, x) v := by
    intro v
    have hEq : (Function.uncurry fun a b ↦ -k a b) = -k.uncurry := rfl
    rw [hEq, fderivWithin_neg (uniqueDiffOn_triangleIcc zero_lt_one _
      (mem_triangleIcc.2 ⟨hxI.1.le, le_rfl, hxI.2.le⟩)), neg_apply]
  have hneg_int :
      (∫ y in x..1, fderivWithin ℝ (fun p ↦ fderivWithin ℝ (Function.uncurry fun a b ↦ -k a b)
            (triangleIcc 0 1) p (0, 1)) (triangleIcc 0 1) (y, x) (0, 1) *
          h2Rep w (projIcc 0 1 zero_le_one y)) =
        -∫ y in x..1, kyy (y, x) * h2Rep w (projIcc 0 1 zero_le_one y) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hxI.2.le] at hy
    have hEq : EqOn
        (fun p ↦ fderivWithin ℝ (Function.uncurry fun a b ↦ -k a b) (triangleIcc 0 1) p (0, 1))
        (fun p ↦ -ky p) (triangleIcc 0 1) := fun p hp ↦ by
      have h1' : (Function.uncurry fun a b ↦ -k a b) = -k.uncurry := rfl
      dsimp only
      rw [h1', fderivWithin_neg (uniqueDiffOn_triangleIcc zero_lt_one _ hp)]; simp [ky]
    have hpy : (y, x) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2 ⟨hxI.1.le, hy.1, hy.2⟩
    rw [fderivWithin_congr hEq (hEq hpy), show (fun p ↦ -ky p) = -ky from rfl,
      fderivWithin_neg (uniqueDiffOn_triangleIcc zero_lt_one _ hpy), neg_apply, neg_mul]
  rw [h1, h2, h3, hneg_pt (1, 0), hneg_pt (0, 1), hneg_int]
  dsimp only [kyy, ky, k]
  ring

end BacksteppingOperators

end Papers.arxiv_2401_02516

end
