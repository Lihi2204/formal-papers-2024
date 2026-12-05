module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10608.Defs
public import Papers.arxiv_2410_10608.KineticEquation
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Analytic Laplace and Fourier Transforms for the Generalized Kinetic Equation

Analytic Section 2 results for Angelani, De Gregorio, and Garra (`arXiv:2410.10608v1`) proved
under standard Lean axioms:

- Real and complex Laplace transforms of the Riemann–Liouville fractional integral $I_{0^+}^\alpha$
  and Caputo fractional derivative ${}^C D_{0^+}^\nu$ on $[0, \infty)$.
- Exact spatial Fourier forward/inverse duality between $\tilde{P}(x, s)$ (`Pxs`) and
  $\hat{\tilde{P}}(k, s)$ (`Pks`).
- Spatial Fourier derivative formula $\mathcal{F}_x(\partial_x f)(k) = -i k \mathcal{F}_x(f)(k)$
  and full analytic derivation of Equation `(12)` and $\hat{\tilde{P}}(k, s)$ (`Pks`) from the
  time-domain `GFRT` equation.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

/-! ### Real Laplace Transforms of Riemann–Liouville Integrals and Caputo Derivatives -/

private lemma integrableOn_exp_neg_mul_Ioi_of_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s C M : ℝ}
    (_hC : 0 ≤ C) (hMs : M < s) (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (M * t)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • f t) (Ioi 0) := by
  have hdom : Integrable (fun t : ℝ ↦ C * Real.exp (-((s - M) * t))) (volume.restrict (Ioi 0)) := by
    have h0 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (sub_pos.mpr hMs)).const_mul C
    simpa only [pow_zero, one_mul] using h0
  refine hdom.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      hf_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-s * t) * ‖f t‖
      ≤ Real.exp (-s * t) * (C * Real.exp (M * t)) :=
        mul_le_mul_of_nonneg_left (hf_bound t ht.le) (Real.exp_pos _).le
    _ = C * Real.exp (-((s - M) * t)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma integral_exp_neg_mul_sub_rpow_Ioi {α s τ : ℝ} (hα : 0 < α) (hs : 0 < s) :
    (∫ t in Ioi τ, Real.exp (-s * t) * ((t - τ) ^ (α - 1) / Real.Gamma α)) =
      s ^ (-α) * Real.exp (-s * τ) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hshift : (∫ t in Ioi τ, Real.exp (-s * t) * ((t - τ) ^ (α - 1) / Real.Gamma α)) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-s * (u + τ)) * (u ^ (α - 1) / Real.Gamma α) := by
    have hcomp := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun u ↦ Real.exp (-s * (u + τ)) * (u ^ (α - 1) / Real.Gamma α)) u) (-τ)
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, ← hcomp]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : τ < t
    · simp [indicator_of_mem (mem_Ioi.mpr ht),
        indicator_of_mem (mem_Ioi.mpr (by linarith : 0 < t + -τ)), sub_eq_add_neg]
    · simp [indicator_of_notMem (mt mem_Ioi.mp ht),
        indicator_of_notMem (mt mem_Ioi.mp (by linarith : ¬ (0 < t + -τ)))]
  rw [hshift]
  have hcongr : (∫ u in Ioi (0 : ℝ), Real.exp (-s * (u + τ)) * (u ^ (α - 1) / Real.Gamma α)) =
      (Real.exp (-s * τ) / Real.Gamma α) *
        ∫ u in Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-(s * u)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show -s * (u + τ) = -(s * u) + -s * τ by ring, Real.exp_add]; ring
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hs, one_div, Real.inv_rpow hs.le,
    ← Real.rpow_neg hs.le]
  field_simp [hG.ne']

private lemma aesm_of_integrableOn_exp_neg_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • f t) (Ioi 0)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  refine ((Real.continuous_exp.comp
    ((continuous_const (y := s)).mul continuous_id)).aestronglyMeasurable.smul
    hint.aestronglyMeasurable).congr (.of_forall fun t ↦ ?_)
  change Real.exp (s * t) • (Real.exp (-s * t) • f t) = f t
  rw [smul_smul, ← Real.exp_add, show s * t + -s * t = 0 by ring, Real.exp_zero, one_smul]

private def rlLaplaceKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α s : ℝ) (f : ℝ → E) (p : ℝ × ℝ) : E :=
  ({q : ℝ × ℝ | q.2 < q.1}).indicator
    (fun q ↦ Real.exp (-s * q.1) • (((q.1 - q.2) ^ (α - 1) / Real.Gamma α) • f q.2)) p

private lemma rlLaplaceKernel_meas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α s : ℝ) {f : ℝ → E}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    AEStronglyMeasurable (rlLaplaceKernel α s f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  refine AEStronglyMeasurable.indicator ?_ (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hm1 : Measurable fun q : ℝ × ℝ ↦ Real.exp (-s * q.1) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)
  have hm2 : Measurable fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ (α - 1) / Real.Gamma α :=
    ((measurable_fst.sub measurable_snd).pow_const _).div_const _
  exact ((hm1.mul hm2).aestronglyMeasurable.smul
    (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).congr
    (.of_forall fun q ↦ (smul_smul _ _ _).symm)

private lemma rlLaplaceKernel_integral_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α s : ℝ) (f : ℝ → E) {t : ℝ} :
    (∫ τ, rlLaplaceKernel α s f (t, τ) ∂(volume.restrict (Ioi 0))) =
      Real.exp (-s * t) • MeasureTheory.riemannLiouvilleIntegral α 0 f t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hslice : (∫ τ, rlLaplaceKernel α s f (t, τ) ∂μ) = ∫ τ, (Ioo 0 t).indicator
      (fun τ ↦ Real.exp (-s * t) • (((t - τ) ^ (α - 1) / Real.Gamma α) • f τ)) τ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    by_cases hτt : τ < t
    · simp [rlLaplaceKernel, hτt, mem_Ioi.mp hτ]
    · simp [rlLaplaceKernel, hτt]
  rw [hslice, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self, integral_smul,
    riemannLiouvilleIntegral_def]

private lemma ae_rlIntegrable_of_kernel_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α s : ℝ} {f : ℝ → E}
    (hK_meas : AEStronglyMeasurable (rlLaplaceKernel α s f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))))
    (hK_int : Integrable (rlLaplaceKernel α s f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) •
        MeasureTheory.riemannLiouvilleIntegral α 0 f t) (Ioi 0) ∧
      ∀ᵐ t ∂(volume.restrict (Ioi 0)), MeasureTheory.RiemannLiouvilleIntegrable α 0 f t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hprod := (integrable_prod_iff hK_meas).mp hK_int
  refine ⟨?_, ?_⟩
  · have hint_snd : Integrable (fun t ↦ ∫ τ, rlLaplaceKernel α s f (t, τ) ∂μ) μ :=
      hprod.2.mono' hK_meas.integral_prod_right'
        (.of_forall fun _ ↦ norm_integral_le_integral_norm _)
    exact hint_snd.congr (.of_forall fun t ↦ rlLaplaceKernel_integral_snd α s f)
  · filter_upwards [hprod.1, ae_restrict_mem measurableSet_Ioi] with t ht_int _
    have ht_ioo : IntegrableOn (fun τ ↦ rlLaplaceKernel α s f (t, τ)) (Ioo 0 t) :=
      ht_int.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    refine riemannLiouvilleIntegrable_iff.mpr ((ht_ioo.smul (Real.exp (s * t))).congr ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    simp only [Pi.smul_apply, rlLaplaceKernel,
      indicator_of_mem (show (t, τ) ∈ {q : ℝ × ℝ | q.2 < q.1} from hτ.2)]
    rw [smul_smul, ← Real.exp_add, show s * t + -s * t = 0 by ring, Real.exp_zero, one_smul]

private lemma integrableOn_exp_neg_mul_sub_rpow_Ioi {α s τ : ℝ} (hα : 0 < α) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ((t - τ) ^ (α - 1) / Real.Gamma α))
      (Ioi τ) := by
  have hg : Integrable ((Ioi (0 : ℝ)).indicator fun x : ℝ ↦ Real.exp (-x) * x ^ (α - 1)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent hα)
  have hcomp := (((hg.comp_mul_left' hs.ne').comp_add_right (-τ)).integrableOn
    (s := Ioi τ)).const_mul (Real.exp (-s * τ) / (Real.Gamma α * s ^ (α - 1)))
  refine hcomp.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htu : 0 < t - τ := sub_pos.mpr (mem_Ioi.mp ht)
  have hmem : s * (t - τ) ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (mul_pos hs htu)
  rw [← sub_eq_add_neg, indicator_of_mem hmem, Real.mul_rpow hs.le htu.le,
    show -(s * (t - τ)) = -s * t - (-s * τ) by ring, Real.exp_sub]
  have hne : Real.Gamma α * s ^ (α - 1) ≠ 0 :=
    mul_ne_zero (Real.Gamma_pos_of_pos hα).ne' (Real.rpow_pos_of_pos hs _).ne'
  field_simp [hne, (Real.exp_pos (-s * τ)).ne']

private lemma rlLaplaceKernel_integral_fst {α s : ℝ} {g : ℝ → ℝ} (hα : 0 < α) (hs : 0 < s)
    {τ : ℝ} (hτ : 0 < τ) :
    (∫ t, rlLaplaceKernel α s g (t, τ) ∂(volume.restrict (Ioi 0))) =
      s ^ (-α) * (Real.exp (-s * τ) * g τ) := by
  have hsub : Ioi τ ⊆ Ioi 0 := Ioi_subset_Ioi hτ.le
  have hslice : (∫ t, rlLaplaceKernel α s g (t, τ) ∂(volume.restrict (Ioi 0))) =
      ∫ t, (Ioi τ).indicator
        (fun t ↦ (Real.exp (-s * t) * ((t - τ) ^ (α - 1) / Real.Gamma α)) * g τ) t
        ∂(volume.restrict (Ioi 0)) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases hτt : τ < t
    · simp [rlLaplaceKernel, hτt, smul_eq_mul, mul_assoc]
    · simp [rlLaplaceKernel, hτt]
  rw [hslice, integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub,
    integral_mul_const, integral_exp_neg_mul_sub_rpow_Ioi hα hs]; ring

private lemma real_rl_kernel_integrable_and_swap {α s : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hs : 0 < s)
    (hg : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * g t) (Ioi 0)) :
    Integrable (rlLaplaceKernel α s g)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ∧
      Integrable (fun p : ℝ × ℝ ↦ rlLaplaceKernel α s g p.swap)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hK_swap_meas :
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ rlLaplaceKernel α s g p.swap) (μ.prod μ) := by
    have hK_meas := rlLaplaceKernel_meas α s
      (aesm_of_integrableOn_exp_neg_mul (hg.congr (.of_forall fun t ↦ (smul_eq_mul _ _).symm)))
    have hK_meas' : AEStronglyMeasurable (rlLaplaceKernel α s g) ((μ.prod μ).map Prod.swap) := by
      rwa [Measure.prod_swap]
    exact hK_meas'.comp_measurable measurable_swap
  have hK_swap_int : Integrable (fun p : ℝ × ℝ ↦ rlLaplaceKernel α s g p.swap) (μ.prod μ) := by
    rw [integrable_prod_iff hK_swap_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have h1 : Integrable ((Ioi τ).indicator fun t ↦
          (Real.exp (-s * t) * ((t - τ) ^ (α - 1) / Real.Gamma α)) * g τ) μ := by
        rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (mem_Ioi.mp hτ).le)]
        exact (integrableOn_exp_neg_mul_sub_rpow_Ioi hα hs).mul_const (g τ)
      refine h1.congr (.of_forall fun t ↦ ?_)
      by_cases hτt : τ < t
      · simp [rlLaplaceKernel, hτt, smul_eq_mul, mul_assoc]
      · simp [rlLaplaceKernel, hτt]
    · have hdom : Integrable (fun τ : ℝ ↦ s ^ (-α) * (Real.exp (-s * τ) * |g τ|)) μ :=
        (hg.norm.const_mul (s ^ (-α))).congr (.of_forall fun τ ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
      refine hdom.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hnorm : ∀ t : ℝ, ‖rlLaplaceKernel α s g (t, τ)‖ =
          rlLaplaceKernel α s (fun x ↦ |g x|) (t, τ) := fun t ↦ by
        by_cases hτt : τ < t
        · simp [rlLaplaceKernel, hτt, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hτt) _), abs_of_pos hG]
        · simp [rlLaplaceKernel, hτt]
      simp_rw [Prod.swap, hnorm]
      exact (rlLaplaceKernel_integral_fst (g := fun x ↦ |g x|) hα hs (mem_Ioi.mp hτ)).symm
  exact ⟨hK_swap_int.swap, hK_swap_int⟩

private lemma integrableOn_and_realLaplaceTransform_riemannLiouvilleIntegral
    {α s : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hs : 0 < s)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) *
        MeasureTheory.riemannLiouvilleIntegral α 0 f t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        MeasureTheory.riemannLiouvilleIntegral α 0 f t) =
        s ^ (-α) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t ∧
      ∀ᵐ t ∂(volume.restrict (Ioi 0)), MeasureTheory.RiemannLiouvilleIntegrable α 0 f t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hK_meas : AEStronglyMeasurable (rlLaplaceKernel α s f) (μ.prod μ) :=
    rlLaplaceKernel_meas α s
      (aesm_of_integrableOn_exp_neg_mul (hint.congr (.of_forall fun t ↦ (smul_eq_mul _ _).symm)))
  obtain ⟨hK_int, hK_swap_int⟩ := real_rl_kernel_integrable_and_swap hα hs hint
  obtain ⟨hint_rl, hae_rl⟩ := ae_rlIntegrable_of_kernel_int hK_meas hK_int
  refine ⟨hint_rl.congr (.of_forall fun t ↦ smul_eq_mul _ _), ?_, hae_rl⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      (by rw [← smul_eq_mul, ← rlLaplaceKernel_integral_snd α s f] :
        Real.exp (-s * t) * MeasureTheory.riemannLiouvilleIntegral α 0 f t =
          ∫ τ, rlLaplaceKernel α s f (t, τ) ∂(volume.restrict (Ioi 0))),
    ← integral_prod (rlLaplaceKernel α s f) hK_int, ← integral_prod_swap (rlLaplaceKernel α s f),
    integral_prod (fun p : ℝ × ℝ ↦ rlLaplaceKernel α s f p.swap) hK_swap_int, ← integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ ↦
    rlLaplaceKernel_integral_fst hα hs hτ)

/-- **Laplace transform of the Riemann–Liouville fractional integral**: for $\alpha > 0$, $s > 0$,
and $f : \mathbb{R} \to \mathbb{R}$ such that $t \mapsto e^{-s t} f(t)$ is integrable on
$(0, \infty)$,
$$\int_0^\infty e^{-s t} (I_{0^+}^\alpha f)(t)\,\mathrm{d}t =
s^{-\alpha} \int_0^\infty e^{-s t} f(t)\,\mathrm{d}t.$$ -/
theorem realLaplaceTransform_riemannLiouvilleIntegral {α s : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hs : 0 < s)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * MeasureTheory.riemannLiouvilleIntegral α 0 f t) =
      s ^ (-α) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t :=
  (integrableOn_and_realLaplaceTransform_riemannLiouvilleIntegral hα hs hint).2.1

/-- **Laplace transform of the Caputo fractional derivative**: for $\nu < 1$, $s > 0$,
and $f : \mathbb{R} \to \mathbb{R}$ continuous on $[0, \infty)$, differentiable on $(0, \infty)$,
with exponential growth bound $|f(t)| \le C e^{M t}$ ($M < s$) and
$t \mapsto e^{-s t} f'(t)$ integrable on $(0, \infty)$,
$$\int_0^\infty e^{-s t} ({}^C D_{0^+}^\nu f)(t)\,\mathrm{d}t =
s^\nu \int_0^\infty e^{-s t} f(t)\,\mathrm{d}t - s^{\nu - 1} f(0).$$ -/
theorem realLaplaceTransform_caputoDeriv {ν s : ℝ} {f : ℝ → ℝ}
    (hν1 : ν < 1) (hs : 0 < s) (hf : ContinuousOn f (Ici 0))
    (hdiff : DifferentiableOn ℝ f (Ioi 0))
    (hgrowth₀ : ∃ C M : ℝ, 0 ≤ C ∧ M < s ∧ ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * Real.exp (M * t))
    (hint₁ : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * deriv f t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * MeasureTheory.caputoDeriv ν 0 f t) =
      s ^ ν * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t) - s ^ (ν - 1) * f 0 := by
  have hrl := realLaplaceTransform_riemannLiouvilleIntegral (by linarith : 0 < 1 - ν) hs hint₁
  obtain ⟨C₀, M₀, hC₀, hMs₀, hbound₀⟩ := hgrowth₀
  have hint_f : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0) := by
    simpa only [smul_eq_mul] using integrableOn_exp_neg_mul_Ioi_of_bound hC₀ hMs₀
      ((hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      fun t ht ↦ by simpa only [Real.norm_eq_abs] using hbound₀ t ht
  have hlim_df := intervalIntegral_tendsto_integral_Ioi 0 hint₁ tendsto_id
  have hlim_f := intervalIntegral_tendsto_integral_Ioi 0 hint_f tendsto_id
  have hlim_bdry : Tendsto (fun T : ℝ ↦ Real.exp (-s * T) * f T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ -((s - M₀) * T)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hMs₀))
    refine squeeze_zero_norm' ?_ (by simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₀)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T (hT : 0 ≤ T)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * T) * |f T| ≤ Real.exp (-s * T) * (C₀ * Real.exp (M₀ * T)) :=
          mul_le_mul_of_nonneg_left (hbound₀ T hT) (Real.exp_pos _).le
      _ = C₀ * Real.exp (-((s - M₀) * T)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hibp_T : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, Real.exp (-s * t) * deriv f t) =
        s * (∫ t in (0 : ℝ)..T, Real.exp (-s * t) * f t) + Real.exp (-s * T) * f T - f 0 := by
    intro T hT
    rcases eq_or_lt_of_le hT with rfl | _
    · simp
    · have hcont_prod : ContinuousOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Icc 0 T) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (hf.mono Icc_subset_Ici_self)
      have hderiv_prod : ∀ t ∈ Ioo 0 T, HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u) * f u)
          (-s * (Real.exp (-s * t) * f t) + Real.exp (-s * t) * deriv f t) t := fun t ht ↦ by
        have hdf := (hdiff.differentiableAt (Ioi_mem_nhds ht.1)).hasDerivAt
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
          simpa [mul_comm] using (by simpa using (hasDerivAt_id' t).const_mul (-s) :
            HasDerivAt (fun u : ℝ ↦ -s * u) (-s) t).exp
        simpa [mul_assoc] using hexp.fun_mul hdf
      have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t) * f t) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
          (hcont_prod.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      have h2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t) * deriv f t) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hint₁.mono_set Ioc_subset_Ioi_self)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont_prod
        hderiv_prod ((h1.const_mul (-s)).add h2)
      rw [intervalIntegral.integral_add (h1.const_mul (-s)) h2,
        intervalIntegral.integral_const_mul, mul_zero, Real.exp_zero, one_mul] at hftc
      linarith
  have hibp : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * deriv f t) =
      s * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t) - f 0 := by
    have hlim_rhs : Tendsto
        (fun T : ℝ ↦ s * (∫ t in (0 : ℝ)..T, Real.exp (-s * t) * f t) +
          Real.exp (-s * T) * f T - f 0)
        atTop (𝓝 (s * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t) + 0 - f 0)) :=
      ((hlim_f.const_mul s).add hlim_bdry).sub tendsto_const_nhds
    rw [add_zero] at hlim_rhs
    exact tendsto_nhds_unique hlim_df
      (hlim_rhs.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ (hibp_T T hT).symm))
  have hcap_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * MeasureTheory.caputoDeriv ν 0 f t) =
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) * MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (deriv f) t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [caputoDeriv_def]
  rw [hcap_eq, hrl, hibp,
    show -(1 - ν) = ν - 1 by ring, mul_sub, ← mul_assoc, ← Real.rpow_add_one hs.ne',
    sub_add_cancel]

/-! ### Exact Spatial–Fourier Duality between $\tilde{P}(x, s)$ and $\hat{\tilde{P}}(k, s)$ -/

private lemma zFun_pos {α η ε s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) : 0 < zFun α η ε s := by
  change 0 < Real.sqrt (s ^ η * (s ^ ε + α))
  rw [Real.sqrt_pos]
  have _hsη : 0 < s ^ η := Real.rpow_pos_of_pos hs η
  have _hsε : 0 < s ^ ε := Real.rpow_pos_of_pos hs ε
  positivity

private lemma zFun_sq {α η ε s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    (zFun α η ε s) ^ 2 = s ^ η * (s ^ ε + α) := by
  change (Real.sqrt (s ^ η * (s ^ ε + α))) ^ 2 = s ^ η * (s ^ ε + α)
  rw [Real.sq_sqrt]
  have _hsη : 0 < s ^ η := Real.rpow_pos_of_pos hs η
  have _hsε : 0 < s ^ ε := Real.rpow_pos_of_pos hs ε
  positivity

private lemma pHatTilde_eq_mul_lorentzian {v α η ε k s : ℝ} (hv : 0 < v) (hα : 0 ≤ α) (hs : 0 < s) :
    pHatTilde v α η ε k s =
      (zFun α η ε s / (2 * v * s)) *
        (2 * (zFun α η ε s / v) / ((zFun α η ε s / v) ^ 2 + k ^ 2)) := by
  change (s ^ (η - 1) * (s ^ ε + α)) / (s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2) =
    (zFun α η ε s / (2 * v * s)) *
      (2 * (zFun α η ε s / v) / ((zFun α η ε s / v) ^ 2 + k ^ 2))
  have hz : 0 < zFun α η ε s := zFun_pos hα hs
  have _ha : 0 < zFun α η ε s / v := div_pos hz hv
  have _hden1 : 0 < (zFun α η ε s / v) ^ 2 + k ^ 2 := by positivity
  have hden2 : 0 < s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 := by positivity
  have hpow : s ^ η = s * s ^ (η - 1) := by
    conv_lhs => rw [show η = 1 + (η - 1) by ring, Real.rpow_add hs, Real.rpow_one]
  have hnum_eq : zFun α η ε s * (2 * zFun α η ε s) = 2 * (s ^ η * (s ^ ε + α)) := by
    calc zFun α η ε s * (2 * zFun α η ε s) = 2 * (zFun α η ε s) ^ 2 := by ring
      _ = 2 * (s ^ η * (s ^ ε + α)) := by rw [zFun_sq hα hs]
  have hz_div : (zFun α η ε s / v) ^ 2 = s * s ^ (η - 1) * (s ^ ε + α) / v ^ 2 := by
    rw [div_pow, zFun_sq hα hs, hpow]
  symm
  rw [div_mul_div_comm,
    show zFun α η ε s * (2 * (zFun α η ε s / v)) = (zFun α η ε s * (2 * zFun α η ε s)) / v by ring,
    hnum_eq, div_div, div_eq_div_iff (by positivity) hden2.ne', hpow, hz_div]
  field_simp [hv.ne', hs.ne']

/-- **Forward spatial Fourier transform (`Pxs` $\mapsto$ `Pks`)**: for $v > 0$, $\alpha \ge 0$,
and $s > 0$,
$$\int_{-\infty}^\infty e^{i k x} \tilde{P}(x, s)\,\mathrm{d}x = \hat{\tilde{P}}(k, s).$$ -/
theorem fourier_pTilde_eq_pHatTilde {v α η ε k s : ℝ} (hv : 0 < v) (hα : 0 ≤ α) (hs : 0 < s) :
    (∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * (pTilde v α η ε x s : ℂ)) =
      (pHatTilde v α η ε k s : ℂ) := by
  let a : ℝ := zFun α η ε s / v
  have hz : 0 < zFun α η ε s := zFun_pos hα hs
  have ha : 0 < a := div_pos hz hv
  have hcongr : (∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * (pTilde v α η ε x s : ℂ)) =
      ((zFun α η ε s / (2 * v * s) : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hp : pTilde v α η ε x s =
        (zFun α η ε s / (2 * v * s)) * Real.exp (-(zFun α η ε s * |x| / v)) := rfl
    rw [hp, Complex.ofReal_mul]
    have harg : -(zFun α η ε s * |x| / v) = -(a * |x|) := by dsimp [a]; ring
    rw [harg]
    ring
  rw [hcongr, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs ha k, ← Complex.ofReal_mul]
  congr 1
  exact (pHatTilde_eq_mul_lorentzian hv hα hs).symm

/-- **Inverse spatial Fourier transform (`Pks` $\mapsto$ `Pxs`)**: for $v > 0$, $\alpha \ge 0$,
and $s > 0$,
$$\frac{1}{2\pi} \int_{-\infty}^\infty e^{-i k x} \hat{\tilde{P}}(k, s)\,\mathrm{d}k =
\tilde{P}(x, s).$$ -/
theorem inv_fourier_pHatTilde_eq_pTilde {v α η ε x s : ℝ} (hv : 0 < v) (hα : 0 ≤ α) (hs : 0 < s) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) * (pHatTilde v α η ε k s : ℂ)) =
      (pTilde v α η ε x s : ℂ) := by
  let a : ℝ := zFun α η ε s / v
  have hz : 0 < zFun α η ε s := zFun_pos hα hs
  have ha : 0 < a := div_pos hz hv
  let f : ℝ → ℂ := fun y ↦ (Real.exp (-(a * |y|)) : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg)
  have hf_int : Integrable f := (TauCeti.integrable_exp_neg_mul_abs ha).ofReal
  have hf_fourier : 𝓕 f = fun ξ : ℝ ↦ ((2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) :=
    funext (TauCeti.fourier_exp_neg_mul_abs ha)
  have hFf_int : Integrable (𝓕 f) := by
    rw [hf_fourier]
    refine Integrable.ofReal ?_
    have hrew : (fun ξ : ℝ ↦ (2 * a) * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) =
        fun ξ : ℝ ↦ (2 / a) * (1 + ((2 * Real.pi / a) * ξ) ^ 2)⁻¹ := by
      ext ξ
      field_simp [ha.ne']
    change Integrable (fun ξ : ℝ ↦ (2 * a) * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) volume
    rw [hrew]
    have hc : 2 * Real.pi / a ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha.ne'
    exact (integrable_inv_one_add_sq.comp_mul_left' hc).const_mul (2 / a)
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) x
  rw [Real.fourierInv_eq', hf_fourier] at hinv
  have hchange : (∫ ξ : ℝ,
      Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) •
        ((2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) *
          ((2 * a / (a ^ 2 + k ^ 2) : ℝ) : ℂ) := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hneg : (∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) *
        ((2 * a / (a ^ 2 + k ^ 2) : ℝ) : ℂ)) =
        ∫ k : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) *
          ((2 * a / (a ^ 2 + k ^ 2) : ℝ) : ℂ) := by
      have := MeasureTheory.integral_neg_eq_self (μ := volume)
        (fun k : ℝ ↦ Complex.exp ((k : ℂ) * x * Complex.I) *
          ((2 * a / (a ^ 2 + k ^ 2) : ℝ) : ℂ))
      simpa [neg_sq] using this
    rw [hneg]
    have hint_eq : (fun ξ : ℝ ↦
        Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) •
          ((2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) =
        fun ξ : ℝ ↦
          Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
            ((2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
      ext ξ
      rw [smul_eq_mul]
      congr 2
      push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring
    have hmul := Measure.integral_comp_mul_left
      (fun k : ℝ ↦ Complex.exp ((k : ℂ) * x * Complex.I) *
        ((2 * a / (a ^ 2 + k ^ 2) : ℝ) : ℂ)) (2 * Real.pi)
    rw [hint_eq, hmul, abs_inv, abs_of_pos h2pi, Complex.real_smul, Complex.ofReal_inv]
  rw [hchange] at hinv
  calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) * (pHatTilde v α η ε k s : ℂ))
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) *
            (((zFun α η ε s / (2 * v * s) : ℝ) : ℂ) * ((2 * a / (a ^ 2 + k ^ 2) : ℝ) : ℂ))) := by
        congr 1
        refine integral_congr_ae (.of_forall fun k ↦ ?_)
        dsimp only
        rw [pHatTilde_eq_mul_lorentzian hv hα hs, Complex.ofReal_mul]
    _ = ((zFun α η ε s / (2 * v * s) : ℝ) : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) *
              ((2 * a / (a ^ 2 + k ^ 2) : ℝ) : ℂ)) := by
        have hpull : (∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) *
              (((zFun α η ε s / (2 * v * s) : ℝ) : ℂ) * ((2 * a / (a ^ 2 + k ^ 2) : ℝ) : ℂ))) =
            ((zFun α η ε s / (2 * v * s) : ℝ) : ℂ) *
              ∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) *
                ((2 * a / (a ^ 2 + k ^ 2) : ℝ) : ℂ) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun k ↦ ?_)
          ring
        rw [hpull]; ring
    _ = ((zFun α η ε s / (2 * v * s) : ℝ) : ℂ) * f x := by rw [hinv]
    _ = (pTilde v α η ε x s : ℂ) := by
        have hp : pTilde v α η ε x s =
            (zFun α η ε s / (2 * v * s)) * Real.exp (-(zFun α η ε s * |x| / v)) := rfl
        rw [hp, Complex.ofReal_mul]
        dsimp [f, a]
        congr 3
        ring

/-! ### Analytic Fourier–Laplace Bridge from Time-Domain `GFRT` to Eq. `(12)` -/

/-- **Spatial Fourier derivative identity**: for $f \in L^1(\mathbb{R}, \mathbb{C})$ differentiable
with $f' \in L^1(\mathbb{R}, \mathbb{C})$,
$$\int_{-\infty}^\infty e^{i k x} f'(x)\,\mathrm{d}x =
-i k \int_{-\infty}^\infty e^{i k x} f(x)\,\mathrm{d}x.$$ -/
theorem fourier_deriv_eq {f : ℝ → ℂ} (hf : Integrable f) (h'f : Differentiable ℝ f)
    (hf' : Integrable (deriv f)) (k : ℝ) :
    (∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * deriv f x) =
      -(Complex.I * (k : ℂ)) * ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * f x := by
  have hfd := congrFun (Real.fourier_deriv hf h'f hf') (-(k / (2 * Real.pi)))
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h_eq : ∀ g : ℝ → ℂ, 𝓕 g (-(k / (2 * Real.pi))) =
      ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * g x := fun g ↦ by
    rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have harg : -2 * Real.pi * (-(k / (2 * Real.pi)) * x) = k * x := by
      field_simp [hpi]
    rw [harg, Complex.ofReal_mul]
  rw [h_eq (deriv f), h_eq f, smul_eq_mul] at hfd
  refine hfd.trans ?_
  have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpiC]

private lemma riemannLiouvilleIntegral_comp_clm (L : ℂ →L[ℝ] ℝ) {α : ℝ} {f : ℝ → ℂ} {t : ℝ}
    (hf_int : MeasureTheory.RiemannLiouvilleIntegrable α 0 f t) :
    L (MeasureTheory.riemannLiouvilleIntegral α 0 f t) =
      MeasureTheory.riemannLiouvilleIntegral α 0 (L ∘ f) t := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
    ← L.integral_comp_comm (riemannLiouvilleIntegrable_iff.mp hf_int)]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by rw [L.map_smul]; rfl

private lemma integrableOn_exp_neg_mul_rl_complex {α s : ℝ} {f : ℝ → ℂ} (hα : 0 < α) (hs : 0 < s)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) •
        MeasureTheory.riemannLiouvilleIntegral α 0 f t) (Ioi 0) ∧
      ∀ᵐ t ∂(volume.restrict (Ioi 0)), MeasureTheory.RiemannLiouvilleIntegrable α 0 f t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hK_meas : AEStronglyMeasurable (rlLaplaceKernel α s f) (μ.prod μ) :=
    rlLaplaceKernel_meas α s (aesm_of_integrableOn_exp_neg_mul hint)
  have hint_norm : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ‖f t‖) (Ioi 0) :=
    hint.norm.congr (.of_forall fun t ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
  have hK_int : Integrable (rlLaplaceKernel α s f) (μ.prod μ) := by
    refine (real_rl_kernel_integrable_and_swap hα hs hint_norm).1.mono' hK_meas
      (.of_forall fun p ↦ ?_)
    by_cases hp : p.2 < p.1
    · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      simp only [rlLaplaceKernel, mem_ofPred_eq, hp, indicator_of_mem, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp) _),
        abs_of_pos hG, smul_eq_mul]
      exact le_of_eq (by ring)
    · simp [rlLaplaceKernel, hp]
  exact ae_rlIntegrable_of_kernel_int hK_meas hK_int

/-- **Complex Laplace transform of the Riemann–Liouville fractional integral**: for $\alpha > 0$,
$s > 0$, and $f : \mathbb{R} \to \mathbb{C}$ such that $t \mapsto e^{-s t} f(t)$ is integrable on
$(0, \infty)$,
$$\int_0^\infty e^{-s t} (I_{0^+}^\alpha f)(t)\,\mathrm{d}t =
s^{-\alpha} \int_0^\infty e^{-s t} f(t)\,\mathrm{d}t.$$ -/
theorem laplace_riemannLiouvilleIntegral_complex {α s : ℝ} {f : ℝ → ℂ}
    (hα : 0 < α) (hs : 0 < s)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • f t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • MeasureTheory.riemannLiouvilleIntegral α 0 f t) =
      ((s ^ (-α) : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • f t := by
  obtain ⟨hint_rl, hae_rl⟩ := integrableOn_exp_neg_mul_rl_complex hα hs hint
  have hcomp : ∀ L : ℂ →L[ℝ] ℝ,
      L (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • MeasureTheory.riemannLiouvilleIntegral α 0 f t) =
        s ^ (-α) * L (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • f t) := fun L ↦ by
    have hL_smul : (∫ t in Ioi (0 : ℝ), L (Real.exp (-s * t) •
          MeasureTheory.riemannLiouvilleIntegral α 0 f t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
          L (MeasureTheory.riemannLiouvilleIntegral α 0 f t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [L.map_smul, smul_eq_mul]
    have hL_rl : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
          L (MeasureTheory.riemannLiouvilleIntegral α 0 f t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
          MeasureTheory.riemannLiouvilleIntegral α 0 (L ∘ f) t :=
      setIntegral_congr_ae measurableSet_Ioi
        (((ae_restrict_iff' measurableSet_Ioi).mp hae_rl).mono fun t ht_rl ht_mem ↦ by
          rw [riemannLiouvilleIntegral_comp_clm L (ht_rl ht_mem)])
    have hL_f : (∫ t in Ioi (0 : ℝ), L (Real.exp (-s * t) • f t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (L ∘ f) t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [L.map_smul, smul_eq_mul]; rfl
    have hint_L : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (L ∘ f) t) (Ioi 0) :=
      (L.integrable_comp hint).congr (.of_forall fun t ↦ by
        dsimp only; rw [L.map_smul, smul_eq_mul]; rfl)
    rw [← L.integral_comp_comm hint_rl, ← L.integral_comp_comm hint, hL_smul, hL_rl, hL_f]
    exact realLaplaceTransform_riemannLiouvilleIntegral hα hs hint_L
  exact Complex.ext (by simpa [Complex.mul_re] using hcomp Complex.reCLM)
    (by simpa [Complex.mul_im] using hcomp Complex.imCLM)

/-- **Complex Laplace transform of the Caputo fractional derivative**: for $\nu < 1$, $s > 0$,
and $f : \mathbb{R} \to \mathbb{C}$ continuous on $[0, \infty)$, differentiable on $(0, \infty)$,
with exponential growth bound $\|f(t)\| \le C e^{M t}$ ($M < s$) and
$t \mapsto e^{-s t} f'(t)$ integrable on $(0, \infty)$,
$$\int_0^\infty e^{-s t} ({}^C D_{0^+}^\nu f)(t)\,\mathrm{d}t =
s^\nu \int_0^\infty e^{-s t} f(t)\,\mathrm{d}t - s^{\nu - 1} f(0).$$ -/
theorem laplace_caputoDeriv_complex {ν s : ℝ} {f : ℝ → ℂ}
    (hν1 : ν < 1) (hs : 0 < s) (hf : ContinuousOn f (Ici 0))
    (hdiff : DifferentiableOn ℝ f (Ioi 0))
    (hgrowth₀ : ∃ C M : ℝ, 0 ≤ C ∧ M < s ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (M * t))
    (hint₁ : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • deriv f t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • MeasureTheory.caputoDeriv ν 0 f t) =
      ((s ^ ν : ℝ) : ℂ) * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • f t) -
        ((s ^ (ν - 1) : ℝ) : ℂ) * f 0 := by
  obtain ⟨C₀, M₀, hC₀, hMs₀, hbound₀⟩ := hgrowth₀
  obtain ⟨hint_cap0, hae_rl⟩ :=
    integrableOn_exp_neg_mul_rl_complex (by linarith : 0 < 1 - ν) hs hint₁
  have hint_cap : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) • MeasureTheory.caputoDeriv ν 0 f t) (Ioi 0) := by
    simpa only [caputoDeriv_def] using hint_cap0
  have hint_f := integrableOn_exp_neg_mul_Ioi_of_bound hC₀ hMs₀
    ((hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hbound₀
  have hcomp : ∀ (L : ℂ →L[ℝ] ℝ) (_ : ∀ z : ℂ, |L z| ≤ ‖z‖),
      L (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • MeasureTheory.caputoDeriv ν 0 f t) =
        s ^ ν * L (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • f t) - s ^ (ν - 1) * L (f 0) :=
    fun L hL ↦ by
      have hLderiv : ∀ t > (0 : ℝ), L (deriv f t) = deriv (L ∘ f) t := fun t ht ↦
        (L.hasFDerivAt.comp_hasDerivAt t
          (hdiff.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt).deriv.symm
      have hL_cap : (∫ t in Ioi (0 : ℝ), L (Real.exp (-s * t) •
            MeasureTheory.caputoDeriv ν 0 f t)) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * MeasureTheory.caputoDeriv ν 0 (L ∘ f) t :=
        setIntegral_congr_ae measurableSet_Ioi
          (((ae_restrict_iff' measurableSet_Ioi).mp hae_rl).mono fun t ht_rl ht_mem ↦ by
            rw [L.map_smul, smul_eq_mul, caputoDeriv_def, caputoDeriv_def,
              riemannLiouvilleIntegral_comp_clm L (ht_rl ht_mem)]
            congr 1
            exact riemannLiouvilleIntegral_congr fun τ hτ ↦ hLderiv τ hτ.1)
      have hL_f : (∫ t in Ioi (0 : ℝ), L (Real.exp (-s * t) • f t)) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (L ∘ f) t :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [L.map_smul, smul_eq_mul]; rfl
      have hint_L₁ : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * deriv (L ∘ f) t) (Ioi 0) := by
        refine (L.integrable_comp hint₁).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [L.map_smul, smul_eq_mul, hLderiv t ht]
      rw [← L.integral_comp_comm hint_cap, ← L.integral_comp_comm hint_f, hL_cap, hL_f]
      exact realLaplaceTransform_caputoDeriv hν1 hs (L.continuous.comp_continuousOn hf)
        (fun t ht ↦ L.differentiableAt.comp_differentiableWithinAt t (hdiff t ht))
        ⟨C₀, M₀, hC₀, hMs₀, fun t ht ↦ (hL (f t)).trans (hbound₀ t ht)⟩ hint_L₁
  exact Complex.ext
    (by simpa [Complex.mul_re, Complex.sub_re] using hcomp Complex.reCLM Complex.abs_re_le_norm)
    (by simpa [Complex.mul_im, Complex.sub_im] using hcomp Complex.imCLM Complex.abs_im_le_norm)

/-- **Analytic derivation of Equation `(12)` and $\hat{\tilde{P}}(k, s)$ (`Pks`) from the
time-domain `GFRT` equation**: if $\hat{P}_{\mathbf{e}}(k, t)$ solves the spatially Fourier-
transformed `GFRT` system with $\hat{P}_{\mathbf{e}}(k, 0) = 1$, then its time Laplace transform
$\hat{\tilde{P}}_{\mathbf{e}}(k, s)$ satisfies Eq. `(12)` and its orientation average equals
$\hat{\tilde{P}}(k, s) = \mathrm{pHatTilde}(v, \alpha, \eta, \epsilon, k, s)$. -/
theorem gfrt_laplace_fourier_eq_pHatTilde {v α ν μ lam k s : ℝ}
    (hα : 0 ≤ α) (hν1 : ν < 1) (hμ1 : μ < 1) (hlam1 : lam < 1) (hs : 0 < s)
    {Phat : Bool → ℝ → ℂ}
    (hcont : ∀ b : Bool, ContinuousOn (Phat b) (Ici 0))
    (hdiff : ∀ b : Bool, DifferentiableOn ℝ (Phat b) (Ioi 0))
    (hgrowth₀ : ∀ b : Bool, ∃ C M : ℝ, 0 ≤ C ∧ M < s ∧
      ∀ t : ℝ, 0 ≤ t → ‖Phat b t‖ ≤ C * Real.exp (M * t))
    (hint₁ : ∀ b : Bool, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • deriv (Phat b) t) (Ioi 0))
    (hinit : ∀ b : Bool, Phat b 0 = 1)
    (hgfrt : ∀ b : Bool, ∀ t > (0 : ℝ),
      MeasureTheory.caputoDeriv ν 0 (Phat b) t =
        -((v * rtSign b) • MeasureTheory.riemannLiouvilleIntegral (1 - μ) 0
          (fun τ ↦ -(Complex.I * (k : ℂ)) * Phat b τ) t) +
        α • (projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat c) t) -
          MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat b) t)) :
    projOp (fun b ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • Phat b t) =
      (pHatTilde v α (eta ν μ lam) (eps ν lam) k s : ℂ) := by
  let Lhat : Bool → ℂ := fun b ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • Phat b t
  refine solve_gfrt_laplace_fourier hα hs Lhat fun b ↦ ?_
  have hint_f : ∀ c : Bool, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • Phat c t) (Ioi 0) :=
    fun c ↦ by
      obtain ⟨C, M, hC, hMs, hb⟩ := hgrowth₀ c
      exact integrableOn_exp_neg_mul_Ioi_of_bound hC hMs
        ((hcont c).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) hb
  have hint_dx : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) • (-(Complex.I * (k : ℂ)) * Phat b t)) (Ioi 0) :=
    ((hint_f b).const_mul (-(Complex.I * (k : ℂ)))).congr (.of_forall fun t ↦ by
      dsimp only; rw [Complex.real_smul, Complex.real_smul]; ring)
  have hint_μ :=
    (integrableOn_exp_neg_mul_rl_complex (α := 1 - μ) (by linarith) hs hint_dx).1
  have hint_lam : ∀ c : Bool, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) •
      MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat c) t) (Ioi 0) := fun c ↦
    (integrableOn_exp_neg_mul_rl_complex (α := 1 - lam) (by linarith) hs (hint_f c)).1
  have hI_lhs := laplace_caputoDeriv_complex hν1 hs (hcont b) (hdiff b) (hgrowth₀ b) (hint₁ b)
  rw [hinit b, mul_one] at hI_lhs
  have hI_dx : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • (-(Complex.I * (k : ℂ)) * Phat b t)) =
      -(Complex.I * (k : ℂ)) * Lhat b := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Complex.real_smul, Complex.real_smul]; ring
  have hI_μ : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) •
      MeasureTheory.riemannLiouvilleIntegral (1 - μ) 0
        (fun τ ↦ -(Complex.I * (k : ℂ)) * Phat b τ) t) =
      ((s ^ (μ - 1) : ℝ) : ℂ) * (-(Complex.I * (k : ℂ)) * Lhat b) := by
    rw [laplace_riemannLiouvilleIntegral_complex (by linarith : 0 < 1 - μ) hs hint_dx,
      hI_dx, show -(1 - μ) = μ - 1 by ring]
  have hI_lam : ∀ c : Bool,
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) •
        MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat c) t) =
      ((s ^ (lam - 1) : ℝ) : ℂ) * Lhat c := fun c ↦ by
    rw [laplace_riemannLiouvilleIntegral_complex (by linarith : 0 < 1 - lam) hs (hint_f c),
      show -(1 - lam) = lam - 1 by ring]
  have hproj_eq : (fun t : ℝ ↦ Real.exp (-s * t) •
      projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat c) t)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) • (Real.exp (-s * t) •
        MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat true) t +
        Real.exp (-s * t) • MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat false) t) := by
    ext t
    have hproj :
        projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat c) t) =
          (1 / 2 : ℝ) • (MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat true) t +
            MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat false) t) := rfl
    rw [hproj, smul_comm, smul_add]
  have hproj_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) •
      projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat c) t)) (Ioi 0) :=
    hproj_eq ▸ ((hint_lam true).add (hint_lam false)).smul (1 / 2 : ℝ)
  have hproj_val : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) •
      projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat c) t)) =
      ((s ^ (lam - 1) : ℝ) : ℂ) * projOp Lhat := by
    have hprojL : projOp Lhat = (1 / 2 : ℝ) • (Lhat true + Lhat false) := rfl
    rw [hproj_eq, integral_smul, integral_add (hint_lam true) (hint_lam false), hI_lam true,
      hI_lam false, hprojL, Complex.real_smul, Complex.real_smul]; ring
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) •
        MeasureTheory.caputoDeriv ν 0 (Phat b) t) =
      (∫ t in Ioi (0 : ℝ), -(v * rtSign b) • (Real.exp (-s * t) •
        MeasureTheory.riemannLiouvilleIntegral (1 - μ) 0
          (fun τ ↦ -(Complex.I * (k : ℂ)) * Phat b τ) t)) +
      ∫ t in Ioi (0 : ℝ), α • (Real.exp (-s * t) •
        projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat c) t) -
        Real.exp (-s * t) • MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat b) t) := by
    rw [← integral_add]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hgfrt b t ht]
      simp only [smul_add, smul_neg, smul_sub, smul_comm (Real.exp (-s * t)) (v * rtSign b),
        smul_comm (Real.exp (-s * t)) α, neg_smul]
    · exact (hint_μ.smul (v * rtSign b)).neg.congr (.of_forall fun _ ↦ by simp [neg_smul])
    · exact (hproj_int.sub (hint_lam b)).smul α
  rw [hcongr, integral_smul, hI_μ, integral_smul, integral_sub hproj_int (hint_lam b), hproj_val,
    hI_lam b, Complex.real_smul, Complex.real_smul, Complex.ofReal_neg] at hI_lhs
  suffices hcast : (((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
        Complex.I * ((s ^ (μ - 1) * v * k * rtSign b : ℝ) : ℂ)) * Lhat b -
        (((s ^ (ν - 1) : ℝ) : ℂ) + ((α * s ^ (lam - 1) : ℝ) : ℂ) * projOp Lhat) =
      (((s ^ ν : ℝ) : ℂ) * Lhat b - ((s ^ (ν - 1) : ℝ) : ℂ)) -
        ((-((v * rtSign b : ℝ) : ℂ)) * (((s ^ (μ - 1) : ℝ) : ℂ) *
          (-(Complex.I * (k : ℂ)) * Lhat b)) +
        (α : ℂ) * (((s ^ (lam - 1) : ℝ) : ℂ) * projOp Lhat -
          ((s ^ (lam - 1) : ℝ) : ℂ) * Lhat b)) from
    sub_eq_zero.mp (hcast.trans (sub_eq_zero.mpr hI_lhs.symm))
  push_cast; ring

/-- **Spatial-to-Fourier–Laplace `GFRT` bridge**: if $P_{\mathbf{e}}(t, x)$ has integrable spatial
slices and integrable spatial derivatives $\partial_x P_{\mathbf{e}}(t, \cdot)$ whose spatial
Fourier transforms satisfy the time-domain `GFRT` equation with $\hat{P}_{\mathbf{e}}(k, 0) = 1$,
then `fourier_deriv_eq` turns spatial differentiation into $-i k$ and
`gfrt_laplace_fourier_eq_pHatTilde` yields
$\hat{\tilde{P}}(k, s) = \mathrm{pHatTilde}(v, \alpha, \eta, \epsilon, k, s)$. -/
theorem gfrt_spatial_laplace_fourier_eq_pHatTilde {v α ν μ lam k s : ℝ}
    (hα : 0 ≤ α) (hν1 : ν < 1) (hμ1 : μ < 1) (hlam1 : lam < 1) (hs : 0 < s)
    {P : Bool → ℝ → ℝ → ℂ}
    (hP_int : ∀ b : Bool, ∀ t : ℝ, Integrable (P b t))
    (hP_diff : ∀ b : Bool, ∀ t : ℝ, Differentiable ℝ (P b t))
    (hdP_int : ∀ b : Bool, ∀ t : ℝ, Integrable (deriv (P b t)))
    (hcont : ∀ b : Bool, ContinuousOn
      (fun t ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b t x) (Ici 0))
    (hdiff : ∀ b : Bool, DifferentiableOn ℝ
      (fun t ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b t x) (Ioi 0))
    (hgrowth₀ : ∀ b : Bool, ∃ C M : ℝ, 0 ≤ C ∧ M < s ∧
      ∀ t : ℝ, 0 ≤ t → ‖∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b t x‖ ≤
        C * Real.exp (M * t))
    (hint₁ : ∀ b : Bool, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • deriv (fun u ↦
      ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b u x) t) (Ioi 0))
    (hinit : ∀ b : Bool, (∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b 0 x) = 1)
    (hgfrt : ∀ b : Bool, ∀ t > (0 : ℝ),
      MeasureTheory.caputoDeriv ν 0
        (fun u ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b u x) t =
        -((v * rtSign b) • MeasureTheory.riemannLiouvilleIntegral (1 - μ) 0
          (fun τ ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * deriv (P b τ) x) t) +
        α • (projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0
            (fun u ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P c u x) t) -
          MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0
            (fun u ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b u x) t)) :
    projOp (fun b ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) •
        ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b t x) =
      (pHatTilde v α (eta ν μ lam) (eps ν lam) k s : ℂ) := by
  refine gfrt_laplace_fourier_eq_pHatTilde hα hν1 hμ1 hlam1 hs
    hcont hdiff hgrowth₀ hint₁ hinit fun b t ht ↦ ?_
  have hdx_eq : (fun τ ↦ -(Complex.I * (k : ℂ)) *
      ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b τ x) =
      fun τ ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * deriv (P b τ) x := by
    ext τ
    exact (fourier_deriv_eq (hP_int b τ) (hP_diff b τ) (hdP_int b τ) k).symm
  rw [hdx_eq]
  exact hgfrt b t ht

end Papers.arxiv_2410_10608
