module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2405_05056.FredholmEquilibrium
public import Papers.arxiv_2405_05056.HeatKernelTransform
public import Papers.arxiv_2405_05056.MasslessDensities
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Massive Spectral Estimators, Mass Transformation, and Multi-Fermion Remarks

Formalization of Section 4.2 (`subsec:estimators_non_zero_mass`, excluding the quartic coupling
shift proved in `MassiveDiracSpectra.lean`) and the multi-fermion remarks of Section 5
(`sec:discussion`) of Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries
coupled to fermions* (`arXiv:2405.05056`), under standard Lean axioms.

## Main declarations

* `sqrtSPlusOneCut`, `kernelKTilde`: rescaled one-cut Fredholm formulation `eq:equation_for_phi`,
  uniform `O(m⁻²)` decay and `φ_m → p` as `m → ∞`, and Poisson limit `(1 + β₂ / β) φ x = p x`.
* `rhoMassTransformed`, `rhoMassTransformedSourceLit`, `erratum_mass_transformation_signed_neg`:
  exact pushforward density, Case-1 sign counterexample for `eq:mass_transformation`, pushforward
  integral identity, and `massPushforwardMeasure`.
* `fermionForceKernel`, `fermionForceKernel_le_at_mass`: anomalous fermion repulsion peak
  at `r = m`.
* `diracHeatKernelOfDensity`, `densitySpectralDim_rhoMassTransformed`,
  `densitySpectralVar_rhoMassTransformed`, `massTransformed_heatKernelDSq_eq`: mass shift
  `d^m_s(t) = 2 t m^2 + d^0_s(t)` and invariance `v^m_s(t) = v^0_s(t)`.
* `multiFermionPairAction`, `multiFermionKernelKTilde`, `trace_tensorProduct_one`: multi-fermion
  action and kernel additivity, and `Tr(D_geom ⊗ 1) = dim(H_F) * Tr(D_geom)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Complex Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

/-! ## Section 1: Rescaled Fredholm Kernel `K̃` and `m → ∞`, `m → 0+` Asymptotics -/

section RescaledFredholm

/-- Upper boundary value `(1 / i) lim_{ε → 0+} √s(x + i ε) = √(a^2 - x^2)` on `[-a, a]`. -/
def sqrtSPlusOneCut (a x : ℝ) : ℝ := Real.sqrt (a ^ 2 - x ^ 2)

theorem sqrtSPlusOneCut_def : sqrtSPlusOneCut = fun a x : ℝ ↦ Real.sqrt (a ^ 2 - x ^ 2) := by rfl

@[simp] theorem sqrtSPlusOneCut_apply (a x : ℝ) :
    sqrtSPlusOneCut a x = Real.sqrt (a ^ 2 - x ^ 2) := by rfl

/-- Rescaled Fredholm integral kernel `K̃(x, y)` from Equation `eq:equation_for_phi`. -/
def kernelKTilde (sqrtS : ℂ → ℂ) (sqrtSPlus : ℝ → ℝ) (β β2 m x y : ℝ) : ℝ :=
  (β2 / (Real.pi * β)) *
    ((sqrtSPlus y : ℂ) / sqrtS (y + m * Complex.I) / (y - x + m * Complex.I)).re

theorem kernelKTilde_def : kernelKTilde = fun (sqrtS : ℂ → ℂ) (sqrtSPlus : ℝ → ℝ)
    (β β2 m x y : ℝ) ↦ (β2 / (Real.pi * β)) *
      ((sqrtSPlus y : ℂ) / sqrtS (y + m * Complex.I) / (y - x + m * Complex.I)).re := by rfl

@[simp] theorem kernelKTilde_apply (sqrtS : ℂ → ℂ) (sqrtSPlus : ℝ → ℝ) (β β2 m x y : ℝ) :
    kernelKTilde sqrtS sqrtSPlus β β2 m x y = (β2 / (Real.pi * β)) *
      ((sqrtSPlus y : ℂ) / sqrtS (y + m * Complex.I) / (y - x + m * Complex.I)).re := by rfl

theorem kernelKTilde_eq_mul_kernelKSigma (sqrtS : ℂ → ℂ) (sqrtSPlus : ℝ → ℝ)
    (β β2 m x y : ℝ) :
    kernelKTilde sqrtS sqrtSPlus β β2 m x y =
      (β2 / (Real.pi * β)) * sqrtSPlus y * kernelKSigma sqrtS m x y := by
  rw [kernelKTilde_apply, kernelKSigma_apply,
    show (sqrtSPlus y : ℂ) / sqrtS (y + m * Complex.I) / (y - x + m * Complex.I) =
      (sqrtSPlus y : ℂ) * (sqrtS (y + m * Complex.I) * (y + m * Complex.I - x))⁻¹ by
      rw [div_div, div_eq_mul_inv,
        show (y : ℂ) - x + m * Complex.I = y + m * Complex.I - x by ring],
    Complex.re_ofReal_mul, mul_assoc]

private theorem ae_mem_Ioo_Icc (a : ℝ) :
    ∀ᵐ y ∂(volume.restrict (Icc (-a) a)), y ∈ Ioo (-a) a := by
  rw [ae_iff, show {y | y ∉ Ioo (-a) a} = (Ioo (-a) a)ᶜ from rfl,
    Measure.restrict_apply measurableSet_Ioo.compl]
  refine measure_mono_null (fun y ⟨h1, h2⟩ ↦ ?_) ((Set.toFinite {-a, a}).measure_zero volume)
  simp only [mem_compl_iff, mem_Ioo, mem_Icc, mem_insert_iff, mem_singleton_iff] at h1 h2 ⊢
  by_contra h; push Not at h
  exact h1 ⟨lt_of_le_of_ne h2.1 (Ne.symm h.1), lt_of_le_of_ne h2.2 h.2⟩

/-- Reduction of `OneCutFredholmSystem` to the rescaled `φ`-equation `eq:equation_for_phi`. -/
theorem oneCutFredholmSystem_phi_eq {β β2 g4 g2' a μ₂ m : ℝ} (_ha : 0 < a) (hβ : β ≠ 0)
    {ρ : ℝ → ℝ} (hsys : OneCutFredholmSystem β β2 g4 g2' a μ₂ m ρ) :
    let φ : ℝ → ℝ := fun x ↦ ρ x / sqrtSPlusOneCut a x
    let p : ℝ → ℝ := fun x ↦
      (2 / (Real.pi * β)) * (8 * g4 * x ^ 2 + (4 * g4 * a ^ 2 + 24 * g4 * μ₂ + 4 * g2'))
    ∀ x ∈ Ioo (-a) a,
      φ x = p x + ∫ y in Icc (-a) a,
        kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * φ y := by
  intro φ p x hx
  have hpos : 0 < Real.sqrt (a ^ 2 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  have hρx := (oneCutFredholmSystem_iff β β2 g4 g2' a μ₂ m ρ).mp hsys |>.1 x ⟨hx.1.le, hx.2.le⟩
  have hcongr : (fun y ↦ kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * φ y)
      =ᵐ[volume.restrict (Icc (-a) a)]
      fun y ↦ (β2 / (Real.pi * β)) * (kernelKSigma (sqrtSOneCut a) m x y * ρ y) := by
    filter_upwards [ae_mem_Ioo_Icc a] with y hy
    have hne : sqrtSPlusOneCut a y ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne'
    dsimp only [φ]; rw [kernelKTilde_eq_mul_kernelKSigma]; field_simp [hne]
  rw [integral_congr_ae hcongr, integral_const_mul]
  dsimp only [φ, p]; rw [sqrtSPlusOneCut_apply, hρx]; field_simp [hpos.ne', hβ, Real.pi_ne_zero]

private theorem norm_sq_sub_ofReal_sq_eq (a y m : ℝ) :
    ‖((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2‖ ^ 2 =
        (a ^ 2 - y ^ 2 + m ^ 2) ^ 2 + 4 * m ^ 2 * y ^ 2 ∧
      ‖((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2‖ ^ 2 =
        (m ^ 2 + y ^ 2 - a ^ 2) ^ 2 + 4 * m ^ 2 * a ^ 2 := by
  have hre : (((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2).re = y ^ 2 - m ^ 2 - a ^ 2 := by
    simp [sq]
  have him : (((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2).im = 2 * m * y := by simp [sq]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him]; constructor <;> ring

private theorem norm_sub_add_mul_I_ge (x y m : ℝ) : |m| ≤ ‖(y : ℂ) - x + m * Complex.I‖ := by
  simpa using Complex.abs_im_le_norm ((y : ℂ) - x + m * Complex.I)

private theorem sqrtSOneCut_norm_ge_of_sq_le (a y m r : ℝ)
    (h1 : (r ^ 2) ^ 2 ≤ (a ^ 2 - y ^ 2 + m ^ 2) ^ 2 + 4 * m ^ 2 * y ^ 2) :
    r ≤ ‖sqrtSOneCut a (y + m * Complex.I)‖ := by
  refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (norm_nonneg _) ?_
  have hsq : ‖sqrtSOneCut a (y + m * Complex.I)‖ ^ 2 =
      ‖((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2‖ := by rw [← norm_pow, sqrtSOneCut_sq]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, hsq, (norm_sq_sub_ofReal_sq_eq a y m).1]
  exact h1

private theorem continuous_kernelKTilde_oneCut (a β β2 x : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous fun y : ℝ ↦ kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y := by
  rw [kernelKTilde_def]
  refine Continuous.mul continuous_const (Complex.continuous_re.comp (Continuous.div
    (Continuous.div (Complex.continuous_ofReal.comp (by rw [sqrtSPlusOneCut_def]; fun_prop))
      ((continuousOn_sqrtSOneCut_upperHalfPlane a).comp_continuous (by fun_prop) fun _ ↦ by
        simp [hm])
      fun _ ↦ sqrtSOneCut_ne_zero_of_im_pos a (by simp [hm])) (by fun_prop) fun _ h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith))

private theorem integrableOn_kernelKTilde_mul (a β β2 x : ℝ) {m : ℝ} (hm : 0 < m)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Icc (-a) a)) :
    IntegrableOn (fun y ↦ kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * g y)
      (Icc (-a) a) := by
  have hKc := continuous_kernelKTilde_oneCut a β β2 x hm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc.continuousOn
  exact (hg.norm.const_mul (max M 0)).mono'
    ((hKc.continuousOn.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left M 0)) (abs_nonneg _))

theorem sqrtSOneCut_norm_ge_of_mem_Icc {a y : ℝ} (hy : y ∈ Icc (-a) a) (m : ℝ) :
    |m| ≤ ‖sqrtSOneCut a (y + m * Complex.I)‖ := by
  have hdiff : 0 ≤ a ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
  refine sqrtSOneCut_norm_ge_of_sq_le a y m |m| ?_
  rw [sq_abs]
  nlinarith [sq_nonneg (a ^ 2 - y ^ 2), mul_nonneg hdiff (sq_nonneg m), sq_nonneg (m * y)]

theorem sqrtSOneCut_norm_ge_of_sq_gt (a y m : ℝ) (hm : a ^ 2 < m ^ 2) :
    Real.sqrt (m ^ 2 - a ^ 2) ≤ ‖sqrtSOneCut a (y + m * Complex.I)‖ := by
  refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (norm_nonneg _) ?_
  have hsq : ‖sqrtSOneCut a (y + m * Complex.I)‖ ^ 2 =
      ‖((y : ℂ) + m * Complex.I) ^ 2 - (a : ℂ) ^ 2‖ := by rw [← norm_pow, sqrtSOneCut_sq]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Real.sq_sqrt (by linarith), hsq,
    (norm_sq_sub_ofReal_sq_eq a y m).2]
  nlinarith [sq_nonneg y, sq_nonneg (m * a)]

private theorem abs_kernelKTilde_oneCut_le_div {a β β2 m x y s0 d0 : ℝ}
    (hs0 : 0 < s0) (hd0 : 0 < d0) (hs : s0 ≤ ‖sqrtSOneCut a (y + m * Complex.I)‖)
    (hd : d0 ≤ ‖(y : ℂ) - x + m * Complex.I‖) :
    |kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y| ≤
      (|β2 / (Real.pi * β)| * sqrtSPlusOneCut a y) / (s0 * d0) := by
  have hsp : 0 ≤ sqrtSPlusOneCut a y := by rw [sqrtSPlusOneCut_apply]; exact Real.sqrt_nonneg _
  rw [kernelKTilde_apply, abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
  rw [norm_div, norm_div, div_div, Complex.norm_real, Real.norm_of_nonneg hsp]
  exact div_le_div₀ hsp le_rfl (mul_pos hs0 hd0) (mul_le_mul hs hd hd0.le (norm_nonneg _))

/-- Uniform `O(m⁻²)` bound for `kernelKTilde` valid for all `m > 0` and `y ∈ [-a, a]`. -/
theorem abs_kernelKTilde_oneCut_le_of_pos {a β β2 m x y : ℝ}
    (hy : y ∈ Icc (-a) a) (hm : 0 < m) :
    |kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y| ≤
      (|β2 / (Real.pi * β)| * a) / m ^ 2 := by
  have hs_ge : m ≤ ‖sqrtSOneCut a (y + m * Complex.I)‖ := by
    simpa [abs_of_pos hm] using sqrtSOneCut_norm_ge_of_mem_Icc hy m
  have hd_ge : m ≤ ‖(y : ℂ) - x + m * Complex.I‖ := by
    simpa [abs_of_pos hm] using norm_sub_add_mul_I_ge x y m
  have hnum : sqrtSPlusOneCut a y ≤ a :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg y])).trans_eq
      (Real.sqrt_sq (by linarith [hy.1, hy.2]))
  refine (abs_kernelKTilde_oneCut_le_div hm hm hs_ge hd_ge).trans ?_
  rw [sq]; exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnum (abs_nonneg _)) (mul_pos hm hm).le

/-- Uniform `O(m⁻²)` bound for `kernelKTilde` on `x, y ∈ [-a, a]` when `√(a^2 + 1) ≤ m`. -/
theorem abs_kernelKTilde_oneCut_le_of_le {a β β2 m x y : ℝ}
    (hy : y ∈ Icc (-a) a) (hm : Real.sqrt (a ^ 2 + 1) ≤ m) :
    |kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y| ≤
      (|β2 / (Real.pi * β)| * a) / m ^ 2 :=
  abs_kernelKTilde_oneCut_le_of_pos hy (lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hm)

/-- Pointwise convergence `kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y → 0`
as `m → ∞` for all `a β β2 x y : ℝ`. -/
theorem tendsto_kernelKTilde_oneCut_atTop (a β β2 x y : ℝ) :
    Tendsto (fun m : ℝ ↦ kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y)
      atTop (𝓝 0) := by
  let C : ℝ := |β2 / (Real.pi * β)| * sqrtSPlusOneCut a y
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (Real.sqrt (a ^ 2 + 1))] with m hm
  have hm_sq : a ^ 2 + 1 ≤ m ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2; rwa [Real.sq_sqrt (by positivity)] at this
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hm
  have hs_ge : 1 ≤ ‖sqrtSOneCut a (y + m * Complex.I)‖ := le_trans
    (by simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ m ^ 2 - a ^ 2))
    (sqrtSOneCut_norm_ge_of_sq_gt a y m (by linarith))
  have hd_ge : m ≤ ‖(y : ℂ) - x + m * Complex.I‖ := by
    simpa [abs_of_pos hm_pos] using norm_sub_add_mul_I_ge x y m
  rw [Real.norm_eq_abs]
  simpa [C, one_mul] using abs_kernelKTilde_oneCut_le_div zero_lt_one hm_pos hs_ge hd_ge

private theorem abs_integral_kernelKTilde_mul_le {a β β2 x m : ℝ} (hm : 0 < m)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Icc (-a) a)) :
    |∫ y in Icc (-a) a, kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * g y| ≤
      ((|β2 / (Real.pi * β)| * |a|) / m ^ 2) * ∫ y in Icc (-a) a, |g y| := by
  have hint := integrableOn_kernelKTilde_mul a β β2 x hm hg
  refine (abs_integral_le_integral_abs.trans (setIntegral_mono_on hint.norm
    (hg.norm.const_mul _) measurableSet_Icc fun y hy ↦ ?_)).trans_eq (integral_const_mul _ _)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_right ((abs_kernelKTilde_oneCut_le_of_pos hy hm).trans ?_)
    (abs_nonneg _)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self a) (abs_nonneg _))
    (sq_nonneg _)

private lemma div_sq_lt_of_gt {C ε m : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hm : max 1 (Real.sqrt (C / ε)) < m) : 0 < m ∧ C < ε * m ^ 2 := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hm.le)
  have hmc : C / ε < m ^ 2 := by
    have := mul_self_lt_mul_self (Real.sqrt_nonneg _) ((le_max_right 1 _).trans_lt hm)
    rwa [← sq, ← sq, Real.sq_sqrt (div_nonneg hC hε.le)] at this
  exact ⟨hm0, by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hmc⟩

/-- Uniform integral decay `sup_{x ∈ [-a, a]} ‖∫ y in [-a, a], K̃(x, y) φ(y) dy‖ → 0`
as `m → ∞`. -/
theorem tendstoUniformlyOn_integral_kernelKTilde_atTop (a β β2 : ℝ)
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Icc (-a) a)) :
    TendstoUniformlyOn
      (fun (m x : ℝ) ↦
        ∫ y in Icc (-a) a, kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * φ y)
      (fun _ ↦ (0 : ℝ)) atTop (Icc (-a) a) := by
  let C : ℝ := (|β2 / (Real.pi * β)| * |a|) * ∫ y in Icc (-a) a, |φ y|
  have hC : 0 ≤ C :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_gt_atTop (max 1 (Real.sqrt (C / ε)))] with m hm x _
  obtain ⟨hmpos, h1⟩ := div_sq_lt_of_gt hC hε hm
  rw [dist_zero_left, Real.norm_eq_abs]
  refine (abs_integral_kernelKTilde_mul_le hmpos hφ).trans_lt ?_
  rw [show ((|β2 / (Real.pi * β)| * |a|) / m ^ 2) * ∫ y in Icc (-a) a, |φ y| = C / m ^ 2 by
    dsimp only [C]; ring, div_lt_iff₀ (sq_pos_of_pos hmpos)]
  exact h1

/-- Uniform `O(m⁻²)` convergence `φ_m → p` on `[-a, a]` as `m → ∞` for solutions to the
rescaled Fredholm equation `φ_m x = p x + ∫ K̃(x, y) φ_m(y) dy`. -/
theorem oneCut_phi_tendstoUniformlyOn_p_atTop {a : ℝ} (ha : 0 ≤ a) (β β2 : ℝ)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc (-a) a)) {φ : ℝ → ℝ → ℝ}
    (hsol : ∀ᶠ m in atTop, IntegrableOn (φ m) (Icc (-a) a) ∧ ∀ x ∈ Icc (-a) a,
      φ m x = p x + ∫ y in Icc (-a) a,
        kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * φ m y) :
    TendstoUniformlyOn φ p atTop (Icc (-a) a) := by
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  let C₀ : ℝ := |β2 / (Real.pi * β)| * a
  let P' : ℝ := max P 0
  have hvol : volume.real (Icc (-a) a) = 2 * a := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hbound : ∀ᶠ m in atTop, ∀ x ∈ Icc (-a) a, |φ m x - p x| ≤ (4 * a * C₀ * P') / m ^ 2 := by
    filter_upwards [hsol, eventually_ge_atTop (max 1 (Real.sqrt (4 * a * C₀)))] with m hm hm_le
    obtain ⟨hφint, heq⟩ := hm
    have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hm_le)
    have hmc : 4 * a * C₀ ≤ m ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right 1 _).trans hm_le) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    let I_m : ℝ := ∫ y in Icc (-a) a, ‖φ m y‖
    have hI_nonneg : 0 ≤ I_m := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
    have hstep : ∀ x ∈ Icc (-a) a, |φ m x - p x| ≤ (C₀ / m ^ 2) * I_m := fun x hx ↦ by
      rw [heq x hx, add_sub_cancel_left]
      simpa [I_m, C₀, abs_of_nonneg ha, Real.norm_eq_abs] using
        abs_integral_kernelKTilde_mul_le hmpos hφint
    have hIm_le : I_m ≤ 2 * a * (P' + (C₀ / m ^ 2) * I_m) := by
      refine (setIntegral_mono_on hφint.norm
        (integrableOn_const (C := P' + (C₀ / m ^ 2) * I_m)
          (hs := isCompact_Icc.measure_lt_top.ne))
        measurableSet_Icc fun x hx ↦ ?_).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, hvol])
      have hpx : |p x| ≤ P := by simpa [Real.norm_eq_abs] using hP x hx
      rw [Real.norm_eq_abs]
      exact ((abs_add_le (p x) (φ m x - p x)).trans' (by rw [add_sub_cancel])).trans
        (add_le_add (hpx.trans (le_max_left P 0)) (hstep x hx))
    have hhalf : 2 * a * (C₀ / m ^ 2) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hmpos)]; linarith
    have hIm_bound : I_m ≤ 4 * a * P' := by
      linarith [mul_le_mul_of_nonneg_right
        (by linarith : (1 / 2 : ℝ) ≤ 1 - 2 * a * (C₀ / m ^ 2)) hI_nonneg]
    exact fun x hx ↦ (hstep x hx).trans
      ((mul_le_mul_of_nonneg_left hIm_bound (by positivity)).trans_eq (by ring))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hbound, eventually_gt_atTop (max 1 (Real.sqrt (4 * a * C₀ * P' / ε)))]
    with m hm_b hm_gt x hx
  obtain ⟨hmpos, h1⟩ := div_sq_lt_of_gt (by positivity : 0 ≤ 4 * a * C₀ * P') hε hm_gt
  rw [dist_comm, Real.dist_eq]
  exact (hm_b x hx).trans_lt (by rw [div_lt_iff₀ (sq_pos_of_pos hmpos)]; exact h1)

/-- Boundary ratio `√s_+(y) / √s(y + i m) → i⁻¹` as `m → 0+` for `y ∈ (-a, a)`. -/
theorem tendsto_sqrtSPlus_div_sqrtS_oneCut {a y : ℝ} (ha : 0 < a) (hy : y ∈ Ioo (-a) a) :
    Tendsto (fun m : ℝ ↦ (sqrtSPlusOneCut a y : ℂ) / sqrtSOneCut a (y + m * Complex.I))
      (𝓝[>] 0) (𝓝 (Complex.I⁻¹)) := by
  have hpos : 0 < Real.sqrt (a ^ 2 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  have hlim := (tendsto_const_nhds (x := (sqrtSPlusOneCut a y : ℂ))).div
    (tendsto_sqrtSOneCut_nhdsGT ha hy)
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'))
  rwa [sqrtSPlusOneCut_apply, mul_comm Complex.I,
    div_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpos.ne')] at hlim

/-- Upper boundary limit `(1 / i) √s(y + i m) → √s_+(y)` as `m → 0+` on `(-a, a)`. -/
theorem tendsto_inv_I_mul_sqrtSOneCut_nhdsGT {a y : ℝ} (ha : 0 < a) (hy : y ∈ Ioo (-a) a) :
    Tendsto (fun m : ℝ ↦ Complex.I⁻¹ * sqrtSOneCut a (y + m * Complex.I))
      (𝓝[>] 0) (𝓝 (sqrtSPlusOneCut a y : ℂ)) := by
  have hlim := (tendsto_const_nhds (x := Complex.I⁻¹)).mul (tendsto_sqrtSOneCut_nhdsGT ha hy)
  rwa [← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul] at hlim

private theorem sqrtSOneCut_im_pos_of_lt {a y m : ℝ} (ha : 0 < a) (hy : y < a) (hm : 0 < m) :
    0 < (sqrtSOneCut a (y + m * Complex.I)).im := by
  let z : ℂ := (y : ℂ) + m * Complex.I
  let w : ℂ := (z + a) / (z - a)
  have hwim : w.im < 0 := by
    have hns : 0 < Complex.normSq (z - a) := Complex.normSq_pos.mpr fun h ↦ by
      have := congrArg Complex.im h; simp [z] at this; linarith
    have him : w.im = (-2 * a * m) / Complex.normSq (z - a) := by
      dsimp [w]; rw [Complex.div_im, ← sub_div]; congr 1; simp [z]; ring
    rw [him]; exact div_neg_of_neg_of_pos (by nlinarith) hns
  have hu : Complex.sqrt w = ↑(Real.sqrt ((‖w‖ + w.re) / 2)) +
      (-Real.sqrt ((‖w‖ - w.re) / 2) : ℝ) * Complex.I := by
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hwim)]
    simp
  have hwre : |w.re| < ‖w‖ := lt_of_pow_lt_pow_left₀ (2 : ℕ) (norm_nonneg _) (by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, ← sq, ← sq]
    nlinarith [sq_pos_of_ne_zero hwim.ne])
  rw [sqrtSOneCut_apply]
  change 0 < ((z - a) * Complex.sqrt w).im
  rw [Complex.mul_im, hu, show (z - a).re = y - a by simp [z], show (z - a).im = m by simp [z]]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_one,
    zero_add]
  linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : y - a ≤ 0)
    (neg_nonpos.mpr (Real.sqrt_nonneg ((‖w‖ - w.re) / 2))),
    mul_pos hm (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hwre).1] : 0 < (‖w‖ + w.re) / 2))]

private theorem continuous_poissonKernel (x : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous fun y : ℝ ↦ m / (Real.pi * ((y - x) ^ 2 + m ^ 2)) :=
  continuous_const.div (continuous_const.mul ((continuous_sub_right x).pow 2 |>.add
    continuous_const)) fun _ ↦ by positivity

/-- Exact arctangent evaluation of the Poisson kernel integral on `[b, c]`. -/
theorem integral_Icc_poissonKernel {b c x m : ℝ} (hbc : b ≤ c) (hm : 0 < m) :
    ∫ y in Icc b c, m / (Real.pi * ((y - x) ^ 2 + m ^ 2)) =
      (Real.arctan ((c - x) / m) - Real.arctan ((b - x) / m)) / Real.pi := by
  have hd : ∀ y ∈ uIcc b c, HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - x) / m) / Real.pi)
      (m / (Real.pi * ((y - x) ^ 2 + m ^ 2))) y := fun y _ ↦ by
    refine (((Real.hasDerivAt_arctan ((y - x) / m)).comp y
      (by simpa using ((hasDerivAt_id y).sub_const x).div_const m)).div_const
        Real.pi).congr_deriv ?_
    have hden : (y - x) ^ 2 + m ^ 2 ≠ 0 := by positivity
    field_simp [hm.ne', Real.pi_ne_zero, hden]; ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_poissonKernel x hm).intervalIntegrable _ _)]
  ring

/-- Nascent-delta limit for the Poisson kernel on `[-a, a]` as `m → 0+`. -/
theorem tendsto_integral_poissonKernel_nhdsGT {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-a) a)) :
    Tendsto (fun m : ℝ ↦ ∫ y in Icc (-a) a, (m / (Real.pi * ((y - x) ^ 2 + m ^ 2))) * φ y)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  let P : ℝ → ℝ → ℝ := fun m y ↦ m / (Real.pi * ((y - x) ^ 2 + m ^ 2))
  have hP_int : Tendsto (fun m : ℝ ↦ ∫ y in Icc (-a) a, P m y) (𝓝[>] 0) (𝓝 1) := by
    have ht1 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((Filter.Tendsto.pos_mul_atTop (by linarith [hx.2] : 0 < a - x) tendsto_const_nhds
        tendsto_inv_nhdsGT_zero).congr fun m ↦ (div_eq_mul_inv _ m).symm)
    have ht2 := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      ((Filter.Tendsto.const_mul_atTop_of_neg (by linarith [hx.1] : -a - x < 0)
        tendsto_inv_nhdsGT_zero).congr fun m ↦ (div_eq_mul_inv _ m).symm)
    have ht := (ht1.sub ht2).div_const Real.pi
    rw [show (Real.pi / 2 - -(Real.pi / 2)) / Real.pi = 1 by field_simp [Real.pi_ne_zero]; ring]
      at ht
    exact ht.congr' (eventually_nhdsWithin_of_forall fun m (hm : 0 < m) ↦
      (integral_Icc_poissonKernel (by linarith) hm).symm)
  have hP_le : ∀ {m : ℝ}, 0 < m → ∫ y in Icc (-a) a, P m y ≤ 1 := fun {m} hm ↦ by
    rw [integral_Icc_poissonKernel (by linarith) hm, div_le_one Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two ((a - x) / m),
      Real.neg_pi_div_two_lt_arctan ((-a - x) / m)]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.sub (continuousOn_const : ContinuousOn (fun _ ↦ φ x) _))
  let M' : ℝ := max M 0
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hφ_close⟩ :=
    Metric.continuousAt_iff.mp (hφ.continuousAt (Icc_mem_nhds hx.1 hx.2)) (ε / 4) (by positivity)
  let δ : ℝ := min δ₀ (min (x + a) (a - x))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hP_one : ∀ᶠ m in 𝓝[>] 0, |φ x| * |1 - ∫ y in Icc (-a) a, P m y| < ε / 4 := by
    have ht0 := (tendsto_const_nhds (x := |φ x|)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hP_int).abs
    rw [sub_self, abs_zero, mul_zero] at ht0; exact ht0.eventually (gt_mem_nhds (by positivity))
  have hm_small : ∀ᶠ m in 𝓝[>] 0, (2 * a) * M' * (m / (Real.pi * δ ^ 2)) < ε / 4 := by
    have ht0 := ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).div_const
        (Real.pi * δ ^ 2)).const_mul ((2 * a) * M')
    rw [zero_div, mul_zero] at ht0; exact ht0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hP_one, hm_small] with m (hm : 0 < m) h1 h2
  have hP_nn : ∀ y, 0 ≤ P m y := fun y ↦ by dsimp [P]; positivity
  have hP_cont : Continuous (P m) := continuous_poissonKernel x hm
  have hI_P : IntegrableOn (P m) (Icc (-a) a) := hP_cont.continuousOn.integrableOn_Icc
  have hI_Pφ : IntegrableOn (fun y ↦ P m y * φ y) (Icc (-a) a) :=
    (hP_cont.continuousOn.mul hφ).integrableOn_Icc
  have habs_int : IntegrableOn (fun y ↦ P m y * |φ y - φ x|) (Icc (-a) a) :=
    (hP_cont.continuousOn.mul
      (hφ.sub (continuousOn_const : ContinuousOn (fun _ ↦ φ x) _)).abs).integrableOn_Icc
  let S₁ : Set ℝ := Ioo (x - δ) (x + δ)
  have hS₁_sub : S₁ ⊆ Icc (-a) a := fun y hy ↦
    ⟨by linarith [hy.1, min_le_right δ₀ (min (x + a) (a - x)), min_le_left (x + a) (a - x)],
     by linarith [hy.2, min_le_right δ₀ (min (x + a) (a - x)), min_le_right (x + a) (a - x)]⟩
  have hS₁_le : ∫ y in S₁, P m y * |φ y - φ x| ≤ ε / 4 := calc
    ∫ y in S₁, P m y * |φ y - φ x| ≤ ∫ y in S₁, P m y * (ε / 4) :=
      setIntegral_mono_on (habs_int.mono_set hS₁_sub) ((hI_P.mono_set hS₁_sub).mul_const _)
        measurableSet_Ioo fun y hy ↦ mul_le_mul_of_nonneg_left (hφ_close (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1, min_le_left δ₀ (min (x + a) (a - x))],
            by linarith [hy.2, min_le_left δ₀ (min (x + a) (a - x))]⟩)).le (hP_nn y)
    _ = (ε / 4) * ∫ y in S₁, P m y := by rw [integral_mul_const, mul_comm]
    _ ≤ (ε / 4) * ∫ y in Icc (-a) a, P m y := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hI_P (Eventually.of_forall hP_nn) hS₁_sub.eventuallySubset)
        (by positivity)
    _ ≤ ε / 4 := by simpa using mul_le_mul_of_nonneg_left (hP_le hm) (by positivity)
  have hS₂_le : ∫ y in Icc (-a) a \ S₁, P m y * |φ y - φ x| ≤
      (2 * a) * M' * (m / (Real.pi * δ ^ 2)) := by
    have hvol : ∫ _ in Icc (-a) a, (m / (Real.pi * δ ^ 2)) * M' =
        (2 * a) * M' * (m / (Real.pi * δ ^ 2)) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
    rw [← hvol]
    refine (setIntegral_mono_on (habs_int.mono_set Set.sdiff_subset)
      (integrableOn_const (hs := (measure_mono Set.sdiff_subset |>.trans_lt
        isCompact_Icc.measure_lt_top).ne)) (measurableSet_Icc.diff measurableSet_Ioo)
      fun y hy ↦ ?_).trans (setIntegral_mono_set
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        (Eventually.of_forall fun _ ↦ by positivity) Set.sdiff_subset.eventuallySubset)
    have hy_far : δ ≤ |y - x| := by
      by_contra hlt; rw [not_le, abs_lt] at hlt; exact hy.2 ⟨by linarith, by linarith⟩
    have hP_bd : P m y ≤ m / (Real.pi * δ ^ 2) := by
      refine div_le_div_of_nonneg_left hm.le (by positivity)
        (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      have hsq : δ ^ 2 ≤ (y - x) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hδ.le hy_far 2
      linarith [sq_nonneg m]
    have hφ_bd : |φ y - φ x| ≤ M' :=
      (by simpa [Real.norm_eq_abs] using hM y hy.1 : |φ y - φ x| ≤ M).trans (le_max_left M 0)
    exact mul_le_mul hP_bd hφ_bd (abs_nonneg _) (by positivity)
  have hdiff_split : ∫ y in Icc (-a) a, P m y * |φ y - φ x| =
      (∫ y in S₁, P m y * |φ y - φ x|) + (∫ y in Icc (-a) a \ S₁, P m y * |φ y - φ x|) := by
    rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Ioo)
      (habs_int.mono_set hS₁_sub) (habs_int.mono_set Set.sdiff_subset),
      Set.union_sdiff_cancel hS₁_sub]
  have hsplit_eq : (∫ y in Icc (-a) a, P m y * φ y) - φ x =
      (∫ y in Icc (-a) a, P m y * (φ y - φ x)) - φ x * (1 - ∫ y in Icc (-a) a, P m y) := by
    have : ∫ y in Icc (-a) a, P m y * (φ y - φ x) =
        (∫ y in Icc (-a) a, P m y * φ y) - φ x * (∫ y in Icc (-a) a, P m y) := by
      rw [show (fun y ↦ P m y * (φ y - φ x)) = fun y ↦ P m y * φ y - φ x * P m y by ext y; ring,
        integral_sub hI_Pφ (hI_P.const_mul _), integral_const_mul]
    rw [this]; ring
  rw [Real.dist_eq, hsplit_eq]
  have htri : |(∫ y in Icc (-a) a, P m y * (φ y - φ x)) -
      φ x * (1 - ∫ y in Icc (-a) a, P m y)| ≤
      (∫ y in Icc (-a) a, P m y * |φ y - φ x|) + |φ x| * |1 - ∫ y in Icc (-a) a, P m y| := by
    refine (abs_sub _ _).trans (add_le_add (abs_integral_le_integral_abs.trans_eq ?_)
      (abs_mul _ _).le)
    exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by
      rw [abs_mul, abs_of_nonneg (hP_nn y)]
  linarith

private theorem kernelKTilde_remainder_bound {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m y : ℝ}, 0 < m → m ≤ 1 → y ∈ Icc (-a) a →
      ‖((sqrtSPlusOneCut a y : ℂ) / sqrtSOneCut a (y + m * Complex.I) - Complex.I⁻¹) /
          (y - x + m * Complex.I)‖ ≤ B := by
  let δ : ℝ := min (x + a) (a - x) / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith [hx.1]) (by linarith [hx.2])) (by norm_num)
  have hδ1 : δ ≤ (x + a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ2 : δ ≤ (a - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let R : ℝ := max |x - δ| |x + δ|
  have hRa : R < a := max_lt (abs_lt.mpr ⟨by linarith [hx.1, hδ1], by linarith [hx.2]⟩)
    (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2, hδ2]⟩)
  let c : ℝ := a ^ 2 - R ^ 2
  have hc : 0 < c := by dsimp [c]; nlinarith [abs_nonneg (x - δ), le_max_left |x - δ| |x + δ|]
  refine ⟨max ((2 * a + 1) / c) (2 / δ),
    le_trans (div_nonneg (by norm_num) hδ.le) (le_max_right _ _), fun {m y} hm hm1 hy ↦ ?_⟩
  let s : ℂ := sqrtSOneCut a (y + m * Complex.I)
  let p : ℝ := sqrtSPlusOneCut a y
  have hs0 : s ≠ 0 := sqrtSOneCut_ne_zero_of_im_pos a (by simp [hm])
  by_cases hy_close : y ∈ Icc (x - δ) (x + δ)
  · have hyR : |y| ≤ R := abs_le.mpr
      ⟨by linarith [hy_close.1, neg_abs_le (x - δ), le_max_left |x - δ| |x + δ|],
       by linarith [hy_close.2, le_abs_self (x + δ), le_max_right |x - δ| |x + δ|]⟩
    have hcy : c ≤ a ^ 2 - y ^ 2 := by dsimp [c]; rw [← sq_abs y]; nlinarith [abs_nonneg y, hyR]
    have hsp : Real.sqrt c ≤ ‖s‖ := sqrtSOneCut_norm_ge_of_sq_le a y m (Real.sqrt c) (by
      rw [Real.sq_sqrt hc.le]
      nlinarith [sq_nonneg (a ^ 2 - y ^ 2 - c),
        mul_nonneg hc.le (by linarith : 0 ≤ a ^ 2 - y ^ 2 - c), sq_nonneg (m * y), sq_nonneg m])
    have hsim : 0 < s.im := sqrtSOneCut_im_pos_of_lt ha (by linarith [hRa, (abs_le.mp hyR).2]) hm
    have hsip : Real.sqrt c ≤ ‖s + Complex.I * p‖ := calc
      Real.sqrt c ≤ s.im + p := by linarith [Real.sqrt_le_sqrt hcy, sqrtSPlusOneCut_apply a y]
      _ = |(s + Complex.I * (p : ℂ)).im| := by
          rw [show (s + Complex.I * (p : ℂ)).im = s.im + p by simp,
            abs_of_pos (by linarith [Real.sqrt_pos.mpr hc, Real.sqrt_le_sqrt hcy,
              sqrtSPlusOneCut_apply a y])]
      _ ≤ ‖s + Complex.I * (p : ℂ)‖ := Complex.abs_im_le_norm _
    have hsip0 : s + Complex.I * (p : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg norm h0; rw [norm_zero] at this; linarith [Real.sqrt_pos.mpr hc]
    have hsq : s ^ 2 - (Complex.I * (p : ℂ)) ^ 2 = (m : ℂ) * (2 * y * Complex.I - m) := by
      have hdiff : 0 ≤ a ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
      dsimp [s, p]; rw [sqrtSPlusOneCut_apply, sqrtSOneCut_sq, mul_pow,
        ← Complex.ofReal_pow (Real.sqrt _), Real.sq_sqrt hdiff]
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    have hid : (p : ℂ) / s - Complex.I⁻¹ = Complex.I * (s - Complex.I * p) / s := by
      field_simp [hs0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have hfact : (p : ℂ) / s - Complex.I⁻¹ =
        Complex.I * m * (2 * y * Complex.I - m) / (s * (s + Complex.I * p)) := by
      have hmul : Complex.I * (s - Complex.I * p) * (s + Complex.I * p) =
          Complex.I * (s ^ 2 - (Complex.I * p) ^ 2) := by ring
      rw [hid, ← mul_div_mul_right _ _ hsip0, hmul, hsq]; ring
    have hnum_le : ‖(2 * (y : ℂ) * Complex.I - m)‖ ≤ 2 * a + 1 :=
      (norm_sub_le _ _).trans (by
        rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm]
        linarith [abs_le.mpr hy])
    have hd_ge : m ≤ ‖(y : ℂ) - x + m * Complex.I‖ := by
      simpa [abs_of_pos hm] using norm_sub_add_mul_I_ge x y m
    have hd_pos : 0 < ‖(y : ℂ) - x + m * Complex.I‖ := lt_of_lt_of_le hm hd_ge
    calc ‖((p : ℂ) / s - Complex.I⁻¹) / (y - x + m * Complex.I)‖
        = (m / ‖(y : ℂ) - x + m * Complex.I‖) *
            (‖(2 * (y : ℂ) * Complex.I - m)‖ / (‖s‖ * ‖s + Complex.I * p‖)) := by
          rw [hfact, norm_div, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hm.le, norm_mul]; ring
      _ ≤ 1 * ((2 * a + 1) / (Real.sqrt c * Real.sqrt c)) :=
          mul_le_mul ((div_le_one hd_pos).mpr hd_ge) (div_le_div₀ (by positivity) hnum_le
            (mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hc)) (mul_le_mul hsp hsip
              (Real.sqrt_nonneg _) (norm_nonneg _))) (by positivity) zero_le_one
      _ = (2 * a + 1) / c := by rw [one_mul, Real.mul_self_sqrt hc.le]
      _ ≤ max ((2 * a + 1) / c) (2 / δ) := le_max_left _ _
  · have hy_far : δ ≤ |y - x| := by
      by_contra hlt; rw [not_le, abs_lt] at hlt; exact hy_close ⟨by linarith, by linarith⟩
    have hfar : δ ≤ ‖(y : ℂ) - x + m * Complex.I‖ :=
      hy_far.trans (by simpa using Complex.abs_re_le_norm ((y : ℂ) - x + m * Complex.I))
    have hr1 : ‖(p : ℂ) / s‖ ≤ 1 := by
      dsimp [p]; rw [sqrtSPlusOneCut_apply, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine (div_le_one (norm_pos_iff.mpr hs0)).mpr (sqrtSOneCut_norm_ge_of_sq_le a y m _ ?_)
      have hdiff : 0 ≤ a ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
      rw [Real.sq_sqrt hdiff]
      nlinarith [sq_nonneg m, mul_nonneg hdiff (sq_nonneg m), sq_nonneg (m * y)]
    rw [norm_div]
    refine (div_le_div₀ (by norm_num) ((norm_sub_le _ _).trans ?_) hδ hfar).trans
      (le_max_right _ _)
    rw [norm_inv, Complex.norm_I, inv_one]; linarith [hr1]

private theorem re_inv_I_div_sub_add_mul_I (x y m : ℝ) :
    (Complex.I⁻¹ / ((y : ℂ) - x + m * Complex.I)).re = -(m / ((y - x) ^ 2 + m ^ 2)) := by
  let z : ℂ := ((y - x : ℝ) : ℂ) + m * Complex.I
  rw [show (y : ℂ) - x + m * Complex.I = z by dsimp [z]; push_cast; rfl, Complex.inv_I,
    div_eq_mul_inv, Complex.inv_def, mul_left_comm, Complex.mul_re]
  simp [z, Complex.normSq_apply]; ring

private theorem kernelKTilde_split_re (a β β2 m x y : ℝ) :
    kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y =
      (β2 / (Real.pi * β)) * (-(m / ((y - x) ^ 2 + m ^ 2)) +
        (((sqrtSPlusOneCut a y : ℂ) / sqrtSOneCut a (y + m * Complex.I) - Complex.I⁻¹) /
          (y - x + m * Complex.I)).re) := by
  have hsplit : (sqrtSPlusOneCut a y : ℂ) / sqrtSOneCut a (y + m * Complex.I) /
      (y - x + m * Complex.I) =
      Complex.I⁻¹ / (y - x + m * Complex.I) +
        ((sqrtSPlusOneCut a y : ℂ) / sqrtSOneCut a (y + m * Complex.I) - Complex.I⁻¹) /
          (y - x + m * Complex.I) := by rw [← add_div, add_sub_cancel]
  rw [kernelKTilde_apply, hsplit, Complex.add_re, re_inv_I_div_sub_add_mul_I]

private theorem continuous_kernelKTilde_rem (a x : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous fun y : ℝ ↦
      (((sqrtSPlusOneCut a y : ℂ) / sqrtSOneCut a (y + m * Complex.I) - Complex.I⁻¹) /
        (y - x + m * Complex.I)).re :=
  Complex.continuous_re.comp (Continuous.div (Continuous.sub (Continuous.div
    (Complex.continuous_ofReal.comp (by rw [sqrtSPlusOneCut_def]; fun_prop))
    ((continuousOn_sqrtSOneCut_upperHalfPlane a).comp_continuous (by fun_prop) fun _ ↦ by
      simp [hm])
    fun _ ↦ sqrtSOneCut_ne_zero_of_im_pos a (by simp [hm])) continuous_const) (by fun_prop)
    fun _ h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith)

/-- Small-mass limit `m → 0+`: `∫_{-a}^a K̃(x, y) φ(y) dy → -(β₂ / β) φ(x)` for `x ∈ (-a, a)`. -/
theorem tendsto_integral_kernelKTilde_nhdsGT {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a)
    (β β2 : ℝ) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-a) a)) :
    Tendsto (fun m : ℝ ↦
        ∫ y in Icc (-a) a, kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * φ y)
      (𝓝[>] 0) (𝓝 (-(β2 / β) * φ x)) := by
  obtain ⟨B, _, hrem⟩ := kernelKTilde_remainder_bound ha hx
  let rem : ℝ → ℝ → ℝ := fun m y ↦
    (((sqrtSPlusOneCut a y : ℂ) / sqrtSOneCut a (y + m * Complex.I) - Complex.I⁻¹) /
      (y - x + m * Complex.I)).re * φ y
  have hrem_tend : Tendsto (fun m : ℝ ↦ ∫ y in Icc (-a) a, rem m y) (𝓝[>] 0) (𝓝 0) := by
    have hfull : ∀ᵐ y ∂(volume.restrict (Icc (-a) a)), y ∈ Ioo (-a) a ∧ y ≠ x :=
      (ae_mem_Ioo_Icc a).and (ae_restrict_of_ae (ae_iff.mpr (by simp)))
    have hrem0 : Tendsto (fun m : ℝ ↦ ∫ y in Icc (-a) a, rem m y) (𝓝[>] 0)
        (𝓝 (∫ _ in Icc (-a) a, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ B * ‖φ y‖)
        (Eventually.mono self_mem_nhdsWithin fun m (hm : 0 < m) ↦
          ((continuous_kernelKTilde_rem a x hm).continuousOn.mul hφ).aestronglyMeasurable
            measurableSet_Icc) ?_ ((hφ.integrableOn_Icc.norm).const_mul B) ?_
      · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with m (hm : 0 < m) hm1
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (φ y)]
        exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hrem hm hm1.2.le hy))
          (norm_nonneg _)
      · filter_upwards [hfull] with y ⟨hy_ioo, hyx⟩
        have hnz : ((y : ℂ) - x) + ((0 : ℝ) : ℂ) * Complex.I ≠ 0 := by
          simpa using show ((y : ℂ) - x) ≠ 0 from by exact_mod_cast sub_ne_zero.mpr hyx
        have ht := ((tendsto_sqrtSPlus_div_sqrtS_oneCut ha hy_ioo).sub
          (tendsto_const_nhds (x := Complex.I⁻¹))).div
          (((tendsto_const_nhds (x := (y : ℂ))).sub (tendsto_const_nhds (x := (x : ℂ)))).add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).mul
                (tendsto_const_nhds (x := Complex.I)))) hnz
        rw [sub_self, zero_div] at ht
        simpa [rem] using ((Complex.continuous_re.continuousAt.tendsto.comp ht).mul_const (φ y))
    simpa only [integral_zero] using hrem0
  have hcomb := ((tendsto_integral_poissonKernel_nhdsGT ha hx hφ).const_mul (-(β2 / β))).add
    (hrem_tend.const_mul (β2 / (Real.pi * β)))
  rw [mul_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
  have hP_int : IntegrableOn (fun y : ℝ ↦ (m / (Real.pi * ((y - x) ^ 2 + m ^ 2))) * φ y)
      (Icc (-a) a) := ((continuous_poissonKernel x hm).continuousOn.mul hφ).integrableOn_Icc
  have hrem_int : IntegrableOn (rem m) (Icc (-a) a) :=
    ((continuous_kernelKTilde_rem a x hm).continuousOn.mul hφ).integrableOn_Icc
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hP_int.const_mul _) (hrem_int.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  dsimp [rem]; rw [kernelKTilde_split_re]; field_simp [Real.pi_ne_zero]

/-- Uniform `L¹` bound for `kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x ·`
on `[-a, a]` as `m → 0+` (`x ∈ (-a, a)`). -/
theorem integral_abs_kernelKTilde_bdd_nhdsGT {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a)
    (β β2 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝[>] 0,
      ∫ y in Icc (-a) a, |kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y| ≤ C := by
  obtain ⟨B, _, hrem⟩ := kernelKTilde_remainder_bound ha hx
  refine ⟨|β2 / (Real.pi * β)| * (Real.pi + 2 * a * B), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with m (hm : 0 < m) hm1
  have hP_cont : Continuous fun y : ℝ ↦ m / ((y - x) ^ 2 + m ^ 2) :=
    continuous_const.div ((continuous_sub_right x).pow 2 |>.add continuous_const)
      fun _ ↦ by positivity
  have hP_le : ∫ y in Icc (-a) a, m / ((y - x) ^ 2 + m ^ 2) ≤ Real.pi := by
    have heq : ∫ y in Icc (-a) a, m / ((y - x) ^ 2 + m ^ 2) =
        Real.pi * ∫ y in Icc (-a) a, m / (Real.pi * ((y - x) ^ 2 + m ^ 2)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by field_simp [Real.pi_ne_zero]
    rw [heq, integral_Icc_poissonKernel (by linarith) hm, mul_div_cancel₀ _ Real.pi_ne_zero]
    linarith [Real.arctan_lt_pi_div_two ((a - x) / m),
      Real.neg_pi_div_two_lt_arctan ((-a - x) / m)]
  calc ∫ y in Icc (-a) a, |kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y|
      ≤ ∫ y in Icc (-a) a, |β2 / (Real.pi * β)| * (m / ((y - x) ^ 2 + m ^ 2) + B) := by
        refine setIntegral_mono_on
          (continuous_kernelKTilde_oneCut a β β2 x hm).abs.continuousOn.integrableOn_Icc
          ((hP_cont.add continuous_const).const_mul _).continuousOn.integrableOn_Icc
          measurableSet_Icc fun y hy ↦ ?_
        rw [kernelKTilde_split_re, abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_
          ((Complex.abs_re_le_norm _).trans (hrem hm hm1.2.le hy)))) (abs_nonneg _)
        rw [abs_neg, abs_of_nonneg (by positivity)]
    _ = |β2 / (Real.pi * β)| * ((∫ y in Icc (-a) a, m / ((y - x) ^ 2 + m ^ 2)) + 2 * a * B) := by
        rw [integral_const_mul, integral_add hP_cont.continuousOn.integrableOn_Icc
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)), setIntegral_const,
          smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
    _ ≤ |β2 / (Real.pi * β)| * (Real.pi + 2 * a * B) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- Small-mass limit `m → 0+` of solutions to `eq:equation_for_phi`: if `φ_m → φ₀` uniformly on
`[-a, a]` and `φ₀` is continuous on `[-a, a]`, then `(1 + β₂ / β) * φ₀ x = p x` on `(-a, a)`. -/
theorem oneCut_phi_eq_of_tendstoUniformlyOn_nhdsGT {a : ℝ} (ha : 0 < a) (β β2 : ℝ)
    {p φ₀ : ℝ → ℝ} (hφ₀ : ContinuousOn φ₀ (Icc (-a) a)) {φ : ℝ → ℝ → ℝ}
    (hunif : TendstoUniformlyOn φ φ₀ (𝓝[>] 0) (Icc (-a) a))
    (hsol : ∀ᶠ m in 𝓝[>] 0, IntegrableOn (φ m) (Icc (-a) a) ∧ ∀ x ∈ Ioo (-a) a,
      φ m x = p x + ∫ y in Icc (-a) a,
        kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * φ m y) :
    ∀ x ∈ Ioo (-a) a, (1 + β2 / β) * φ₀ x = p x := by
  intro x hx
  have hφm_x := hunif.tendsto_at (Ioo_subset_Icc_self hx)
  obtain ⟨C, _, hCbdd⟩ := integral_abs_kernelKTilde_bdd_nhdsGT ha hx β β2
  have hdiff_tend : Tendsto (fun m ↦ ∫ y in Icc (-a) a,
      kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * (φ m y - φ₀ y))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [self_mem_nhdsWithin, hCbdd, hsol,
      (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (C + 1)) (by positivity)]
      with m (hm : 0 < m) hCm ⟨hφint, _⟩ hclose
    let K : ℝ → ℝ := fun y ↦ kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y
    have hKc := continuous_kernelKTilde_oneCut a β β2 x hm
    have hprod_int := integrableOn_kernelKTilde_mul a β β2 x hm (hφint.sub hφ₀.integrableOn_Icc)
    rw [dist_zero_right, Real.norm_eq_abs]
    calc |∫ y in Icc (-a) a, K y * (φ m y - φ₀ y)|
        ≤ ∫ y in Icc (-a) a, |K y| * (ε / (C + 1)) :=
          abs_integral_le_integral_abs.trans (setIntegral_mono_on hprod_int.norm
            (hKc.abs.continuousOn.integrableOn_Icc.mul_const _) measurableSet_Icc fun y hy ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (by rw [← Real.dist_eq, dist_comm]; exact (hclose y hy).le) (abs_nonneg _))
      _ = (∫ y in Icc (-a) a, |K y|) * (ε / (C + 1)) := integral_mul_const _ _
      _ < ε := (mul_le_mul_of_nonneg_right hCm (by positivity)).trans_lt
          (by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith)
  have hKφm : Tendsto (fun m ↦ ∫ y in Icc (-a) a,
      kernelKTilde (sqrtSOneCut a) (sqrtSPlusOneCut a) β β2 m x y * φ m y)
      (𝓝[>] 0) (𝓝 (-(β2 / β) * φ₀ x)) := by
    have hsum := hdiff_tend.add (tendsto_integral_kernelKTilde_nhdsGT ha hx β β2 hφ₀)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsol] with m (hm : 0 < m) ⟨hφint, _⟩
    have hdiff_int : IntegrableOn (fun y ↦ φ m y - φ₀ y) (Icc (-a) a) :=
      hφint.sub hφ₀.integrableOn_Icc
    rw [← integral_add (integrableOn_kernelKTilde_mul a β β2 x hm hdiff_int)
      (integrableOn_kernelKTilde_mul a β β2 x hm hφ₀.integrableOn_Icc)]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by ring
  have heq : φ₀ x = p x + -(β2 / β) * φ₀ x :=
    tendsto_nhds_unique hφm_x (((tendsto_const_nhds (x := p x)).add hKφm).congr'
      (hsol.mono fun m hm ↦ (hm.2 x hx).symm))
  linarith

end RescaledFredholm

/-! ## Section 2: Mass Transformation `eq:mass_transformation`, Sign Counterexample,
  and Pushforward -/

section MassTransformation

/-- Exact mass transformation mapping `ρ_D` (`m = 0`) to `ρ_{D_m}` (`eq:mass_transformation`,
using `|λ|` on `|λ| > m` so the density remains nonnegative for negative `λ`). -/
def rhoMassTransformed (ρ_D : ℝ → ℝ) (m lam : ℝ) : ℝ :=
  if |lam| ≤ m then 0
  else (|lam| / Real.sqrt (lam ^ 2 - m ^ 2)) * ρ_D (Real.sqrt (lam ^ 2 - m ^ 2))

theorem rhoMassTransformed_def : rhoMassTransformed = fun (ρ_D : ℝ → ℝ) (m lam : ℝ) ↦
    if |lam| ≤ m then 0
    else (|lam| / Real.sqrt (lam ^ 2 - m ^ 2)) * ρ_D (Real.sqrt (lam ^ 2 - m ^ 2)) := by rfl

@[simp] theorem rhoMassTransformed_apply (ρ_D : ℝ → ℝ) (m lam : ℝ) :
    rhoMassTransformed ρ_D m lam = if |lam| ≤ m then 0
      else (|lam| / Real.sqrt (lam ^ 2 - m ^ 2)) * ρ_D (Real.sqrt (lam ^ 2 - m ^ 2)) := by rfl

theorem rhoMassTransformed_neg (ρ_D : ℝ → ℝ) (m lam : ℝ) :
    rhoMassTransformed ρ_D m (-lam) = rhoMassTransformed ρ_D m lam := by
  simp only [rhoMassTransformed_apply, abs_neg, neg_sq]

theorem rhoMassTransformed_nonneg {ρ_D : ℝ → ℝ} (hρ : ∀ r, 0 ≤ ρ_D r) (m lam : ℝ) :
    0 ≤ rhoMassTransformed ρ_D m lam := by
  rw [rhoMassTransformed_apply]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hρ _)

/-- Literal source transcription of `eq:mass_transformation` (`main.tex:1171`), which uses signed
`λ` in the numerator instead of `|λ|`. -/
def rhoMassTransformedSourceLit (ρ_D : ℝ → ℝ) (m lam : ℝ) : ℝ :=
  if |lam| ≤ m then 0
  else (lam / Real.sqrt (lam ^ 2 - m ^ 2)) * ρ_D (Real.sqrt (lam ^ 2 - m ^ 2))

theorem rhoMassTransformedSourceLit_def :
    rhoMassTransformedSourceLit = fun (ρ_D : ℝ → ℝ) (m lam : ℝ) ↦ if |lam| ≤ m then 0
      else (lam / Real.sqrt (lam ^ 2 - m ^ 2)) * ρ_D (Real.sqrt (lam ^ 2 - m ^ 2)) := by rfl

@[simp] theorem rhoMassTransformedSourceLit_apply (ρ_D : ℝ → ℝ) (m lam : ℝ) :
    rhoMassTransformedSourceLit ρ_D m lam = if |lam| ≤ m then 0
      else (lam / Real.sqrt (lam ^ 2 - m ^ 2)) * ρ_D (Real.sqrt (lam ^ 2 - m ^ 2)) := by rfl

/-- Case-1 sign counterexample for `eq:mass_transformation` (`main.tex:1171`): for `0 ≤ m` and
`λ < -m` where `ρ_D(√(λ^2 - m^2)) > 0`, the literal formula with `λ` evaluates to a strictly
negative value. -/
theorem erratum_mass_transformation_signed_neg {ρ_D : ℝ → ℝ} {m lam : ℝ} (hm : 0 ≤ m)
    (hlam : lam < -m) (hρ : 0 < ρ_D (Real.sqrt (lam ^ 2 - m ^ 2))) :
    rhoMassTransformedSourceLit ρ_D m lam < 0 := by
  have hgt : ¬|lam| ≤ m := by rw [not_le, lt_abs]; exact Or.inr (by linarith)
  rw [rhoMassTransformedSourceLit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith)
    (Real.sqrt_pos.mpr (by nlinarith))) hρ

/-- Concrete negative-branch witness for `erratum_mass_transformation_signed_neg` at `m = 1`,
`λ = -2`, `ρ_D = 1`. -/
theorem erratum_mass_transformation_witness :
    rhoMassTransformedSourceLit (fun _ ↦ 1) 1 (-2) = -(2 / Real.sqrt 3) ∧
      rhoMassTransformedSourceLit (fun _ ↦ 1) 1 (-2) < 0 ∧
      rhoMassTransformed (fun _ ↦ 1) 1 (-2) = 2 / Real.sqrt 3 :=
  ⟨by simp [rhoMassTransformedSourceLit_apply]; norm_num [neg_div],
   erratum_mass_transformation_signed_neg zero_le_one (by norm_num) one_pos,
   by simp [rhoMassTransformed_apply]; norm_num⟩

private lemma massPushforward_images {m : ℝ} (hm : 0 ≤ m) :
    (fun r : ℝ ↦ Real.sqrt (m ^ 2 + r ^ 2)) '' Ioi 0 = Ioi m ∧
      (fun r : ℝ ↦ -Real.sqrt (m ^ 2 + r ^ 2)) '' Ioi 0 = Iio (-m) := by
  constructor <;> ext lam <;> constructor
  · rintro ⟨r, hr : 0 < r, rfl⟩
    change m < Real.sqrt (m ^ 2 + r ^ 2); conv_lhs => rw [← Real.sqrt_sq hm]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  · intro (hlam : m < lam)
    refine ⟨Real.sqrt (lam ^ 2 - m ^ 2), Real.sqrt_pos.mpr (by nlinarith), ?_⟩
    dsimp only; rw [Real.sq_sqrt (by nlinarith), show m ^ 2 + (lam ^ 2 - m ^ 2) = lam ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  · rintro ⟨r, hr : 0 < r, rfl⟩
    change -Real.sqrt (m ^ 2 + r ^ 2) < -m; rw [neg_lt_neg_iff]
    conv_lhs => rw [← Real.sqrt_sq hm]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  · intro (hlam : lam < -m)
    refine ⟨Real.sqrt (lam ^ 2 - m ^ 2), Real.sqrt_pos.mpr (by nlinarith), ?_⟩
    dsimp only; rw [Real.sq_sqrt (by nlinarith), show m ^ 2 + (lam ^ 2 - m ^ 2) = lam ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_neg (by linarith), neg_neg]

private lemma massPushforward_deriv {m r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (m ^ 2 + t ^ 2)) (r / Real.sqrt (m ^ 2 + r ^ 2)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ m ^ 2 + t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (m ^ 2)
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']

private lemma massPushforward_integrand (ρ_D : ℝ → ℝ) {m : ℝ} (hm : 0 ≤ m) (f : ℝ → ℝ)
    {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    |r / Real.sqrt (m ^ 2 + r ^ 2)| •
        (f ((Real.sqrt (m ^ 2 + r ^ 2)) ^ 2) *
          rhoMassTransformed ρ_D m (Real.sqrt (m ^ 2 + r ^ 2))) =
      f (m ^ 2 + r ^ 2) * ρ_D r := by
  have hrp : 0 < r := hr
  have hs : 0 < Real.sqrt (m ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hgt : ¬|Real.sqrt (m ^ 2 + r ^ 2)| ≤ m := by
    rw [not_le, abs_of_pos hs]; conv_lhs => rw [← Real.sqrt_sq hm]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  rw [smul_eq_mul, abs_of_pos (div_pos hrp hs), rhoMassTransformed_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hgt, abs_of_pos hs, Real.sq_sqrt (by positivity),
    show m ^ 2 + r ^ 2 - m ^ 2 = r ^ 2 by ring, Real.sqrt_sq hrp.le]
  field_simp [hrp.ne', hs.ne']

private lemma Icc_neg_compl (m : ℝ) : (Icc (-m) m)ᶜ = Iio (-m) ∪ Ioi m := by
  ext lam; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
  exact ⟨fun hn ↦ by by_contra hno; push Not at hno; exact hn ⟨hno.1, hno.2⟩,
    fun h ⟨a, b⟩ ↦ by rcases h with h1 | h2 <;> linarith⟩

private lemma compl_singleton_zero : ({0} : Set ℝ)ᶜ = Iio 0 ∪ Ioi 0 := by
  ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi,
    ne_iff_lt_or_gt]

private lemma disjoint_Iio_Ioi_of_le {a b : ℝ} (h : a ≤ b) : Disjoint (Iio a) (Ioi b) :=
  Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]

private lemma Ioi_injOn_sqrt_add (m : ℝ) :
    InjOn (fun r : ℝ ↦ Real.sqrt (m ^ 2 + r ^ 2)) (Ioi 0) := fun _ hr₁ _ hr₂ heq ↦ by
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  nlinarith [show (0 : ℝ) < _ from hr₁, show (0 : ℝ) < _ from hr₂]

private lemma integrable_iff_ioi_of_even {h : ℝ → ℝ} (heven : ∀ r, h (-r) = h r) :
    Integrable h volume ↔ IntegrableOn h (Ioi 0) := by
  have hzero : IntegrableOn h ({0} : Set ℝ) := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
    exact integrable_zero_measure
  have hneg : IntegrableOn h (Iio 0) ↔ IntegrableOn h (Ioi 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, heven, neg_preimage, neg_Iio, neg_zero]
  rw [← integrableOn_univ, ← Set.compl_union_self ({0} : Set ℝ), integrableOn_union,
    iff_true_intro hzero, and_true, compl_singleton_zero, integrableOn_union, hneg, and_self]

private lemma massPushforward_deriv_neg {m r : ℝ} (hr : 0 < r) :
    HasDerivWithinAt (fun t : ℝ ↦ -Real.sqrt (m ^ 2 + t ^ 2))
      (-(r / Real.sqrt (m ^ 2 + r ^ 2))) (Ioi 0) r :=
  ((massPushforward_deriv hr).neg :
    HasDerivAt (fun t ↦ -Real.sqrt (m ^ 2 + t ^ 2)) _ r).hasDerivWithinAt

private lemma Ioi_injOn_neg_sqrt_add (m : ℝ) :
    InjOn (fun r : ℝ ↦ -Real.sqrt (m ^ 2 + r ^ 2)) (Ioi 0) :=
  fun _ hr₁ _ hr₂ h ↦ Ioi_injOn_sqrt_add m hr₁ hr₂ (neg_inj.mp h)

/-- Integrability equivalence under the mass pushforward `λ = ±√(m^2 + r^2)`. -/
theorem integrable_mul_rhoMassTransformed_iff {m : ℝ} (hm : 0 ≤ m) {ρ_D : ℝ → ℝ}
    (heven : ∀ r, ρ_D (-r) = ρ_D r) (f : ℝ → ℝ) :
    Integrable (fun lam ↦ f (lam ^ 2) * rhoMassTransformed ρ_D m lam) volume ↔
      Integrable (fun r ↦ f (m ^ 2 + r ^ 2) * ρ_D r) volume := by
  let g : ℝ → ℝ := fun lam ↦ f (lam ^ 2) * rhoMassTransformed ρ_D m lam
  let h : ℝ → ℝ := fun r ↦ f (m ^ 2 + r ^ 2) * ρ_D r
  have hg_icc : IntegrableOn g (Icc (-m) m) := integrableOn_zero.congr_fun
    (fun lam hlam ↦ by simp [g, rhoMassTransformed_apply, abs_le.mpr hlam]) measurableSet_Icc
  have hp : IntegrableOn g (Ioi m) ↔ IntegrableOn h (Ioi 0) := by
    rw [← (massPushforward_images hm).1, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (fun r hr ↦ (massPushforward_deriv hr).hasDerivWithinAt)
      (Ioi_injOn_sqrt_add m)]
    exact integrableOn_congr_fun
      (fun r hr ↦ massPushforward_integrand ρ_D hm f hr) measurableSet_Ioi
  have hn : IntegrableOn g (Iio (-m)) ↔ IntegrableOn h (Ioi 0) := by
    rw [← (massPushforward_images hm).2, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (fun _ hr ↦ massPushforward_deriv_neg hr) (Ioi_injOn_neg_sqrt_add m)]
    refine integrableOn_congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    dsimp only [g, h]; rw [abs_neg, neg_sq, rhoMassTransformed_neg]
    exact massPushforward_integrand ρ_D hm f hr
  rw [← integrableOn_univ, ← Set.compl_union_self (Icc (-m) m), integrableOn_union,
    iff_true_intro hg_icc, and_true, Icc_neg_compl m, integrableOn_union, hp, hn, and_self,
    ← integrable_iff_ioi_of_even fun r ↦ by dsimp [h]; rw [neg_sq, heven]]

/-- Exact pushforward integral identity (`0 ≤ m`, even `ρ_D`):
`∫ λ, f(λ^2) ρ_{D_m}(λ) dλ = ∫ r, f(m^2 + r^2) ρ_D(r) dr`. -/
theorem integral_mul_rhoMassTransformed_eq {m : ℝ} (hm : 0 ≤ m) {ρ_D : ℝ → ℝ}
    (heven : ∀ r, ρ_D (-r) = ρ_D r) (f : ℝ → ℝ) :
    ∫ lam, f (lam ^ 2) * rhoMassTransformed ρ_D m lam = ∫ r, f (m ^ 2 + r ^ 2) * ρ_D r := by
  let g : ℝ → ℝ := fun lam ↦ f (lam ^ 2) * rhoMassTransformed ρ_D m lam
  let h : ℝ → ℝ := fun r ↦ f (m ^ 2 + r ^ 2) * ρ_D r
  by_cases hint : Integrable h volume
  · have hg_int : Integrable g volume :=
      (integrable_mul_rhoMassTransformed_iff hm heven f).mpr hint
    have hg_icc_0 : ∫ lam in Icc (-m) m, g lam = 0 := setIntegral_eq_zero_of_forall_eq_zero
      fun lam hlam ↦ by simp [g, rhoMassTransformed_apply, abs_le.mpr hlam]
    have hIpos : ∫ lam in Ioi m, g lam = ∫ r in Ioi 0, h r := by
      rw [← (massPushforward_images hm).1, integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi (fun r hr ↦ (massPushforward_deriv hr).hasDerivWithinAt)
        (Ioi_injOn_sqrt_add m)]
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦
        massPushforward_integrand ρ_D hm f hr
    have hIneg : ∫ lam in Iio (-m), g lam = ∫ r in Ioi 0, h r := by
      rw [← (massPushforward_images hm).2, integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi (fun _ hr ↦ massPushforward_deriv_neg hr) (Ioi_injOn_neg_sqrt_add m)]
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        dsimp only [g, h]; rw [abs_neg, neg_sq, rhoMassTransformed_neg]
        exact massPushforward_integrand ρ_D hm f hr
    have hneg_r : ∫ r in Iio 0, h r = ∫ r in Ioi 0, h r := by
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding]
      simp only [neg_preimage, neg_Iio, neg_zero]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp [h]; rw [neg_sq, heven]
    have hsplit_g : ∫ lam, g lam = (∫ lam in Iio (-m), g lam) + ∫ lam in Ioi m, g lam := by
      rw [← setIntegral_univ, ← Set.compl_union_self (Icc (-m) m), setIntegral_union
        disjoint_compl_left measurableSet_Icc hg_int.integrableOn hg_int.integrableOn, hg_icc_0,
        add_zero, Icc_neg_compl m, setIntegral_union (disjoint_Iio_Ioi_of_le (by linarith))
          measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
    have hsplit_h : ∫ r, h r = (∫ r in Iio 0, h r) + ∫ r in Ioi 0, h r := by
      rw [← setIntegral_univ, ← Set.compl_union_self ({0} : Set ℝ), setIntegral_union
        disjoint_compl_left (measurableSet_singleton 0) hint.integrableOn hint.integrableOn,
        show ∫ r in ({0} : Set ℝ), h r = 0 by simp, add_zero, compl_singleton_zero,
        setIntegral_union (disjoint_Iio_Ioi_of_le le_rfl) measurableSet_Ioi
          hint.integrableOn hint.integrableOn]
    rw [hsplit_g, hIneg, hIpos, hsplit_h, hneg_r]
  · rw [integral_undef fun h ↦ hint ((integrable_mul_rhoMassTransformed_iff hm heven f).mp h),
      integral_undef hint]

/-- Symmetrized pushforward measure `(1 / 2) * (μ.map (√(m^2 + r^2)) + μ.map (-√(m^2 + r^2)))`
describing the massive Dirac spectral distribution from the massless eigenvalue distribution. -/
def massPushforwardMeasure (m : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (μ.map (fun r ↦ Real.sqrt (m ^ 2 + r ^ 2)) +
    μ.map (fun r ↦ -Real.sqrt (m ^ 2 + r ^ 2)))

theorem massPushforwardMeasure_def : massPushforwardMeasure = fun (m : ℝ) (μ : Measure ℝ) ↦
    (1 / 2 : ℝ≥0∞) • (μ.map (fun r ↦ Real.sqrt (m ^ 2 + r ^ 2)) +
      μ.map (fun r ↦ -Real.sqrt (m ^ 2 + r ^ 2))) := by rfl

@[simp] theorem massPushforwardMeasure_apply (m : ℝ) (μ : Measure ℝ) :
    massPushforwardMeasure m μ = (1 / 2 : ℝ≥0∞) •
      (μ.map (fun r ↦ Real.sqrt (m ^ 2 + r ^ 2)) +
        μ.map (fun r ↦ -Real.sqrt (m ^ 2 + r ^ 2))) := by rfl

private lemma measurable_sqrt_add_sq (m : ℝ) :
    Measurable (fun r : ℝ ↦ Real.sqrt (m ^ 2 + r ^ 2)) :=
  (continuous_const.add (continuous_pow 2)).sqrt.measurable

scoped instance isProbabilityMeasure_massPushforwardMeasure (m : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (massPushforwardMeasure m μ) := by
  refine ⟨?_⟩
  have hm1 := measurable_sqrt_add_sq m
  have hm2 : Measurable (fun r : ℝ ↦ -Real.sqrt (m ^ 2 + r ^ 2)) := hm1.neg
  rw [massPushforwardMeasure_apply, smul_apply, add_apply,
    Measure.map_apply hm1 MeasurableSet.univ, Measure.map_apply hm2 MeasurableSet.univ,
    Set.preimage_univ, Set.preimage_univ, measure_univ, smul_eq_mul, ← two_mul, mul_one,
    one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem massPushforwardMeasure_symm (m : ℝ) (μ : Measure ℝ) :
    (massPushforwardMeasure m μ).map Neg.neg = massPushforwardMeasure m μ := by
  have hm1 := measurable_sqrt_add_sq m
  have hm2 : Measurable (fun r : ℝ ↦ -Real.sqrt (m ^ 2 + r ^ 2)) := hm1.neg
  rw [massPushforwardMeasure_apply, Measure.map_smul _ continuous_neg.aemeasurable,
    Measure.map_add _ _ continuous_neg.measurable, Measure.map_map continuous_neg.measurable hm1,
    Measure.map_map continuous_neg.measurable hm2,
    show (Neg.neg ∘ fun r : ℝ ↦ Real.sqrt (m ^ 2 + r ^ 2)) = fun r ↦ -Real.sqrt (m ^ 2 + r ^ 2)
      from rfl,
    show (Neg.neg ∘ fun r : ℝ ↦ -Real.sqrt (m ^ 2 + r ^ 2)) = fun r ↦ Real.sqrt (m ^ 2 + r ^ 2)
      from funext fun r ↦ neg_neg _, add_comm]

theorem integral_massPushforwardMeasure_sq (m : ℝ) (μ : Measure ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ lam, f (lam ^ 2) ∂(massPushforwardMeasure m μ) = ∫ r, f (m ^ 2 + r ^ 2) ∂μ := by
  have hm1 := measurable_sqrt_add_sq m
  have hm2 : Measurable (fun r : ℝ ↦ -Real.sqrt (m ^ 2 + r ^ 2)) := hm1.neg
  have hgf : Measurable (fun lam : ℝ ↦ f (lam ^ 2)) := hf.comp (measurable_id.pow_const 2)
  have hev1 : ∀ r : ℝ, f ((Real.sqrt (m ^ 2 + r ^ 2)) ^ 2) = f (m ^ 2 + r ^ 2) := fun r ↦ by
    rw [Real.sq_sqrt (by positivity)]
  have hev : ∀ r : ℝ, f ((-Real.sqrt (m ^ 2 + r ^ 2)) ^ 2) = f (m ^ 2 + r ^ 2) := fun r ↦ by
    rw [neg_sq, hev1]
  let μ₁ := μ.map (fun r ↦ Real.sqrt (m ^ 2 + r ^ 2))
  let μ₂ := μ.map (fun r ↦ -Real.sqrt (m ^ 2 + r ^ 2))
  have hint1 : Integrable (fun lam ↦ f (lam ^ 2)) μ₁ ↔ Integrable (fun r ↦ f (m ^ 2 + r ^ 2)) μ :=
    (integrable_map_measure hgf.aestronglyMeasurable hm1.aemeasurable).trans
      (integrable_congr (Eventually.of_forall hev1))
  have hint2 : Integrable (fun lam ↦ f (lam ^ 2)) μ₂ ↔ Integrable (fun r ↦ f (m ^ 2 + r ^ 2)) μ :=
    (integrable_map_measure hgf.aestronglyMeasurable hm2.aemeasurable).trans
      (integrable_congr (Eventually.of_forall hev))
  by_cases hint : Integrable (fun r ↦ f (m ^ 2 + r ^ 2)) μ
  · rw [massPushforwardMeasure_apply, integral_smul_measure,
      integral_add_measure (hint1.mpr hint) (hint2.mpr hint),
      integral_map hm1.aemeasurable hgf.aestronglyMeasurable,
      integral_map hm2.aemeasurable hgf.aestronglyMeasurable,
      integral_congr_ae (Eventually.of_forall hev1), integral_congr_ae (Eventually.of_forall hev)]
    norm_num [ENNReal.toReal_div]; ring
  · have hn1 : ¬Integrable (fun lam ↦ f (lam ^ 2)) (μ₁ + μ₂) := fun h ↦
      hint (hint1.mp (h.mono_measure (Measure.le_add_right le_rfl)))
    have hn2 : ¬Integrable (fun lam ↦ f (lam ^ 2)) (massPushforwardMeasure m μ) := by
      rw [massPushforwardMeasure_apply]
      exact fun h ↦ hn1 ((integrable_smul_measure (by norm_num) (by norm_num)).mp h)
    rw [integral_undef hn2, integral_undef hint]

end MassTransformation

/-! ## Section 3: Anomalous Fermion Force Peak (`main.tex:1199`) -/

section FermionForcePeak

/-- Fermionic two-eigenvalue repulsion force kernel `2 r / (m^2 + r^2) = d/dr log(m^2 + r^2)`. -/
def fermionForceKernel (m r : ℝ) : ℝ := 2 * r / (m ^ 2 + r ^ 2)

theorem fermionForceKernel_def :
    fermionForceKernel = fun m r : ℝ ↦ 2 * r / (m ^ 2 + r ^ 2) := by rfl

@[simp] theorem fermionForceKernel_apply (m r : ℝ) :
    fermionForceKernel m r = 2 * r / (m ^ 2 + r ^ 2) := by rfl

theorem hasDerivAt_log_sq_add_mass {m : ℝ} (hm : m ≠ 0) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (m ^ 2 + x ^ 2)) (fermionForceKernel m r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ m ^ 2 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (m ^ 2)
  exact (h1.log (by positivity)).congr_deriv (by simp [fermionForceKernel_apply])

/-- Global maximum of `fermionForceKernel m r` on `0 ≤ r` at `r = m` (`main.tex:1199`). -/
theorem fermionForceKernel_le_at_mass {m r : ℝ} (hm : 0 < m) (_hr : 0 ≤ r) :
    fermionForceKernel m r ≤ fermionForceKernel m m := by
  rw [fermionForceKernel_apply, fermionForceKernel_apply, ← sub_nonneg,
    show 2 * m / (m ^ 2 + m ^ 2) - 2 * r / (m ^ 2 + r ^ 2) =
      (r - m) ^ 2 / (m * (m ^ 2 + r ^ 2)) by
      have hden : m ^ 2 + r ^ 2 ≠ 0 := by positivity
      field_simp [hm.ne', hden]; ring]
  positivity

theorem fermionForceKernel_eq_at_mass_iff {m r : ℝ} (hm : 0 < m) (_hr : 0 ≤ r) :
    fermionForceKernel m r = fermionForceKernel m m ↔ r = m := by
  rw [fermionForceKernel_apply, fermionForceKernel_apply, ← sub_eq_zero,
    show 2 * r / (m ^ 2 + r ^ 2) - 2 * m / (m ^ 2 + m ^ 2) =
      -((r - m) ^ 2 / (m * (m ^ 2 + r ^ 2))) by
      have hden : m ^ 2 + r ^ 2 ≠ 0 := by positivity
      field_simp [hm.ne', hden]; ring,
    neg_eq_zero, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
  exact or_iff_left (mul_pos hm (by positivity)).ne'

end FermionForcePeak

/-! ## Section 4: Mass Shift of Spectral Dimension and Spectral Variance -/

section SpectralEstimatorShift

/-- Dirac heat kernel `k_{D^2}(t) = ∫ exp(-t x^2) ρ(x) dx` associated to a density `ρ`. -/
def diracHeatKernelOfDensity (ρ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, Real.exp (-(t * x ^ 2)) * ρ x

theorem diracHeatKernelOfDensity_def : diracHeatKernelOfDensity =
    fun (ρ : ℝ → ℝ) (t : ℝ) ↦ ∫ x, Real.exp (-(t * x ^ 2)) * ρ x := by rfl

@[simp] theorem diracHeatKernelOfDensity_apply (ρ : ℝ → ℝ) (t : ℝ) :
    diracHeatKernelOfDensity ρ t = ∫ x, Real.exp (-(t * x ^ 2)) * ρ x := by rfl

/-- Exact exponential mass shift `k_{D_m^2}(t) = exp(-t m^2) k_{D^2}(t)`. -/
theorem diracHeatKernelOfDensity_rhoMassTransformed {m : ℝ} (hm : 0 ≤ m) {ρ_D : ℝ → ℝ}
    (heven : ∀ r, ρ_D (-r) = ρ_D r) (t : ℝ) :
    diracHeatKernelOfDensity (rhoMassTransformed ρ_D m) t =
      Real.exp (-(t * m ^ 2)) * diracHeatKernelOfDensity ρ_D t := by
  rw [diracHeatKernelOfDensity_apply, diracHeatKernelOfDensity_apply,
    integral_mul_rhoMassTransformed_eq hm heven (fun u ↦ Real.exp (-(t * u))),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [show -(t * (m ^ 2 + r ^ 2)) = -(t * m ^ 2) + -(t * r ^ 2) by ring, Real.exp_add]; ring

private theorem rhoMassTransformed_exp_moments {m : ℝ} (hm : 0 ≤ m) {ρ_D : ℝ → ℝ}
    (heven : ∀ r, ρ_D (-r) = ρ_D r) {t : ℝ}
    (h0 : Integrable (fun r ↦ Real.exp (-(t * r ^ 2)) * ρ_D r))
    (h2 : Integrable (fun r ↦ r ^ 2 * Real.exp (-(t * r ^ 2)) * ρ_D r)) :
    (∫ lam, Real.exp (-(t * lam ^ 2)) * rhoMassTransformed ρ_D m lam =
        Real.exp (-(t * m ^ 2)) * ∫ r, Real.exp (-(t * r ^ 2)) * ρ_D r) ∧
      (∫ lam, lam ^ 2 * Real.exp (-(t * lam ^ 2)) * rhoMassTransformed ρ_D m lam =
        Real.exp (-(t * m ^ 2)) * (m ^ 2 * (∫ r, Real.exp (-(t * r ^ 2)) * ρ_D r) +
          ∫ r, r ^ 2 * Real.exp (-(t * r ^ 2)) * ρ_D r)) := by
  refine ⟨diracHeatKernelOfDensity_rhoMassTransformed hm heven t, ?_⟩
  have hre : (fun r ↦ (m ^ 2 + r ^ 2) * Real.exp (-(t * (m ^ 2 + r ^ 2))) * ρ_D r) =
      fun r ↦ (Real.exp (-(t * m ^ 2)) * m ^ 2) * (Real.exp (-(t * r ^ 2)) * ρ_D r) +
        Real.exp (-(t * m ^ 2)) * (r ^ 2 * Real.exp (-(t * r ^ 2)) * ρ_D r) := by
    ext r; rw [show -(t * (m ^ 2 + r ^ 2)) = -(t * m ^ 2) + -(t * r ^ 2) by ring, Real.exp_add]
    ring
  rw [show (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-(t * lam ^ 2)) * rhoMassTransformed ρ_D m lam) =
      fun lam : ℝ ↦ (lam ^ 2 * Real.exp (-(t * lam ^ 2))) * rhoMassTransformed ρ_D m lam from
        funext fun _ ↦ by ring,
    integral_mul_rhoMassTransformed_eq hm heven (fun u ↦ u * Real.exp (-(t * u))), hre,
    integral_add (h0.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- Mass shift of the spectral dimension (`main.tex:1215–1217`):
`d^m_s(t) = 2 t m^2 + d^0_s(t)`. -/
theorem densitySpectralDim_rhoMassTransformed {m : ℝ} (hm : 0 ≤ m) {ρ_D : ℝ → ℝ}
    (heven : ∀ r, ρ_D (-r) = ρ_D r) {t : ℝ}
    (h0 : Integrable (fun r ↦ Real.exp (-(t * r ^ 2)) * ρ_D r))
    (h2 : Integrable (fun r ↦ r ^ 2 * Real.exp (-(t * r ^ 2)) * ρ_D r))
    (hne : ∫ r, Real.exp (-(t * r ^ 2)) * ρ_D r ≠ 0) :
    densitySpectralDim (rhoMassTransformed ρ_D m) t =
      2 * t * m ^ 2 + densitySpectralDim ρ_D t := by
  obtain ⟨hI0, hI2⟩ := rhoMassTransformed_exp_moments hm heven h0 h2
  let e := Real.exp (-(t * m ^ 2))
  let I0 := ∫ r, Real.exp (-(t * r ^ 2)) * ρ_D r
  let I2 := ∫ r, r ^ 2 * Real.exp (-(t * r ^ 2)) * ρ_D r
  rw [densitySpectralDim_apply, densitySpectralDim_apply, hI0, hI2]
  change 2 * ((t * (e * (m ^ 2 * I0 + I2))) / (e * I0)) = 2 * t * m ^ 2 + 2 * ((t * I2) / I0)
  rw [show t * (e * (m ^ 2 * I0 + I2)) = e * (t * m ^ 2 * I0 + t * I2) by ring,
    mul_div_mul_left _ _ (Real.exp_ne_zero _), add_div, mul_div_cancel_right₀ _ hne]; ring

/-- Mass invariance of the spectral variance (`main.tex:1220–1223`): `v^m_s(t) = v^0_s(t)`. -/
theorem densitySpectralVar_rhoMassTransformed {m : ℝ} (hm : 0 ≤ m) {ρ_D : ℝ → ℝ}
    (heven : ∀ r, ρ_D (-r) = ρ_D r) {t : ℝ}
    (h0 : Integrable (fun r ↦ Real.exp (-(t * r ^ 2)) * ρ_D r))
    (h2 : Integrable (fun r ↦ r ^ 2 * Real.exp (-(t * r ^ 2)) * ρ_D r))
    (h4 : Integrable (fun r ↦ r ^ 4 * Real.exp (-(t * r ^ 2)) * ρ_D r))
    (hne : ∫ r, Real.exp (-(t * r ^ 2)) * ρ_D r ≠ 0) :
    densitySpectralVar (rhoMassTransformed ρ_D m) t = densitySpectralVar ρ_D t := by
  obtain ⟨hI0, hI2⟩ := rhoMassTransformed_exp_moments hm heven h0 h2
  let e := Real.exp (-(t * m ^ 2))
  let I0 := ∫ r, Real.exp (-(t * r ^ 2)) * ρ_D r
  let I2 := ∫ r, r ^ 2 * Real.exp (-(t * r ^ 2)) * ρ_D r
  let I4 := ∫ r, r ^ 4 * Real.exp (-(t * r ^ 2)) * ρ_D r
  have hre : (fun r ↦ (m ^ 2 + r ^ 2) ^ 2 * Real.exp (-(t * (m ^ 2 + r ^ 2))) * ρ_D r) =
      fun r ↦ ((e * m ^ 4) * (Real.exp (-(t * r ^ 2)) * ρ_D r) +
        (2 * e * m ^ 2) * (r ^ 2 * Real.exp (-(t * r ^ 2)) * ρ_D r)) +
        e * (r ^ 4 * Real.exp (-(t * r ^ 2)) * ρ_D r) := by
    ext r; dsimp only [e]
    rw [show -(t * (m ^ 2 + r ^ 2)) = -(t * m ^ 2) + -(t * r ^ 2) by ring, Real.exp_add]; ring
  have hI4 : ∫ lam, lam ^ 4 * Real.exp (-(t * lam ^ 2)) * rhoMassTransformed ρ_D m lam =
      e * (m ^ 4 * I0 + 2 * m ^ 2 * I2 + I4) := by
    have hi12 : Integrable (fun r ↦
        (e * m ^ 4) * (Real.exp (-(t * r ^ 2)) * ρ_D r) +
        (2 * e * m ^ 2) * (r ^ 2 * Real.exp (-(t * r ^ 2)) * ρ_D r)) :=
      (h0.const_mul _).add (h2.const_mul _)
    rw [show (fun lam : ℝ ↦
          lam ^ 4 * Real.exp (-(t * lam ^ 2)) * rhoMassTransformed ρ_D m lam) = fun lam ↦
          ((lam ^ 2) ^ 2 * Real.exp (-(t * lam ^ 2))) * rhoMassTransformed ρ_D m lam
          from funext fun _ ↦ by ring,
      integral_mul_rhoMassTransformed_eq hm heven (fun u ↦ u ^ 2 * Real.exp (-(t * u))), hre,
      integral_add hi12 (h4.const_mul _), integral_add (h0.const_mul _) (h2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp [I0, I2, I4]; ring
  have he : e ≠ 0 := Real.exp_ne_zero _
  rw [densitySpectralVar_apply, densitySpectralVar_apply, hI0, hI2, hI4]
  change 2 * ((t ^ 2 * (e * (m ^ 4 * I0 + 2 * m ^ 2 * I2 + I4))) / (e * I0) -
      ((t * (e * (m ^ 2 * I0 + I2))) / (e * I0)) ^ 2) =
    2 * ((t ^ 2 * I4) / I0 - ((t * I2) / I0) ^ 2)
  rw [show t ^ 2 * (e * (m ^ 4 * I0 + 2 * m ^ 2 * I2 + I4)) =
      e * (t ^ 2 * m ^ 4 * I0 + 2 * t ^ 2 * m ^ 2 * I2 + t ^ 2 * I4) by ring,
    mul_div_mul_left _ _ he, add_div, add_div, mul_div_cancel_right₀ _ hne, mul_div_assoc,
    show t * (e * (m ^ 2 * I0 + I2)) = e * (t * m ^ 2 * I0 + t * I2) by ring,
    mul_div_mul_left _ _ he, add_div, mul_div_cancel_right₀ _ hne]
  ring

private theorem hasDerivAt_integral_pow_mul_exp_neg {μ : Measure ℝ} {ρ : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hInt : Integrable (fun x ↦ Real.exp (-((t₀ / 4) * x ^ 2)) * ρ x) μ)
    (k : ℕ) :
    ∀ s ∈ Metric.ball t₀ (t₀ / 4),
      HasDerivAt (fun u ↦ ∫ x, x ^ (2 * k) * Real.exp (-(u * x ^ 2)) * ρ x ∂μ)
        (-(∫ x, x ^ (2 * (k + 1)) * Real.exp (-(s * x ^ 2)) * ρ x ∂μ)) s := by
  intro s hs
  let δ : ℝ := t₀ / 4
  have hδ : 0 < δ := by positivity
  have hs_ge : 3 * δ < s := by
    have := Metric.mem_ball.mp hs; rw [Real.dist_eq, abs_lt] at this; dsimp [δ]; linarith
  have hball_sub : ∀ u ∈ Metric.ball s δ, 2 * δ < u := fun u hu ↦ by
    have := Metric.mem_ball.mp hu; rw [Real.dist_eq, abs_lt] at this; linarith
  have hρ_meas : AEStronglyMeasurable ρ μ := by
    have heq : (fun x : ℝ ↦ Real.exp (δ * x ^ 2) * (Real.exp (-(δ * x ^ 2)) * ρ x)) = ρ := by
      ext x; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    exact heq ▸ (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (δ * x ^ 2)).aestronglyMeasurable.mul hInt.aestronglyMeasurable
  have hmeas_at : ∀ n : ℕ, ∀ u : ℝ,
      AEStronglyMeasurable (fun x ↦ x ^ (2 * n) * Real.exp (-(u * x ^ 2)) * ρ x) μ :=
    fun n u ↦ ((by fun_prop : Continuous fun x : ℝ ↦
      x ^ (2 * n) * Real.exp (-(u * x ^ 2))).aestronglyMeasurable).mul hρ_meas
  have hbound_at : ∀ n : ℕ, ∀ u : ℝ, 2 * δ ≤ u →
      ∀ x : ℝ, ‖x ^ (2 * n) * Real.exp (-(u * x ^ 2)) * ρ x‖ ≤
        ((n.factorial : ℝ) / δ ^ n) * ‖Real.exp (-(δ * x ^ 2)) * ρ x‖ := by
    intro n u hu x
    have hfac := Real.pow_div_factorial_le_exp (δ * x ^ 2) (by positivity) n
    have hle1 : x ^ (2 * n) * Real.exp (-(δ * x ^ 2)) ≤ (n.factorial : ℝ) / δ ^ n := by
      rw [le_div_iff₀ (pow_pos hδ n), Real.exp_neg, mul_right_comm, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      calc x ^ (2 * n) * δ ^ n = (δ * x ^ 2) ^ n := by rw [mul_pow, pow_mul]; ring
        _ ≤ (n.factorial : ℝ) * Real.exp (δ * x ^ 2) := by
          rw [mul_comm (n.factorial : ℝ)]
          exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hfac
    have hexp : Real.exp (-(u * x ^ 2)) =
        Real.exp (-((u - δ) * x ^ 2)) * Real.exp (-(δ * x ^ 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hexp_le : Real.exp (-((u - δ) * x ^ 2)) ≤ Real.exp (-(δ * x ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
    have hpow : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_nonneg hpow, hexp]
    calc x ^ (2 * n) * (Real.exp (-((u - δ) * x ^ 2)) * Real.exp (-(δ * x ^ 2))) * |ρ x|
        ≤ x ^ (2 * n) * (Real.exp (-(δ * x ^ 2)) * Real.exp (-(δ * x ^ 2))) * |ρ x| := by gcongr
      _ = (x ^ (2 * n) * Real.exp (-(δ * x ^ 2))) * (Real.exp (-(δ * x ^ 2)) * |ρ x|) := by ring
      _ ≤ ((n.factorial : ℝ) / δ ^ n) * (Real.exp (-(δ * x ^ 2)) * |ρ x|) := by gcongr
  have hint_at : ∀ n : ℕ, ∀ u : ℝ, 2 * δ ≤ u →
      Integrable (fun x ↦ x ^ (2 * n) * Real.exp (-(u * x ^ 2)) * ρ x) μ := fun n u hu ↦
    (hInt.norm.const_mul ((n.factorial : ℝ) / δ ^ n)).mono' (hmeas_at n u)
      (Eventually.of_forall (hbound_at n u hu))
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hδ)
    (Eventually.of_forall fun u ↦ hmeas_at k u) (hint_at k s (by linarith))
    (hmeas_at (k + 1) s).neg
    (Eventually.of_forall fun x u hu ↦ by
      rw [norm_neg]; exact hbound_at (k + 1) u (hball_sub u hu).le x)
    (hInt.norm.const_mul (((k + 1).factorial : ℝ) / δ ^ (k + 1)))
    (Eventually.of_forall fun x u _ ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ -(v * x ^ 2)) (-(x ^ 2)) u :=
        (((hasDerivAt_id u).mul_const (x ^ 2)).const_mul (-1)).congr_of_eventuallyEq
          (Eventually.of_forall fun v ↦ by dsimp only [id]; ring) |>.congr_deriv (by ring)
      refine (((h1.exp).const_mul (x ^ (2 * k))).mul_const (ρ x)).congr_deriv ?_
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring)).2
  simpa [integral_neg] using hderiv

/-- Log-derivative relation `d_s(t) = -2 t d/dt log k_{D^2}(t)` (`main.tex:1215–1217`). -/
theorem log_diracHeatKernelOfDensity_deriv_eq_spectralDim {ρ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hInt : Integrable (fun x ↦ Real.exp (-((t / 4) * x ^ 2)) * ρ x))
    (hne : diracHeatKernelOfDensity ρ t ≠ 0) :
    -2 * t * deriv (fun s ↦ Real.log (diracHeatKernelOfDensity ρ s)) t =
      densitySpectralDim ρ t := by
  have hd := hasDerivAt_integral_pow_mul_exp_neg ht hInt 0 t
    (Metric.mem_ball_self (by positivity))
  simp only [mul_zero, pow_zero, one_mul, zero_add, mul_one] at hd
  rw [diracHeatKernelOfDensity_def]; dsimp only
  rw [(hd.log (by simpa [diracHeatKernelOfDensity_apply] using hne)).deriv,
    densitySpectralDim_apply]
  ring

/-- Second log-derivative relation `v_s(t) = 2 t^2 d^2/dt^2 log k_{D^2}(t)` (`main.tex:1220`). -/
theorem log_diracHeatKernelOfDensity_secondDeriv_eq_spectralVar {ρ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hInt : Integrable (fun x ↦ Real.exp (-((t / 4) * x ^ 2)) * ρ x))
    (hne : diracHeatKernelOfDensity ρ t ≠ 0) :
    2 * t ^ 2 * deriv (deriv (fun s ↦ Real.log (diracHeatKernelOfDensity ρ s))) t =
      densitySpectralVar ρ t := by
  let K₀ : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (-(s * x ^ 2)) * ρ x
  let K₂ : ℝ → ℝ := fun s ↦ ∫ x, x ^ 2 * Real.exp (-(s * x ^ 2)) * ρ x
  let K₄ : ℝ → ℝ := fun s ↦ ∫ x, x ^ 4 * Real.exp (-(s * x ^ 2)) * ρ x
  have hd0 : ∀ s ∈ Metric.ball t (t / 4), HasDerivAt K₀ (-K₂ s) s := fun s hs ↦ by
    simpa [K₀, K₂] using hasDerivAt_integral_pow_mul_exp_neg ht hInt 0 s hs
  have hne0 : K₀ t ≠ 0 := by simpa [K₀, diracHeatKernelOfDensity_apply] using hne
  have hev_eq : deriv (fun s ↦ Real.log (K₀ s)) =ᶠ[𝓝 t] fun s ↦ -K₂ s / K₀ s := by
    filter_upwards [Metric.ball_mem_nhds t (by positivity : 0 < t / 4),
      (hd0 t (Metric.mem_ball_self (by positivity))).continuousAt.eventually_ne hne0]
      with s hs hsn
    exact ((hd0 s hs).log hsn).deriv
  have hd2 : HasDerivAt K₂ (-K₄ t) t := by
    simpa [K₂, K₄] using hasDerivAt_integral_pow_mul_exp_neg ht hInt 1 t
      (Metric.mem_ball_self (by positivity))
  have hd_ratio := hd2.neg.div (hd0 t (Metric.mem_ball_self (by positivity))) hne0
  rw [show diracHeatKernelOfDensity ρ = K₀ from funext fun s ↦ diracHeatKernelOfDensity_apply ρ s,
    hev_eq.deriv_eq, show (fun s ↦ -K₂ s / K₀ s) = (-K₂ / K₀) from rfl, hd_ratio.deriv,
    densitySpectralVar_apply]
  dsimp [K₀, K₂, K₄]; field_simp [hne0]

theorem integral_exp_neg_mul_sq_massPushforwardMeasure (m : ℝ) (μ : Measure ℝ) (t : ℝ) :
    ∫ lam, Real.exp (-(t * lam ^ 2)) ∂(massPushforwardMeasure m μ) =
      Real.exp (-(t * m ^ 2)) * ∫ r, Real.exp (-(t * r ^ 2)) ∂μ := by
  rw [integral_massPushforwardMeasure_sq m μ
    (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-(t * u))), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [show -(t * (m ^ 2 + r ^ 2)) = -(t * m ^ 2) + -(t * r ^ 2) by ring, Real.exp_add]

private lemma dirac_heatKernel_measure_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : ℝ}
    (hs : 0 ≤ s) :
    Integrable (fun r : ℝ ↦ Real.exp (-(s * r ^ 2))) μ ∧
      0 < ∫ r : ℝ, Real.exp (-(s * r ^ 2)) ∂μ := by
  have hint : Integrable (fun r : ℝ ↦ Real.exp (-(s * r ^ 2))) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun r : ℝ ↦
      Real.exp (-(s * r ^ 2))).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [sq_nonneg r])
  refine ⟨hint, (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦
    (Real.exp_pos _).le) hint).mpr ?_⟩
  rw [Function.support_eq_univ fun _ ↦ (Real.exp_pos _).ne', measure_univ]; exact zero_lt_one

private theorem deriv_log_massPushforward (m : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) :
    deriv (fun u ↦ Real.log (∫ lam, Real.exp (-(u * lam ^ 2)) ∂(massPushforwardMeasure m μ))) s =
      -(m ^ 2) + deriv (fun u ↦ Real.log (∫ r, Real.exp (-(u * r ^ 2)) ∂μ)) s := by
  let F : ℝ → ℝ := fun u ↦ ∫ r, Real.exp (-(u * r ^ 2)) ∂μ
  have hInt : Integrable (fun r ↦ Real.exp (-((s / 4) * r ^ 2)) * (1 : ℝ)) μ := by
    simpa using (dirac_heatKernel_measure_pos μ (by positivity : 0 ≤ s / 4)).1
  have hd0 : HasDerivAt F (-(∫ r, r ^ 2 * Real.exp (-(s * r ^ 2)) ∂μ)) s := by
    simpa [F] using hasDerivAt_integral_pow_mul_exp_neg hs hInt 0 s
      (Metric.mem_ball_self (by positivity))
  have hdiffF : DifferentiableAt ℝ (fun u ↦ Real.log (F u)) s :=
    (hd0.log (dirac_heatKernel_measure_pos μ hs.le).2.ne').differentiableAt
  have hev : (fun u ↦ Real.log (∫ lam, Real.exp (-(u * lam ^ 2)) ∂(massPushforwardMeasure m μ)))
      =ᶠ[𝓝 s] fun u ↦ -(u * m ^ 2) + Real.log (F u) := by
    filter_upwards [Metric.ball_mem_nhds s (by positivity : 0 < s / 2)] with u hu
    have hu0 : 0 ≤ u := by
      have := Metric.mem_ball.mp hu; rw [Real.dist_eq, abs_lt] at this; linarith
    dsimp [F]
    rw [integral_exp_neg_mul_sq_massPushforwardMeasure,
      Real.log_mul (Real.exp_ne_zero _) (dirac_heatKernel_measure_pos μ hu0).2.ne', Real.log_exp]
  have hd_lin : HasDerivAt (fun u : ℝ ↦ -(u * m ^ 2)) (-(m ^ 2)) s :=
    (((hasDerivAt_id s).mul_const (m ^ 2)).const_mul (-1)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp only [id]; ring) |>.congr_deriv (by ring)
  rw [hev.deriv_eq, show (fun u ↦ -(u * m ^ 2) + Real.log (F u)) =
      (fun u ↦ -(u * m ^ 2)) + (fun u ↦ Real.log (F u)) from rfl,
    (hd_lin.add hdiffF.hasDerivAt).deriv]

/-- Mass shift of the log-derivative spectral dimension on `massPushforwardMeasure`. -/
theorem log_diracHeatKernel_massPushforward_deriv_shift (m : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    -2 * t * deriv (fun s ↦
        Real.log (∫ lam, Real.exp (-(s * lam ^ 2)) ∂(massPushforwardMeasure m μ))) t =
      2 * t * m ^ 2 + -2 * t * deriv (fun s ↦ Real.log (∫ r, Real.exp (-(s * r ^ 2)) ∂μ)) t := by
  rw [deriv_log_massPushforward m μ ht]; ring

/-- Mass invariance of the second log-derivative spectral variance on `massPushforwardMeasure`. -/
theorem log_diracHeatKernel_massPushforward_secondDeriv_inv (m : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    2 * t ^ 2 * deriv (deriv (fun s ↦
        Real.log (∫ lam, Real.exp (-(s * lam ^ 2)) ∂(massPushforwardMeasure m μ)))) t =
      2 * t ^ 2 * deriv (deriv (fun s ↦ Real.log (∫ r, Real.exp (-(s * r ^ 2)) ∂μ))) t := by
  have hev : deriv (fun s ↦
      Real.log (∫ lam, Real.exp (-(s * lam ^ 2)) ∂(massPushforwardMeasure m μ))) =ᶠ[𝓝 t]
      fun s ↦ -(m ^ 2) + deriv (fun u ↦ Real.log (∫ r, Real.exp (-(u * r ^ 2)) ∂μ)) s :=
    Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ deriv_log_massPushforward m μ hs
  rw [hev.deriv_eq, deriv_const_add]

private lemma measurable_sub_prod : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) :=
  (continuous_fst.sub continuous_snd).measurable

private lemma diffMeasure_heatKernel_eq (μ : Measure ℝ) :
    (fun s ↦ Real.log (∫ r, Real.exp (-(s * r ^ 2))
        ∂((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)))) =
      fun s ↦ Real.log (measureHeatKernelDSq μ s) := funext fun s ↦ by
  rw [integral_map measurable_sub_prod.aemeasurable
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-(s * r ^ 2))).aestronglyMeasurable,
    measureHeatKernelDSq_apply]

/-- Massive Dirac heat kernel from a Hermitian eigenvalue measure `μ`:
`k_{D_m^2}(t) = exp(-t m^2) k_{D^2}(t)`. -/
theorem massTransformed_heatKernelDSq_eq (m : ℝ) (μ : Measure ℝ) (t : ℝ) :
    ∫ lam, Real.exp (-(t * lam ^ 2))
        ∂(massPushforwardMeasure m ((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2))) =
      Real.exp (-(t * m ^ 2)) * measureHeatKernelDSq μ t := by
  rw [integral_exp_neg_mul_sq_massPushforwardMeasure,
    integral_map measurable_sub_prod.aemeasurable
      (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-(t * r ^ 2))).aestronglyMeasurable,
    measureHeatKernelDSq_apply]

theorem massTransformed_heatKernelSpectralDimension_eq (m : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    -2 * t * deriv (fun s ↦ Real.log (∫ lam, Real.exp (-(s * lam ^ 2))
        ∂(massPushforwardMeasure m ((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2))))) t =
      2 * t * m ^ 2 + heatKernelSpectralDimension μ t := by
  have hprob : IsProbabilityMeasure ((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_sub_prod.aemeasurable).mpr inferInstance
  rw [@log_diracHeatKernel_massPushforward_deriv_shift m _ hprob t ht,
    diffMeasure_heatKernel_eq μ, heatKernelSpectralDimension_apply]

theorem massTransformed_heatKernelSpectralVariance_eq (m : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    2 * t ^ 2 * deriv (deriv (fun s ↦ Real.log (∫ lam, Real.exp (-(s * lam ^ 2))
        ∂(massPushforwardMeasure m ((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)))))) t =
      heatKernelSpectralVariance μ t := by
  have hprob : IsProbabilityMeasure ((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_sub_prod.aemeasurable).mpr inferInstance
  rw [@log_diracHeatKernel_massPushforward_secondDeriv_inv m _ hprob t ht,
    diffMeasure_heatKernel_eq μ, heatKernelSpectralVariance_apply]

end SpectralEstimatorShift

/-! ## Section 5: Multi-Fermion Remarks (`main.tex:1254–1270`) -/

section MultiFermion

/-- Multi-fermion logarithmic pair action `-(β₂ / 4) ∑_i log(m_i^2 + (x₀ - x₁)^2)` matching
`main.tex:1259` in the energy convention of `fermionicLogPart`. -/
def multiFermionPairAction {n : ℕ} (β2 : ℝ) (masses : Fin n → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  -(β2 / 4) * ∑ i : Fin n, Real.log (masses i ^ 2 + (x 0 - x 1) ^ 2)

theorem multiFermionPairAction_def {n : ℕ} :
    multiFermionPairAction (n := n) = fun (β2 : ℝ) (masses : Fin n → ℝ) (x : Fin 2 → ℝ) ↦
      -(β2 / 4) * ∑ i : Fin n, Real.log (masses i ^ 2 + (x 0 - x 1) ^ 2) := by rfl

@[simp] theorem multiFermionPairAction_apply {n : ℕ} (β2 : ℝ) (masses : Fin n → ℝ)
    (x : Fin 2 → ℝ) : multiFermionPairAction β2 masses x =
      -(β2 / 4) * ∑ i : Fin n, Real.log (masses i ^ 2 + (x 0 - x 1) ^ 2) := by rfl

theorem multiFermionPairAction_eq_sum_fermionicLogPart {n : ℕ} (β2 : ℝ) (masses : Fin n → ℝ)
    (x : Fin 2 → ℝ) :
    multiFermionPairAction β2 masses x = ∑ i : Fin n, fermionicLogPart β2 (masses i) x := by
  simp only [multiFermionPairAction_apply, fermionicLogPart_apply, Finset.mul_sum]

theorem multiFermionPairAction_zero_masses (n : ℕ) (β2 : ℝ) (x : Fin 2 → ℝ) :
    multiFermionPairAction β2 (fun _ : Fin n ↦ 0) x = fermionicLogPart ((n : ℝ) * β2) 0 x := by
  simp only [multiFermionPairAction_apply, fermionicLogPart_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Multi-fermion rescaled Fredholm kernel `∑_i K̃_{m_i}(x, y)` (`main.tex:1261`). -/
def multiFermionKernelKTilde {n : ℕ} (sqrtS : ℂ → ℂ) (sqrtSPlus : ℝ → ℝ) (β β2 : ℝ)
    (masses : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i : Fin n, kernelKTilde sqrtS sqrtSPlus β β2 (masses i) x y

theorem multiFermionKernelKTilde_def {n : ℕ} :
    multiFermionKernelKTilde (n := n) = fun sqrtS sqrtSPlus β β2 masses x y ↦
      ∑ i : Fin n, kernelKTilde sqrtS sqrtSPlus β β2 (masses i) x y := by rfl

@[simp] theorem multiFermionKernelKTilde_apply {n : ℕ} (sqrtS : ℂ → ℂ) (sqrtSPlus : ℝ → ℝ)
    (β β2 : ℝ) (masses : Fin n → ℝ) (x y : ℝ) :
    multiFermionKernelKTilde sqrtS sqrtSPlus β β2 masses x y =
      ∑ i : Fin n, kernelKTilde sqrtS sqrtSPlus β β2 (masses i) x y := by rfl

theorem multiFermionKernelKTilde_eq_sum_kernelKSigma {n : ℕ} (sqrtS : ℂ → ℂ) (sqrtSPlus : ℝ → ℝ)
    (β β2 : ℝ) (masses : Fin n → ℝ) (x y : ℝ) :
    multiFermionKernelKTilde sqrtS sqrtSPlus β β2 masses x y =
      (β2 / (Real.pi * β)) * sqrtSPlus y * ∑ i : Fin n, kernelKSigma sqrtS (masses i) x y := by
  simp only [multiFermionKernelKTilde_apply, kernelKTilde_eq_mul_kernelKSigma, Finset.mul_sum]

/-- Trace multiplication by fermion Hilbert space dimension (`main.tex:1267`):
`Tr(D_geom ⊗ 1_fermion) = dim(H_F) * Tr(D_geom)`. -/
theorem trace_tensorProduct_one {H_G H_F : Type*} [AddCommGroup H_G] [Module ℂ H_G]
    [Module.Finite ℂ H_G] [AddCommGroup H_F] [Module ℂ H_F] [Module.Finite ℂ H_F]
    (D_geom : H_G →ₗ[ℂ] H_G) :
    LinearMap.trace ℂ (H_G ⊗[ℂ] H_F) (TensorProduct.map D_geom (LinearMap.id : H_F →ₗ[ℂ] H_F)) =
      (Module.finrank ℂ H_F : ℂ) * LinearMap.trace ℂ H_G D_geom := by
  rw [LinearMap.trace_tensorProduct', LinearMap.trace_id, mul_comm]

end MultiFermion

end Papers.arxiv_2405_05056
