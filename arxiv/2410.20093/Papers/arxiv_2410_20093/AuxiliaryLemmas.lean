module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2410_20093.Defs
public import TauCeti.Analysis.Holder.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Auxiliary Fourier Regularity and Cone Profile Estimates

One-dimensional inverse Fourier regularity estimates, near-zero singularity analysis, rapid decay
bounds away from zero, Fourier reconstruction, and parametric cone profile regularity in Lean with
standard axioms for Maxim N. Demchenko, *Existence of a solution to the scattering problem for the
ultrahyperbolic equation*, `arXiv:2410.20093v1`.

## Main declarations

* `Papers.«arxiv-2410.20093».lemma_Ceps`: global `ε`-Hölder continuity and boundedness of
  `invFourierLine f` for measurable functions decaying like `(1 + |p|)^{-(1 + ε)}`.
* `Papers.«arxiv-2410.20093».regularInvFourier`, `lemma_V_eps`, `fourierLine_regularInvFourier_eq`:
  explicit regular distributional inverse Fourier transform `(i / r) (∂f)̌(r)`, near-zero bound
  `|V(r)| ≤ C' / |r|^{1 - ε}`, and pointwise Fourier reconstruction `fourierLine V = f`.
* `Papers.«arxiv-2410.20093».lemma_V_eps_high_order`: `C^{K - 1}(ℝ \ {0})` smoothness and
  derivative estimates `|∂^{k - 1} V(r)| ≤ C' / |r|^{k - ε}` for `1 ≤ k ≤ K`.
* `Papers.«arxiv-2410.20093».lemma_V_eps_high_order_decay`, `counterexampleDecayFun`,
  `not_lemma_V_eps_high_order_decay_near_zero`: repaired rapid-decay estimates
  `|∂^k V(r)| ≤ C_{ℓ, k} |r|^{-ℓ - k - 1 + ε}` on `ℝ \ {0}` and `|∂^k V(r)| ≤ C_{ℓ, k} |r|^{-ℓ}`
  on `{|r| ≥ 1}`, together with the explicit counterexample `(1 + p^2)^{-ε / 2}` showing that
  `|V(r)| ≤ C |r|^{-0}` cannot hold near `0`.
* `Papers.«arxiv-2410.20093».lemma_V_eps_high_order_final`, `coneProfileOfScattering`,
  `contDiffOn_twoSphereParamExt_coneProfileOfScattering`,
  `norm_iteratedDeriv_twoSpherePartialDeriv_coneProfileOfScattering_le`: combined global bound
  `|∂^k V(r)| ≤ C_{ℓ, k} |r|^{-k - 1 + ε} (1 + |r|)^{-ℓ}`, integrability, Fourier inversion, and
  joint smoothness and multi-index radial bounds for the cone profile associated with scattering
  data.

## Source correspondence

Sections 2 and 4 of `main.tex` (`arXiv:2410.20093v1`):
* Section 4, Lemma 1 (`\label{lemma-Ceps}`): `lemma_Ceps`,
  `invFourierLine_memHolder_of_aestronglyMeasurable`.
* Section 4, Lemma 2 (`\label{lemma-V-eps}`): `regularInvFourier`, `lemma_V_eps`,
  `lemma_V_eps_quant`.
* Section 4, Lemma 3 (`\label{lemma-V-eps-high-order}`): `lemma_V_eps_high_order`,
  `lemma_V_eps_high_order_quant`.
* Section 4, Lemma 4 (`\label{lemma-V-eps-high-order-decay}`): `lemma_V_eps_high_order_decay`,
  `lemma_V_eps_high_order_decay_quant`, `counterexampleDecayFun`,
  `not_lemma_V_eps_high_order_decay_near_zero`.
* Section 4, Lemma 5 (`\label{lemma-V-eps-high-order-final}`): `lemma_V_eps_high_order_final`,
  `lemma_V_eps_high_order_final_quant`.
* Section 2, equation `(\ref{Af})` (lines 315–326): `coneProfileOfScattering`,
  `contDiffOn_twoSphereParamExt_coneProfileOfScattering`,
  `norm_iteratedDeriv_twoSpherePartialDeriv_coneProfileOfScattering_le`.
-/

public section

open Asymptotics Filter LineDeriv MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction FourierTransform NNReal Real SchwartzMap

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

/-! ### Shared Analytic Helpers -/

private lemma integrable_cexp_mul {u : ℝ → ℂ} (hu : Integrable u volume) (r : ℝ) :
    Integrable (fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * u p) volume := by
  refine hu.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hu.1)
    (.of_forall fun p ↦ ?_)
  rw [norm_mul, show Complex.I * (p : ℂ) * (r : ℂ) = ((p * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma invFourierLine_add {u v : ℝ → ℂ} (hu : Integrable u volume)
    (hv : Integrable v volume) (r : ℝ) :
    invFourierLine (fun p ↦ u p + v p) r = invFourierLine u r + invFourierLine v r := by
  rw [invFourierLine_def, invFourierLine_def, invFourierLine_def, ← mul_add,
    ← integral_add (integrable_cexp_mul hu r) (integrable_cexp_mul hv r)]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

private lemma invFourierLine_const_mul (c : ℂ) (u : ℝ → ℂ) (r : ℝ) :
    invFourierLine (fun p ↦ c * u p) r = c * invFourierLine u r := by
  rw [invFourierLine_def, invFourierLine_def]
  have hpt : (fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * (c * u p)) =
      fun p : ℝ ↦ c * (Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * u p) := funext fun _ ↦ by ring
  rw [hpt, integral_const_mul]; ring

private lemma setIntegral_Iio_eq_Ioi_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (a : ℝ) : (∫ p in Iio a, g p) = ∫ q in Ioi (-a), g (-q) := by
  let H : ℝ → E := (Iio a).indicator g
  have hmul := Measure.integral_comp_mul_left H (-1 : ℝ)
  rw [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hmul
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← hmul]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only [H]; rw [neg_one_mul]
  by_cases hq : -a < q
  · rw [indicator_of_mem (by linarith : -q < a), indicator_of_mem hq]
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_notMem hq]

private lemma abs_mul_div_one_add_abs_rpow_le {B a : ℝ} {z : ℂ} (p : ℝ)
    (hz : ‖z‖ ≤ B / (1 + |p|) ^ (a + 1)) : |p| * ‖z‖ ≤ B / (1 + |p|) ^ a := by
  have hp1 : 0 < 1 + |p| := by positivity
  calc |p| * ‖z‖ ≤ (1 + |p|) * (B / (1 + |p|) ^ (a + 1)) :=
        mul_le_mul (by linarith) hz (norm_nonneg _) hp1.le
    _ = B * ((1 + |p|) ^ (1 : ℝ) * (1 + |p|) ^ (-(a + 1))) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hp1.le, Real.rpow_one]; ring
    _ = B / (1 + |p|) ^ a := by
        rw [← Real.rpow_add hp1, div_eq_mul_inv, ← Real.rpow_neg hp1.le]; congr 2; ring

private lemma tendsto_zero_of_one_add_abs_rpow {a B : ℝ} {h : ℝ → ℂ} (ha : 0 < a)
    (hb : ∀ p : ℝ, ‖h p‖ ≤ B / (1 + |p|) ^ a) :
    Tendsto h atTop (𝓝 0) ∧ Tendsto h atBot (𝓝 0) := by
  have hrw (x : ℝ) : B * (1 + |x|) ^ (-a) = B / (1 + |x|) ^ a := by
    rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  refine ⟨squeeze_zero_norm hb ?_, squeeze_zero_norm hb ?_⟩
  · simpa using (((tendsto_rpow_neg_atTop ha).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop)).const_mul B).congr hrw
  · simpa using (((tendsto_rpow_neg_atTop ha).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atBot_atTop)).const_mul B).congr hrw

private lemma contDiff_iteratedDeriv_of_add {f : ℝ → ℂ} (m k : ℕ)
    (hf : ContDiff ℝ ((m + k : ℕ) : WithTop ℕ∞) f) : ContDiff ℝ m (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_equiv_comp (𝕜 := ℝ)]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℂ).symm.contDiff.comp
    (hf.iteratedFDeriv_right (by exact_mod_cast le_rfl))

private lemma contDiffAt_iteratedDeriv_of_add {f : ℝ → ℂ} {x : ℝ} (m k : ℕ)
    (hf : ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ m (iteratedDeriv k f) x := by
  rw [iteratedDeriv_eq_equiv_comp (𝕜 := ℝ)]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℂ).symm.contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (by exact_mod_cast le_rfl))

private lemma contDiffOn_I_div (m : WithTop ℕ∞) :
    ContDiffOn ℝ m (fun r : ℝ ↦ Complex.I / (r : ℂ)) ({0}ᶜ) := fun _ hr ↦
  ((contDiffWithinAt_const (c := Complex.I)).mul
    ((Complex.ofRealCLM.contDiff.contDiffWithinAt).inv (Complex.ofReal_ne_zero.mpr hr))).congr
      (fun _ _ ↦ div_eq_mul_inv _ _) (div_eq_mul_inv _ _)

private lemma hasDerivAt_inv_pow_complex (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ((s : ℂ)⁻¹) ^ m) (-(m : ℂ) * ((r : ℂ)⁻¹) ^ (m + 1)) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  induction m with
  | zero => simpa using hasDerivAt_const r (1 : ℂ)
  | succ k ih =>
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (s : ℂ)⁻¹) (-((r : ℂ)⁻¹ ^ 2)) r :=
      ((Complex.ofRealCLM.hasDerivAt (x := r)).inv hrC).congr_deriv (by simp [inv_pow]; ring)
    have hmul : HasDerivAt (fun s : ℝ ↦ ((s : ℂ)⁻¹) ^ k * (s : ℂ)⁻¹)
        (-(k : ℂ) * ((r : ℂ)⁻¹) ^ (k + 1) * (r : ℂ)⁻¹ + ((r : ℂ)⁻¹) ^ k * -((r : ℂ)⁻¹ ^ 2)) r :=
      ih.mul hd_inv
    rw [funext fun s : ℝ ↦ (pow_succ ((s : ℂ)⁻¹) k).symm] at hmul
    exact hmul.congr_deriv (by push_cast; ring)

/-! ### Decay Integrals and Global Hölder Regularity of `invFourierLine` -/

/-- Explicit `L^∞` prefactor `(π ε)⁻¹` for `invFourierLine` under `(1 + |p|)^{-(1 + ε)}` decay. -/
noncomputable def auxConst0 (ε : ℝ) : ℝ := (Real.pi * ε)⁻¹

/-- Definitional formula for `auxConst0`. -/
theorem auxConst0_def (ε : ℝ) : auxConst0 ε = (Real.pi * ε)⁻¹ := by rfl

/-- Nonnegativity of `auxConst0` for `0 ≤ ε`. -/
theorem auxConst0_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ auxConst0 ε := by rw [auxConst0_def]; positivity

/-- Explicit `ε`-Hölder prefactor `π⁻¹ ((1 - ε)⁻¹ + 2 ε⁻¹)` for `invFourierLine`. -/
noncomputable def auxConst1 (ε : ℝ) : ℝ := (Real.pi)⁻¹ * ((1 - ε)⁻¹ + 2 * ε⁻¹)

/-- Definitional formula for `auxConst1`. -/
theorem auxConst1_def (ε : ℝ) : auxConst1 ε = (Real.pi)⁻¹ * ((1 - ε)⁻¹ + 2 * ε⁻¹) := by rfl

/-- Nonnegativity of `auxConst1` for `0 < ε < 1`. -/
theorem auxConst1_nonneg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 ≤ auxConst1 ε := by
  rw [auxConst1_def]; have : 0 < 1 - ε := sub_pos.mpr hε₁; positivity

private lemma integrableOn_one_add_rpow_Ioi {ε : ℝ} (hε : 0 < ε) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun p : ℝ ↦ (1 + p) ^ (-(1 + ε))) (Ioi a) volume ∧
      ∫ p in Ioi a, (1 + p) ^ (-(1 + ε)) = ε⁻¹ * (1 + a) ^ (-ε) := by
  let F : ℝ → ℝ := fun p ↦ -ε⁻¹ * (1 + p) ^ (-ε)
  have hderiv : ∀ p ∈ Ici a, HasDerivAt F ((1 + p) ^ (-(1 + ε))) p := fun p hp ↦ by
    have hp1 : 0 < 1 + p := by linarith [mem_Ici.mp hp]
    refine (((hasDerivAt_id p).const_add 1).rpow_const (Or.inl hp1.ne')
      |>.const_mul (-ε⁻¹)).congr_deriv ?_
    dsimp only [id]; rw [show -ε - 1 = -(1 + ε) by ring]; field_simp [hε.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa [F] using ((tendsto_rpow_neg_atTop hε).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul (-ε⁻¹)
  have hcont_a : ContinuousAt F a :=
    continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by dsimp; linarith)))
  have hint : IntegrableOn (fun p : ℝ ↦ (1 + p) ^ (-(1 + ε))) (Ioi a) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont_a.continuousWithinAt (fun p hp ↦ hderiv p hp.le)
      (fun p hp ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp hp]) _) htend
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; dsimp only [F]; ring

private lemma integrable_one_add_abs_rpow {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ ↦ (1 + |p|) ^ (-(1 + ε))) volume ∧
      ∫ p : ℝ, (1 + |p|) ^ (-(1 + ε)) = 2 / ε := by
  let g : ℝ → ℝ := fun p ↦ (1 + |p|) ^ (-(1 + ε))
  obtain ⟨hint_pos, hval_pos⟩ := integrableOn_one_add_rpow_Ioi hε 0 le_rfl
  have hg_pos : IntegrableOn g (Ioi 0) volume :=
    hint_pos.congr_fun (fun p hp ↦ by dsimp only [g]; rw [abs_of_pos hp]) measurableSet_Ioi
  have hg_neg : IntegrableOn g (Iio 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine (((integrable_indicator_iff measurableSet_Ioi).mpr hg_pos).comp_neg).congr
      (.of_forall fun p ↦ ?_)
    dsimp only [g]; by_cases hp : p < 0
    · rw [indicator_of_mem (neg_pos.mpr hp), indicator_of_mem hp, abs_neg]
    · rw [indicator_of_notMem (by simp [not_lt.mp hp]), indicator_of_notMem hp]
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union,
      integrableOn_Iic_iff_integrableOn_Iio]
    exact ⟨hg_neg, hg_pos⟩
  refine ⟨hg_int, ?_⟩
  rw [← integral_add_compl measurableSet_Ioi hg_int, compl_Ioi,
    setIntegral_congr_set Iio_ae_eq_Iic.symm, setIntegral_Iio_eq_Ioi_neg, neg_zero]
  have heven : (∫ q in Ioi (0 : ℝ), g (-q)) = ∫ q in Ioi (0 : ℝ), g q :=
    setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by dsimp only [g]; rw [abs_neg]
  have hpos_eq : (∫ p in Ioi (0 : ℝ), g p) = ε⁻¹ := by
    have hcongr : (∫ p in Ioi (0 : ℝ), g p) = ∫ p in Ioi (0 : ℝ), (1 + p) ^ (-(1 + ε)) :=
      setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ by dsimp only [g]; rw [abs_of_pos hp]
    rw [hcongr, hval_pos]; simp
  rw [heven, hpos_eq]; ring

private lemma integrable_of_norm_le_one_add_abs_rpow {ε C : ℝ} {f : ℝ → ℂ} (hε : 0 < ε)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ p : ℝ, ‖f p‖ ≤ C / (1 + |p|) ^ (1 + ε)) :
    0 ≤ C ∧ Integrable f volume ∧ (∫ p : ℝ, ‖f p‖) ≤ (2 / ε) * max C 0 := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg (f 0)).trans (hf_bound 0)
  obtain ⟨hg_int, hg_val⟩ := integrable_one_add_abs_rpow hε
  have hdom : ∀ p : ℝ, ‖f p‖ ≤ max C 0 * (1 + |p|) ^ (-(1 + ε)) := fun p ↦ by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, max_eq_left hC0]; exact hf_bound p
  have hf_int := (hg_int.const_mul (max C 0)).mono' hf_meas (.of_forall hdom)
  refine ⟨hC0, hf_int, (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (hg_int.const_mul (max C 0)) (.of_forall hdom)).trans_eq ?_⟩
  rw [integral_const_mul, hg_val, mul_comm]

private lemma norm_cexp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (((θ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ min |θ| 2 := by
  refine le_min ?_ ((norm_sub_le _ _).trans_eq
    (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (((s : ℝ) : ℂ) * Complex.I))
      (Complex.I * Complex.exp (((t : ℝ) : ℂ) * Complex.I)) t := fun t ↦ by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have hnorm : ∀ t ∈ (univ : Set ℝ),
      ‖Complex.I * Complex.exp (((t : ℝ) : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  simpa [sub_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hnorm convex_univ (mem_univ 0) (mem_univ θ)

/-- Quantitative `L^∞` bound `‖invFourierLine f r‖ ≤ auxConst0 ε * max C 0`. -/
theorem norm_invFourierLine_le_auxConst0 {ε C : ℝ} {f : ℝ → ℂ} (hε : 0 < ε)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ p : ℝ, ‖f p‖ ≤ C / (1 + |p|) ^ (1 + ε)) (r : ℝ) :
    ‖invFourierLine f r‖ ≤ auxConst0 ε * max C 0 := by
  obtain ⟨_, _, hint_le⟩ := integrable_of_norm_le_one_add_abs_rpow hε hf_meas hf_bound
  refine (norm_invFourierLine_le r).trans
    ((mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_)
  rw [auxConst0_def]; field_simp [Real.pi_pos.ne', hε.ne']

/-- Quantitative global `ε`-Hölder bound for `invFourierLine f`. -/
theorem norm_invFourierLine_sub_le_auxConst1 {ε C : ℝ} {f : ℝ → ℂ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ p : ℝ, ‖f p‖ ≤ C / (1 + |p|) ^ (1 + ε)) (r r' : ℝ) :
    ‖invFourierLine f r - invFourierLine f r'‖ ≤ auxConst1 ε * max C 0 * |r - r'| ^ ε := by
  set δ : ℝ := |r - r'|
  rcases eq_or_lt_of_le (abs_nonneg (r - r')) with hδ0 | hδpos
  · obtain rfl := sub_eq_zero.mp (abs_eq_zero.mp hδ0.symm); simp [δ, Real.zero_rpow hε₀.ne']
  obtain ⟨hC0, hf_int, _⟩ := integrable_of_norm_le_one_add_abs_rpow hε₀ hf_meas hf_bound
  let hdiff : ℝ → ℂ := fun p ↦
    (Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) -
      Complex.exp (Complex.I * (p : ℂ) * (r' : ℂ))) * f p
  have hdiff_int : Integrable hdiff volume :=
    ((integrable_cexp_mul hf_int r).sub (integrable_cexp_mul hf_int r')).congr
      (.of_forall fun _ ↦ (sub_mul _ _ _).symm)
  let maj : ℝ → ℝ := fun p ↦ min (δ * |p|) 2 * (max C 0 / (1 + |p|) ^ (1 + ε))
  have hnorm_diff (p : ℝ) : ‖hdiff p‖ ≤ maj p := by
    dsimp only [hdiff, maj]
    have hfac : Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) -
          Complex.exp (Complex.I * (p : ℂ) * (r' : ℂ)) =
        Complex.exp (((p * r' : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((p * (r - r') : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1 <;> [skip; skip] <;> (congr 1; push_cast; ring)
    rw [norm_mul, hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine mul_le_mul ((norm_cexp_mul_I_sub_one_le (p * (r - r'))).trans_eq
      (by rw [abs_mul, mul_comm])) ?_ (norm_nonneg _) (by positivity)
    rw [max_eq_left hC0]; exact hf_bound p
  have hmaj_cont : Continuous maj :=
    ((continuous_const.mul continuous_abs).min continuous_const).mul
      (continuous_const.div ((continuous_const.add continuous_abs).rpow_const
        fun x ↦ Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x))))
        fun x ↦ ne_of_gt (Real.rpow_pos_of_pos
          (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)) _))
  have hmaj_int : Integrable maj volume := by
    refine ((integrable_one_add_abs_rpow hε₀).1.const_mul (2 * max C 0)).mono'
      hmaj_cont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    dsimp only [maj]
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
    calc min (δ * |p|) 2 * (max C 0 * ((1 + |p|) ^ (1 + ε))⁻¹)
        ≤ 2 * (max C 0 * ((1 + |p|) ^ (1 + ε))⁻¹) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 2 * max C 0 * ((1 + |p|) ^ (1 + ε))⁻¹ := by ring
  have hmaj_even : (∫ p : ℝ, maj p) = 2 * ∫ p in Ioi (0 : ℝ), maj p := by
    rw [← integral_add_compl measurableSet_Ioi hmaj_int, compl_Ioi,
      setIntegral_congr_set Iio_ae_eq_Iic.symm, setIntegral_Iio_eq_Ioi_neg, neg_zero]
    have hev : (∫ q in Ioi (0 : ℝ), maj (-q)) = ∫ q in Ioi (0 : ℝ), maj q :=
      setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by dsimp only [maj]; rw [abs_neg]
    rw [hev, two_mul]
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδpos
  have hIoc_le : (∫ p in Ioc 0 (δ⁻¹), maj p) ≤ (1 - ε)⁻¹ * max C 0 * δ ^ ε := by
    have hdom : ∀ p ∈ Ioc 0 (δ⁻¹), maj p ≤ δ * max C 0 * p ^ (-ε) := fun p hp ↦ by
      have hp0 : 0 < p := hp.1
      dsimp only [maj]; rw [abs_of_pos hp0]
      have hdiv : max C 0 / (1 + p) ^ (1 + ε) ≤ max C 0 / p ^ (1 + ε) :=
        div_le_div_of_nonneg_left (le_max_right C 0) (Real.rpow_pos_of_pos hp0 _)
          (Real.rpow_le_rpow hp0.le (by linarith) (by linarith))
      calc min (δ * p) 2 * (max C 0 / (1 + p) ^ (1 + ε))
          ≤ (δ * p) * (max C 0 / p ^ (1 + ε)) :=
            mul_le_mul (min_le_left _ _) hdiv (by positivity) (by positivity)
        _ = δ * max C 0 * (p ^ (1 : ℝ) * p ^ (-(1 + ε))) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hp0.le, Real.rpow_one]; ring
        _ = δ * max C 0 * p ^ (-ε) := by rw [← Real.rpow_add hp0]; congr 2; ring
    have hint_rpow : IntervalIntegrable (fun p : ℝ ↦ p ^ (-ε)) volume 0 (δ⁻¹) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    calc (∫ p in Ioc 0 (δ⁻¹), maj p)
        ≤ δ * max C 0 * ∫ p in (0 : ℝ)..(δ⁻¹), p ^ (-ε) := by
          refine (setIntegral_mono_on hmaj_int.integrableOn (hint_rpow.1.const_mul _)
            measurableSet_Ioc hdom).trans_eq ?_
          rw [← intervalIntegral.integral_of_le hδinv.le, intervalIntegral.integral_const_mul]
      _ = (1 - ε)⁻¹ * max C 0 * δ ^ ε := by
          rw [integral_rpow (Or.inl (by linarith)),
            Real.zero_rpow (by linarith : (-ε + 1 : ℝ) ≠ 0), sub_zero,
            Real.inv_rpow hδpos.le, ← Real.rpow_neg hδpos.le]
          have hmul_δ : δ * δ ^ (-(-ε + 1)) = δ ^ ε := by
            calc δ * δ ^ (-(-ε + 1)) = δ ^ (1 : ℝ) * δ ^ (-(-ε + 1)) := by rw [Real.rpow_one]
              _ = δ ^ ε := by rw [← Real.rpow_add hδpos]; congr 1; ring
          calc δ * max C 0 * (δ ^ (-(-ε + 1)) / (-ε + 1))
              = (-ε + 1)⁻¹ * max C 0 * (δ * δ ^ (-(-ε + 1))) := by ring
            _ = (1 - ε)⁻¹ * max C 0 * δ ^ ε := by rw [hmul_δ]; congr 2; ring
  have hIoi_le : (∫ p in Ioi (δ⁻¹), maj p) ≤ 2 * ε⁻¹ * max C 0 * δ ^ ε := by
    have hdom : ∀ p ∈ Ioi (δ⁻¹), maj p ≤ 2 * max C 0 * p ^ (-(1 + ε)) := fun p hp ↦ by
      have hp0 : 0 < p := hδinv.trans hp
      dsimp only [maj]; rw [abs_of_pos hp0]
      have hdiv : max C 0 / (1 + p) ^ (1 + ε) ≤ max C 0 / p ^ (1 + ε) :=
        div_le_div_of_nonneg_left (le_max_right C 0) (Real.rpow_pos_of_pos hp0 _)
          (Real.rpow_le_rpow hp0.le (by linarith) (by linarith))
      calc min (δ * p) 2 * (max C 0 / (1 + p) ^ (1 + ε))
          ≤ 2 * (max C 0 / p ^ (1 + ε)) :=
            mul_le_mul (min_le_right _ _) hdiv (by positivity) zero_le_two
        _ = 2 * max C 0 * p ^ (-(1 + ε)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hp0.le]; ring
    have hint_ioi := integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1) hδinv
    calc (∫ p in Ioi (δ⁻¹), maj p)
        ≤ 2 * max C 0 * ∫ p in Ioi (δ⁻¹), p ^ (-(1 + ε)) :=
          (setIntegral_mono_on hmaj_int.integrableOn (hint_ioi.const_mul _)
            measurableSet_Ioi hdom).trans_eq (integral_const_mul _ _)
      _ = 2 * ε⁻¹ * max C 0 * δ ^ ε := by
          rw [integral_Ioi_rpow_of_lt (by linarith) hδinv, show -(1 + ε) + 1 = -ε by ring,
            Real.inv_rpow hδpos.le, ← Real.rpow_neg hδpos.le, neg_neg]
          field_simp [hε₀.ne']; ring
  have hsub_eq : invFourierLine f r - invFourierLine f r' =
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, hdiff p := by
    rw [invFourierLine_def, invFourierLine_def, ← mul_sub,
      ← integral_sub (integrable_cexp_mul hf_int r) (integrable_cexp_mul hf_int r')]
    congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [hdiff]; ring)
  rw [hsub_eq, norm_mul, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_of_nonneg Real.two_pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖∫ p : ℝ, hdiff p‖
      ≤ (2 * Real.pi)⁻¹ * ∫ p : ℝ, maj p :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          (integral_mono hdiff_int.norm hmaj_int hnorm_diff)) (by positivity)
    _ = (Real.pi)⁻¹ * ((∫ p in Ioc 0 (δ⁻¹), maj p) + ∫ p in Ioi (δ⁻¹), maj p) := by
        rw [hmaj_even, ← Ioc_union_Ioi_eq_Ioi hδinv.le,
          setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            hmaj_int.integrableOn hmaj_int.integrableOn]
        set A := ∫ p in Ioc 0 (δ⁻¹), maj p; set B := ∫ p in Ioi (δ⁻¹), maj p
        field_simp [Real.pi_pos.ne']
    _ ≤ auxConst1 ε * max C 0 * δ ^ ε := by
        refine (mul_le_mul_of_nonneg_left (add_le_add hIoc_le hIoi_le) (by positivity)).trans_eq ?_
        rw [auxConst1_def]; ring

/-- Global `ε`-Hölder continuity and boundedness of `invFourierLine f` for an a.e. strongly
measurable function satisfying `‖f p‖ ≤ C / (1 + |p|) ^ (1 + ε)`. -/
theorem invFourierLine_memHolder_of_aestronglyMeasurable {ε C : ℝ} {f : ℝ → ℂ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ p : ℝ, ‖f p‖ ≤ C / (1 + |p|) ^ (1 + ε)) :
    Continuous (invFourierLine f) ∧
      (∀ r : ℝ, ‖invFourierLine f r‖ ≤ auxConst0 ε * max C 0) ∧
      MemHolder (⟨ε, hε₀.le⟩ : ℝ≥0) (invFourierLine f) ∧
      ∃ V : ℝ →ᵇ ℂ, (V : ℝ → ℂ) = invFourierLine f ∧
        V ∈ TauCeti.holderSubmodule ℝ (⟨ε, hε₀.le⟩ : ℝ≥0) := by
  obtain ⟨_, hf_int, _⟩ := integrable_of_norm_le_one_add_abs_rpow hε₀ hf_meas hf_bound
  have hcont : Continuous (invFourierLine f) := Continuous.invFourierLine_of_integrable hf_int
  have hsup := norm_invFourierLine_le_auxConst0 hε₀ hf_meas hf_bound
  let K : ℝ≥0 := ⟨auxConst1 ε * max C 0,
    mul_nonneg (auxConst1_nonneg hε₀ hε₁) (le_max_right C 0)⟩
  let r_exp : ℝ≥0 := ⟨ε, hε₀.le⟩
  have hholder : HolderWith K r_exp (invFourierLine f) := fun r r' ↦ by
    rw [edist_dist, edist_dist, show (r_exp : ℝ) = ε from rfl,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hε₀.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (K : ℝ) = auxConst1 ε * max C 0 from rfl, dist_eq_norm, Real.dist_eq]
    exact norm_invFourierLine_sub_le_auxConst1 hε₀ hε₁ hf_meas hf_bound r r'
  have hmem : MemHolder r_exp (invFourierLine f) := hholder.memHolder
  let V : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (invFourierLine f) hcont (auxConst0 ε * max C 0) hsup
  exact ⟨hcont, hsup, hmem, V, rfl, (TauCeti.mem_holderSubmodule_iff V).mpr hmem⟩

/-- Global `ε`-Hölder continuity of the inverse Fourier transform of a measurable function with
`(1 + |p|)^{-(1 + ε)}` decay (`0 < ε < 1`). -/
theorem lemma_Ceps {ε C : ℝ} {f : ℝ → ℂ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hf_meas : Measurable f) (hf_bound : ∀ p : ℝ, ‖f p‖ ≤ C / (1 + |p|) ^ (1 + ε)) :
    Continuous (invFourierLine f) ∧
      (∃ M ≥ 0, ∀ r : ℝ, ‖invFourierLine f r‖ ≤ M) ∧
      MemHolder (⟨ε, hε₀.le⟩ : ℝ≥0) (invFourierLine f) ∧
      ∃ V : ℝ →ᵇ ℂ, (V : ℝ → ℂ) = invFourierLine f ∧
        V ∈ TauCeti.holderSubmodule ℝ (⟨ε, hε₀.le⟩ : ℝ≥0) := by
  obtain ⟨hcont, hsup, hmem, hV⟩ := invFourierLine_memHolder_of_aestronglyMeasurable hε₀ hε₁
    hf_meas.aestronglyMeasurable hf_bound
  exact ⟨hcont, ⟨auxConst0 ε * max C 0,
    mul_nonneg (auxConst0_nonneg hε₀.le) (le_max_right C 0), hsup⟩, hmem, hV⟩

/-! ### Regular Inverse Fourier Transform, Near-Zero Singularity, and Reconstruction -/

/-- Canonical regular inverse Fourier transform `(i / r) (∂f)̌(r)` on `ℝ \ {0}`, zero at `0`. -/
noncomputable def regularInvFourier (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  if r = 0 then 0 else (Complex.I / (r : ℂ)) * invFourierLine (deriv f) r

/-- Definitional formula for `regularInvFourier`. -/
theorem regularInvFourier_def (f : ℝ → ℂ) (r : ℝ) :
    regularInvFourier f r =
      if r = 0 then 0 else (Complex.I / (r : ℂ)) * invFourierLine (deriv f) r := by rfl

/-- `regularInvFourier f` takes the canonical value `0` at `r = 0`. -/
@[simp, grind =] theorem regularInvFourier_zero (f : ℝ → ℂ) : regularInvFourier f 0 = 0 := by
  simp [regularInvFourier_def]

/-- Pointwise evaluation of `regularInvFourier f` away from `0`. -/
theorem regularInvFourier_of_ne_zero (f : ℝ → ℂ) {r : ℝ} (hr : r ≠ 0) :
    regularInvFourier f r = (Complex.I / (r : ℂ)) * invFourierLine (deriv f) r := by
  rw [regularInvFourier_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr]

/-- Explicit near-zero singularity prefactor for `regularInvFourier`. -/
noncomputable def auxConst2 (ε : ℝ) : ℝ := auxConst1 ε

/-- Definitional formula for `auxConst2`. -/
theorem auxConst2_def (ε : ℝ) : auxConst2 ε = auxConst1 ε := by rfl

/-- Nonnegativity of `auxConst2` for `0 < ε < 1`. -/
theorem auxConst2_nonneg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 ≤ auxConst2 ε := by
  rw [auxConst2_def]; exact auxConst1_nonneg hε₀ hε₁

private lemma lipschitz_decay_and_integral_deriv_eq_zero {ε C : ℝ} {f : ℝ → ℂ} (hε : 0 < ε)
    (hf_lip : ∃ K, LipschitzWith K f) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_bot : Tendsto f atBot (𝓝 0))
    (hf_deriv : ∀ p : ℝ, ‖deriv f p‖ ≤ C / (1 + |p|) ^ (1 + ε)) :
    Integrable (deriv f) volume ∧
      invFourierLine (deriv f) 0 = 0 ∧
      ∀ p : ℝ, ‖f p‖ ≤ (max C 0 / ε) * (1 + |p|) ^ (-ε) := by
  obtain ⟨K, hK⟩ := hf_lip
  obtain ⟨hC0, hdf_int, _⟩ := integrable_of_norm_le_one_add_abs_rpow hε
    (measurable_deriv f).aestronglyMeasurable hf_deriv
  have hftc : ∀ a b : ℝ, ∫ p in a..b, deriv f p = f b - f a := fun a b ↦
    hK.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub_of_finiteDimensional
  have h_ioi : ∀ a : ℝ, f a = -∫ p in Ioi a, deriv f p := fun a ↦ by
    have heq := tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi a hdf_int.integrableOn tendsto_id)
      ((hf_top.sub_const (f a)).congr fun b ↦ (hftc a b).symm)
    rw [zero_sub] at heq; exact neg_eq_iff_eq_neg.mp heq.symm
  have h_iic : ∀ b : ℝ, f b = ∫ p in Iic b, deriv f p := fun b ↦ by
    have heq := tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Iic b hdf_int.integrableOn tendsto_id)
      ((tendsto_const_nhds.sub hf_bot).congr fun a ↦ (hftc a b).symm)
    simpa using heq.symm
  have hint0 : ∫ p : ℝ, deriv f p = 0 := by
    rw [← integral_add_compl measurableSet_Ioi hdf_int, compl_Ioi, ← h_iic 0, h_ioi 0,
      add_neg_cancel]
  refine ⟨hdf_int, by rw [invFourierLine_def]; simp [hint0], fun p ↦ ?_⟩
  rcases le_or_gt 0 p with hp | hp
  · rw [h_ioi p, norm_neg, abs_of_nonneg hp]
    obtain ⟨hmaj_int, hmaj_val⟩ := integrableOn_one_add_rpow_Ioi hε p hp
    have hmono := setIntegral_mono_on hdf_int.norm.integrableOn (hmaj_int.const_mul (max C 0))
      measurableSet_Ioi fun q hq ↦ by
        rw [Real.rpow_neg (by linarith [mem_Ioi.mp hq]), ← div_eq_mul_inv, max_eq_left hC0]
        simpa [abs_of_pos (hp.trans_lt hq)] using hf_deriv q
    exact (norm_integral_le_integral_norm _).trans
      (hmono.trans_eq (by rw [integral_const_mul, hmaj_val]; ring))
  · rw [h_iic p, abs_of_neg hp]
    obtain ⟨hmaj_int, hmaj_val⟩ := integrableOn_one_add_rpow_Ioi hε (-p) (by linarith)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, setIntegral_Iio_eq_Ioi_neg]
    have hmono := setIntegral_mono_on hdf_int.comp_neg.norm.integrableOn
      (hmaj_int.const_mul (max C 0)) measurableSet_Ioi fun q hq ↦ by
        have hqpos : 0 < q := (neg_pos.mpr hp).trans hq
        rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, max_eq_left hC0]
        simpa [abs_neg, abs_of_pos hqpos] using hf_deriv (-q)
    exact hmono.trans_eq (by rw [integral_const_mul, hmaj_val]; ring)

private lemma integral_oscillatory_swap_aux (sgn : ℝ) {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ r : ℝ, (∫ p : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * f p) * g r) =
      ∫ p : ℝ, f p * ∫ r : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * g r := by
  have hint : Integrable (fun rp : ℝ × ℝ ↦
      Complex.exp (((sgn * rp.2 * rp.1 : ℝ) : ℂ) * Complex.I) * f rp.2 * g rp.1)
      (volume.prod volume) := by
    refine (hg.norm.mul_prod hf.norm).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.1.comp_snd).mul hg.1.comp_fst) ?_
    filter_upwards with ⟨r, p⟩
    dsimp only; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
  calc (∫ r : ℝ, (∫ p : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * f p) * g r)
      = ∫ r : ℝ, ∫ p : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * f p * g r :=
        integral_congr_ae (.of_forall fun _ ↦ (integral_mul_const _ _).symm)
    _ = ∫ p : ℝ, ∫ r : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * f p * g r :=
        integral_integral_swap hint
    _ = ∫ p : ℝ, f p * ∫ r : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * g r := by
        refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only; rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

private lemma norm_invFourierLine_trunc_schwartz_le (φ : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ‖invFourierLine ((Iic (-δ) ∪ Ici δ).indicator φ) p‖ ≤
      (Real.pi)⁻¹ * ((∫ r : ℝ, ‖φ r‖) + 4 * SchwartzMap.seminorm ℝ 0 0 φ +
        2 * (∫ r : ℝ, ‖SchwartzMap.derivCLM ℝ ℂ φ r‖)) / (1 + |p|) := by
  set S : Set ℝ := Iic (-δ) ∪ Ici δ
  have hS_meas : MeasurableSet S := measurableSet_Iic.union measurableSet_Ici
  set Aφ : ℝ := ∫ r : ℝ, ‖φ r‖
  set Bφ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  set Dφ : ℝ := ∫ r : ℝ, ‖SchwartzMap.derivCLM ℝ ℂ φ r‖
  have hA_nn : 0 ≤ Aφ := integral_nonneg fun _ ↦ norm_nonneg _
  have hB_nn : 0 ≤ Bφ := apply_nonneg _ _
  have hD_nn : 0 ≤ Dφ := integral_nonneg fun _ ↦ norm_nonneg _
  have hsum_nn : 0 ≤ (Real.pi)⁻¹ * (Aφ + 4 * Bφ + 2 * Dφ) :=
    mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (by linarith)
  by_cases hp1 : |p| ≤ 1
  · have htriv : ‖invFourierLine (S.indicator φ) p‖ ≤ (2 * Real.pi)⁻¹ * Aφ := by
      refine (norm_invFourierLine_le p).trans (mul_le_mul_of_nonneg_left
        (integral_mono (φ.integrable.indicator hS_meas).norm φ.integrable.norm fun r ↦ ?_)
        (by positivity))
      by_cases hr : r ∈ S <;> [rw [indicator_of_mem hr]; simp [indicator_of_notMem hr]]
    have h1 : (2 * Real.pi)⁻¹ * Aφ ≤ (Real.pi)⁻¹ * (Aφ + 4 * Bφ + 2 * Dφ) / 2 := by
      rw [div_eq_mul_inv, show (2 * Real.pi)⁻¹ * Aφ = (Real.pi)⁻¹ * Aφ * 2⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    have h2 : (Real.pi)⁻¹ * (Aφ + 4 * Bφ + 2 * Dφ) / 2 ≤
        (Real.pi)⁻¹ * (Aφ + 4 * Bφ + 2 * Dφ) / (1 + |p|) :=
      div_le_div_of_nonneg_left hsum_nn (add_pos_of_pos_of_nonneg one_pos (abs_nonneg p))
        (by linarith)
    exact htriv.trans (h1.trans h2)
  · have hp_gt1 : 1 < |p| := not_le.mp hp1
    have hp_ne : p ≠ 0 := abs_ne_zero.mp (by linarith)
    have hpC : Complex.I * (p : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp_ne)
    have hibp_ab : ∀ {a b : ℝ}, a ≤ b →
        ‖∫ r in a..b, Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r‖ ≤
          |p|⁻¹ * (2 * Bφ + Dφ) := fun {a b} hab ↦ by
      let ant : ℝ → ℂ := fun r ↦
        (Complex.I * (p : ℂ))⁻¹ * Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r
      have hant_d : ∀ r : ℝ, HasDerivAt ant
          (Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r +
            (Complex.I * (p : ℂ))⁻¹ * (Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) *
              SchwartzMap.derivCLM ℝ ℂ φ r)) r := fun r ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * (p : ℂ))
            (Complex.I * (p : ℂ)) r := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul Complex.I).mul_const (p : ℂ)
        refine ((hd1.cexp.const_mul (Complex.I * (p : ℂ))⁻¹).mul (φ.hasDerivAt r)).congr_deriv ?_
        rw [SchwartzMap.derivCLM_apply]
        calc (Complex.I * (p : ℂ))⁻¹ * (Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) *
                (Complex.I * (p : ℂ))) * φ r +
              (Complex.I * (p : ℂ))⁻¹ * Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * deriv φ r
            = ((Complex.I * (p : ℂ))⁻¹ * (Complex.I * (p : ℂ))) *
                Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r +
              (Complex.I * (p : ℂ))⁻¹ * (Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) *
                deriv φ r) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hpC, one_mul]
      have hi1 : IntervalIntegrable
          (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r) volume a b :=
        (integrable_cexp_mul φ.integrable p).intervalIntegrable
      have hi2 : IntervalIntegrable (fun r : ℝ ↦ (Complex.I * (p : ℂ))⁻¹ *
          (Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * SchwartzMap.derivCLM ℝ ℂ φ r))
          volume a b :=
        ((integrable_cexp_mul (SchwartzMap.derivCLM ℝ ℂ φ).integrable p).const_mul
          _).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hant_d r) (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
      rw [show (∫ r in a..b, Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r) =
          (ant b - ant a) - (Complex.I * (p : ℂ))⁻¹ * ∫ r in a..b,
            Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * SchwartzMap.derivCLM ℝ ℂ φ r by
          linear_combination hftc]
      have hant_le (r : ℝ) : ‖ant r‖ ≤ |p|⁻¹ * Bφ := by
        dsimp only [ant]
        rw [norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, show Complex.I * (r : ℂ) * (p : ℂ) =
            ((r * p : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ r) (by positivity)
      have hint_le : ‖(Complex.I * (p : ℂ))⁻¹ * ∫ r in a..b,
            Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * SchwartzMap.derivCLM ℝ ℂ φ r‖ ≤
          |p|⁻¹ * Dφ := by
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, intervalIntegral.integral_of_le hab]
        refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
          (by positivity)
        have hcongr : (∫ r in Ioc a b,
              ‖Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * SchwartzMap.derivCLM ℝ ℂ φ r‖) =
            ∫ r in Ioc a b, ‖SchwartzMap.derivCLM ℝ ℂ φ r‖ :=
          setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
            rw [norm_mul, show Complex.I * (r : ℂ) * (p : ℂ) =
              ((r * p : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [hcongr]
        exact setIntegral_le_integral (SchwartzMap.derivCLM ℝ ℂ φ).integrable.norm
          (.of_forall fun _ ↦ norm_nonneg _)
      exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hant_le b) (hant_le a))) hint_le).trans_eq (by ring))
    have h_ioi : ‖∫ r in Ioi δ, Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r‖ ≤
        |p|⁻¹ * (2 * Bφ + Dφ) := by
      refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi δ
        (integrable_cexp_mul φ.integrable p).integrableOn tendsto_id).norm ?_
      filter_upwards [Ici_mem_atTop δ] with b hb using hibp_ab hb
    have h_iic : ‖∫ r in Iic (-δ), Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r‖ ≤
        |p|⁻¹ * (2 * Bφ + Dφ) := by
      refine le_of_tendsto (intervalIntegral_tendsto_integral_Iic (-δ)
        (integrable_cexp_mul φ.integrable p).integrableOn tendsto_neg_atTop_atBot).norm ?_
      filter_upwards [Ici_mem_atTop δ] with R hR using hibp_ab (by linarith [mem_Ici.mp hR])
    have hsplit_S : ∫ r : ℝ, Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * S.indicator φ r =
        (∫ r in Iic (-δ), Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r) +
          ∫ r in Ioi δ, Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r := by
      have h1 : (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * S.indicator φ r) =
          S.indicator fun r ↦ Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r := by
        funext r
        by_cases hr : r ∈ S <;> [simp [indicator_of_mem hr]; simp [indicator_of_notMem hr]]
      rw [h1, integral_indicator hS_meas,
        setIntegral_union (disjoint_iff_inf_le.mpr fun r ⟨h1, h2⟩ ↦
          by linarith [mem_Iic.mp h1, mem_Ici.mp h2]) measurableSet_Ici
          (integrable_cexp_mul φ.integrable p).integrableOn
          (integrable_cexp_mul φ.integrable p).integrableOn,
        setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    rw [invFourierLine_def, hsplit_S, norm_mul, norm_inv, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, Complex.norm_of_nonneg Real.two_pi_pos.le]
    have hinv_le : |p|⁻¹ ≤ 2 / (1 + |p|) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hsum_le : ‖(∫ r in Iic (-δ), Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r) +
          ∫ r in Ioi δ, Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r‖ ≤
        (2 / (1 + |p|)) * (4 * Bφ + 2 * Dφ) :=
      ((norm_add_le _ _).trans ((add_le_add h_iic h_ioi).trans_eq (by ring))).trans
        (mul_le_mul_of_nonneg_right hinv_le (by linarith))
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
    rw [show (2 * Real.pi)⁻¹ * (2 / (1 + |p|) * (4 * Bφ + 2 * Dφ)) =
      (Real.pi)⁻¹ * (4 * Bφ + 2 * Dφ) / (1 + |p|) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by change 4 * Bφ + 2 * Dφ ≤ Aφ + 4 * Bφ + 2 * Dφ; linarith) (by positivity))
      (by positivity)

/-- Quantitative version of near-zero regularity and `(1 - ε)`-singularity control for
`regularInvFourier f` when `f` is Lipschitz, vanishes at `±∞`, and `deriv f` decays like
`(1 + |p|)^{-(1 + ε)}`. -/
theorem lemma_V_eps_quant {ε C : ℝ} {f : ℝ → ℂ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hf_lip : ∃ K, LipschitzWith K f) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_bot : Tendsto f atBot (𝓝 0))
    (hf_deriv : ∀ p : ℝ, ‖deriv f p‖ ≤ C / (1 + |p|) ^ (1 + ε)) :
    IsRegularInvFourier f (regularInvFourier f) ∧
      ContinuousOn (regularInvFourier f) ({0}ᶜ) ∧
      ∀ r : ℝ, r ≠ 0 → ‖regularInvFourier f r‖ ≤ auxConst2 ε * max C 0 / |r| ^ (1 - ε) := by
  obtain ⟨K, hK⟩ := hf_lip
  obtain ⟨hdf_int, hinv0, hf_decay⟩ :=
    lipschitz_decay_and_integral_deriv_eq_zero hε₀ ⟨K, hK⟩ hf_top hf_bot hf_deriv
  have hw_cont : Continuous (invFourierLine (deriv f)) :=
    Continuous.invFourierLine_of_integrable hdf_int
  have hV_cont : ContinuousOn (regularInvFourier f) ({0}ᶜ) :=
    ((contDiffOn_I_div 0).continuousOn.mul hw_cont.continuousOn).congr
      fun _ hr ↦ regularInvFourier_of_ne_zero f hr
  have hV_bound : ∀ r : ℝ, r ≠ 0 →
      ‖regularInvFourier f r‖ ≤ auxConst2 ε * max C 0 / |r| ^ (1 - ε) := fun r hr ↦ by
    have hrpos : 0 < |r| := abs_pos.mpr hr
    have hw_r : ‖invFourierLine (deriv f) r‖ ≤ auxConst1 ε * max C 0 * |r| ^ ε := by
      simpa [hinv0] using norm_invFourierLine_sub_le_auxConst1 hε₀ hε₁
        (measurable_deriv f).aestronglyMeasurable hf_deriv r 0
    rw [regularInvFourier_of_ne_zero f hr, norm_mul, norm_div, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs]
    calc 1 / |r| * ‖invFourierLine (deriv f) r‖
        ≤ 1 / |r| * (auxConst1 ε * max C 0 * |r| ^ ε) :=
          mul_le_mul_of_nonneg_left hw_r (by positivity)
      _ = auxConst2 ε * max C 0 * (|r| ^ (-1 : ℝ) * |r| ^ ε) := by
          rw [auxConst2_def, Real.rpow_neg_one]; ring
      _ = auxConst2 ε * max C 0 / |r| ^ (1 - ε) := by
          rw [← Real.rpow_add hrpos, div_eq_mul_inv, ← Real.rpow_neg hrpos.le]; congr 2; ring
  have hI_div_meas : AEStronglyMeasurable (fun r : ℝ ↦ Complex.I / (r : ℂ)) volume :=
    (measurable_const.div Complex.measurable_ofReal).aestronglyMeasurable
  have hV_ne0 : ∀ᵐ r ∂volume, r ≠ (0 : ℝ) := by simp [ae_iff]
  have hV_meas : AEStronglyMeasurable (regularInvFourier f) volume :=
    (hI_div_meas.mul hw_cont.aestronglyMeasurable).congr
      (hV_ne0.mono fun r hr ↦ (regularInvFourier_of_ne_zero f hr).symm)
  have hV_Icc : ∀ R : ℝ, 0 ≤ R → IntegrableOn (regularInvFourier f) (Icc (-R) R) volume :=
    fun R hR ↦ by
      have hpos : IntegrableOn (fun r : ℝ ↦ |r| ^ (ε - 1)) (Ioc 0 R) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
          IntervalIntegrable (fun r : ℝ ↦ r ^ (ε - 1)) volume 0 R).1.congr_fun
          (fun r hr ↦ by dsimp only; rw [abs_of_pos hr.1]) measurableSet_Ioc
      have hneg : IntegrableOn (fun r : ℝ ↦ |r| ^ (ε - 1)) (Icc (-R) 0) volume := by
        rw [integrableOn_Icc_iff_integrableOn_Ioo, ← integrable_indicator_iff measurableSet_Ioo]
        have hpos_oo : Integrable ((Ioo 0 R).indicator fun r : ℝ ↦ |r| ^ (ε - 1)) volume :=
          (integrable_indicator_iff measurableSet_Ioo).mpr (hpos.mono_set Ioo_subset_Ioc_self)
        refine hpos_oo.comp_neg.congr (.of_forall fun r ↦ ?_)
        dsimp only; by_cases hr : r ∈ Ioo (-R) 0
        · rw [indicator_of_mem (⟨by linarith [hr.2], by linarith [hr.1]⟩ : -r ∈ Ioo 0 R),
            indicator_of_mem hr, abs_neg]
        · rw [indicator_of_notMem (fun hm : -r ∈ Ioo 0 R ↦
            hr ⟨by linarith [hm.2], by linarith [hm.1]⟩), indicator_of_notMem hr]
      have habs_int : IntegrableOn (fun r : ℝ ↦ |r| ^ (ε - 1)) (Icc (-R) R) volume := by
        rw [← Icc_union_Ioc_eq_Icc (by linarith : -R ≤ 0) hR, integrableOn_union]
        exact ⟨hneg, hpos⟩
      refine (habs_int.const_mul (auxConst2 ε * max C 0)).mono' hV_meas.restrict ?_
      rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with r _
      by_cases hr : r = 0
      · subst hr; simp [Real.zero_rpow (by linarith : ε - 1 ≠ 0)]
      · exact (hV_bound r hr).trans_eq (by
          rw [div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg r)]; congr 2; ring)
  have hV_loc : LocallyIntegrable (regularInvFourier f) volume := by
    rw [locallyIntegrable_iff]; intro K_set hK_comp
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
    refine (hV_Icc (max R 0) (le_max_right R 0)).mono_set (hR.trans ?_)
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact Icc_subset_Icc (neg_le_neg (le_max_left R 0)) (le_max_left R 0)
  have hV_mul_int : ∀ φ : 𝓢(ℝ, ℂ),
      Integrable (fun r : ℝ ↦ regularInvFourier f r * φ r) volume := fun φ ↦ by
    rw [← integrableOn_univ, ← compl_union_self (Icc (-1 : ℝ) 1), union_comm, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine ((hV_Icc 1 zero_le_one).norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
        (hV_meas.restrict.mul φ.continuous.aestronglyMeasurable.restrict) ?_
      rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with r _
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ r) (norm_nonneg _)
    · refine (φ.integrable.integrableOn.norm.const_mul (auxConst2 ε * max C 0)).mono'
        (hV_meas.restrict.mul φ.continuous.aestronglyMeasurable.restrict) ?_
      rw [ae_restrict_iff' measurableSet_Icc.compl]; filter_upwards with r hr
      have hr1 : 1 < |r| := not_le.mp fun hle ↦ hr (abs_le.mp hle)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((hV_bound r (abs_ne_zero.mp (by linarith))).trans ?_)
        (norm_nonneg _)
      exact div_le_self (mul_nonneg (auxConst2_nonneg hε₀ hε₁) (le_max_right C 0))
        (Real.one_le_rpow hr1.le (by linarith))
  refine ⟨?_, hV_cont, hV_bound⟩
  rw [isRegularInvFourier_iff]
  refine ⟨hV_loc, hV_mul_int, fun φ ↦ ?_⟩
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  let Sn : ℕ → Set ℝ := fun n ↦ Iic (-δ n) ∪ Ici (δ n)
  have hSn_meas : ∀ n : ℕ, MeasurableSet (Sn n) := fun _ ↦ measurableSet_Iic.union measurableSet_Ici
  let C_φ : ℝ := (∫ r : ℝ, ‖φ r‖) + 4 * SchwartzMap.seminorm ℝ 0 0 φ +
    2 * (∫ r : ℝ, ‖SchwartzMap.derivCLM ℝ ℂ φ r‖)
  let M_dom : ℝ := (max C 0 / ε) * ((Real.pi)⁻¹ * C_φ)
  have hstep_n : ∀ n : ℕ,
      ∫ r : ℝ, (Sn n).indicator (fun r ↦ regularInvFourier f r * φ r) r =
        ∫ p : ℝ, f p * invFourierLine ((Sn n).indicator φ) p := fun n ↦ by
    have hSn_sub : Sn n ⊆ {0}ᶜ := fun r hr h0 ↦ by
      subst h0; rcases hr with hr | hr <;> linarith [mem_Iic.mp hr, mem_Ici.mp hr, hδ_pos n]
    let ψn : ℝ → ℂ := (Sn n).indicator fun r ↦ (Complex.I / (r : ℂ)) * φ r
    have hψn_meas : AEStronglyMeasurable ψn volume :=
      (hI_div_meas.mul φ.continuous.aestronglyMeasurable).indicator (hSn_meas n)
    have hψn_int : Integrable ψn volume := by
      refine (φ.integrable.norm.const_mul (δ n)⁻¹).mono' hψn_meas (.of_forall fun r ↦ ?_)
      dsimp only [ψn]; by_cases hr : r ∈ Sn n
      · have habs : δ n ≤ |r| := by
          rcases hr with hr | hr <;> [exact le_trans (by linarith [mem_Iic.mp hr]) (neg_le_abs r);
            exact (mem_Ici.mp hr).trans (le_abs_self r)]
        rw [indicator_of_mem hr, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, one_div]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (hδ_pos n) habs) (norm_nonneg _)
      · rw [indicator_of_notMem hr, norm_zero]; positivity
    have hswap : ∫ r : ℝ, (Sn n).indicator (fun r ↦ regularInvFourier f r * φ r) r =
        ∫ p : ℝ, deriv f p * invFourierLine ψn p := by
      have hpt : (Sn n).indicator (fun r ↦ regularInvFourier f r * φ r) =
          fun r ↦ invFourierLine (deriv f) r * ψn r := funext fun r ↦ by
        dsimp only [ψn]; by_cases hr : r ∈ Sn n
        · rw [indicator_of_mem hr, indicator_of_mem hr, regularInvFourier_of_ne_zero f (hSn_sub hr)]
          ring
        · simp [indicator_of_notMem hr]
      rw [hpt]
      have hexp (a b : ℝ) : Complex.I * (a : ℂ) * (b : ℂ) = ((1 * a * b : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hexp' (a b : ℝ) : Complex.I * (b : ℂ) * (a : ℂ) = ((1 * a * b : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      calc ∫ r : ℝ, invFourierLine (deriv f) r * ψn r
          = (2 * Real.pi : ℂ)⁻¹ * ∫ r : ℝ,
              (∫ p : ℝ, Complex.exp (((1 * p * r : ℝ) : ℂ) * Complex.I) * deriv f p) * ψn r := by
            simp_rw [invFourierLine_def, hexp, mul_assoc, integral_const_mul]
        _ = ∫ p : ℝ, deriv f p * invFourierLine ψn p := by
            rw [integral_oscillatory_swap_aux 1 hdf_int hψn_int, ← integral_const_mul]
            refine integral_congr_ae (.of_forall fun p ↦ ?_)
            dsimp only; simp_rw [invFourierLine_def, hexp']; ring
    let hn : ℝ → ℂ := invFourierLine ψn
    have hhn_deriv : ∀ p : ℝ, HasDerivAt hn (-invFourierLine ((Sn n).indicator φ) p) p := fun p ↦ by
      let F : ℝ → ℝ → ℂ := fun q r ↦ Complex.exp (Complex.I * (r : ℂ) * (q : ℂ)) * ψn r
      let F' : ℝ → ℝ → ℂ := fun q r ↦
        -Complex.exp (Complex.I * (r : ℂ) * (q : ℂ)) * (Sn n).indicator φ r
      have hφn_int : Integrable ((Sn n).indicator φ) volume := φ.integrable.indicator (hSn_meas n)
      have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') univ_mem
        (.of_forall fun q ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hψn_meas)
        (hψn_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hψn_meas)
          (.of_forall fun r ↦ by
            rw [norm_mul, show Complex.I * (r : ℂ) * (p : ℂ) =
              ((r * p : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]))
        (((Continuous.aestronglyMeasurable (by fun_prop)).neg).mul hφn_int.1)
        (.of_forall fun r q _ ↦ by
          dsimp only [F']
          rw [neg_mul, norm_neg, norm_mul, show Complex.I * (r : ℂ) * (q : ℂ) =
            ((r * q : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
          by_cases hr : r ∈ Sn n <;> [rw [indicator_of_mem hr]; simp [indicator_of_notMem hr]])
        φ.integrable.norm (.of_forall fun r q _ ↦ by
          have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (r : ℂ) * (s : ℂ))
              (Complex.I * (r : ℂ)) q := by
            simpa [mul_one] using
              (Complex.ofRealCLM.hasDerivAt (x := q)).const_mul (Complex.I * (r : ℂ))
          refine (hd1.cexp.mul_const (ψn r)).congr_deriv ?_
          dsimp only [ψn, F']; by_cases hr : r ∈ Sn n
          · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hSn_sub hr)
            rw [indicator_of_mem hr, indicator_of_mem hr]
            calc Complex.exp (Complex.I * (r : ℂ) * (q : ℂ)) * (Complex.I * (r : ℂ)) *
                  (Complex.I / (r : ℂ) * φ r)
                = Complex.exp (Complex.I * (r : ℂ) * (q : ℂ)) *
                    (Complex.I * Complex.I * ((r : ℂ) / (r : ℂ))) * φ r := by ring
              _ = _ := by rw [div_self hr0, Complex.I_mul_I]; ring
          · simp [indicator_of_notMem hr])).2
      have hmul := hd_int.const_mul (2 * Real.pi : ℂ)⁻¹
      rw [show (fun q : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ r : ℝ, F q r) = hn from
        funext fun q ↦ (invFourierLine_def ψn q).symm] at hmul
      refine hmul.congr_deriv ?_
      rw [invFourierLine_def]
      have hneg : (∫ r : ℝ, F' p r) =
          -∫ r : ℝ, Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * (Sn n).indicator φ r := by
        dsimp only [F']; simp_rw [neg_mul]; exact integral_neg _
      rw [hneg]; ring
    have hgn_cont : Continuous (invFourierLine ((Sn n).indicator φ)) :=
      Continuous.invFourierLine_of_integrable (φ.integrable.indicator (hSn_meas n))
    have hhn_cont : Continuous hn := Continuous.invFourierLine_of_integrable hψn_int
    have hf_gn_int : Integrable (fun p : ℝ ↦ f p * invFourierLine ((Sn n).indicator φ) p) volume :=
      (integrable_of_norm_le_one_add_abs_rpow (C := M_dom) hε₀
        (hK.continuous.aestronglyMeasurable.mul hgn_cont.aestronglyMeasurable) fun p ↦ by
          change ‖f p * invFourierLine ((Sn n).indicator φ) p‖ ≤ _
          rw [norm_mul]
          calc ‖f p‖ * ‖invFourierLine ((Sn n).indicator φ) p‖
              ≤ ((max C 0 / ε) * (1 + |p|) ^ (-ε)) * ((Real.pi)⁻¹ * C_φ / (1 + |p|)) :=
                mul_le_mul (hf_decay p) (norm_invFourierLine_trunc_schwartz_le φ (hδ_pos n) p)
                  (norm_nonneg _) (by positivity)
            _ = M_dom * ((1 + |p|) ^ (-ε) * (1 + |p|) ^ (-1 : ℝ)) := by
                dsimp only [M_dom]; rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
            _ = M_dom / (1 + |p|) ^ (1 + ε) := by
                rw [← Real.rpow_add (by positivity), div_eq_mul_inv,
                  ← Real.rpow_neg (by positivity)]; congr 2; ring).2.1
    have hibp : ∀ R : ℝ,
        ∫ p in (-R)..R, deriv f p * hn p =
          f R * hn R - f (-R) * hn (-R) +
            ∫ p in (-R)..R, f p * invFourierLine ((Sn n).indicator φ) p := fun R ↦ by
      have hac_f : AbsolutelyContinuousOnInterval f (-R) R :=
        hK.lipschitzOnWith.absolutelyContinuousOnInterval
      have hac_h : AbsolutelyContinuousOnInterval hn (-R) R :=
        hhn_cont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
          countable_empty (fun p _ ↦ hhn_deriv p) (hgn_cont.neg.intervalIntegrable (-R) R)
      have hae_f : ∀ᵐ p, p ∈ Set.uIoc (-R) R → HasDerivAt f (deriv f p) p := by
        filter_upwards [hac_f.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with p hp hm
        exact (hp (Set.uIoc_subset_uIcc hm)).hasDerivAt
      have hparts := hac_f.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hac_h hae_f
        (.of_forall fun p _ ↦ hhn_deriv p)
      simp_rw [mul_neg, intervalIntegral.integral_neg] at hparts
      linear_combination hparts
    let Mh : ℝ := (2 * Real.pi)⁻¹ * ∫ r : ℝ, ‖ψn r‖
    have hdh_int : Integrable (fun p : ℝ ↦ deriv f p * hn p) volume :=
      (hdf_int.norm.const_mul Mh).mono' (hdf_int.1.mul hhn_cont.aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_invFourierLine_le p) (norm_nonneg _))
    have hb_bdy (s : ℝ) : ‖f s * hn s‖ ≤ ‖f s‖ * Mh := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_invFourierLine_le s) (norm_nonneg _)
    have ht_bdy1 : Tendsto (fun R : ℝ ↦ f R * hn R) atTop (𝓝 0) :=
      squeeze_zero_norm hb_bdy (by simpa using hf_top.norm.mul_const Mh)
    have ht_bdy2 : Tendsto (fun R : ℝ ↦ f (-R) * hn (-R)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun R ↦ hb_bdy (-R))
        (by simpa using (hf_bot.comp tendsto_neg_atTop_atBot).norm.mul_const Mh)
    have hlim_rhs := (ht_bdy1.sub ht_bdy2).add
      (intervalIntegral_tendsto_integral hf_gn_int tendsto_neg_atTop_atBot tendsto_id)
    rw [sub_zero, zero_add] at hlim_rhs
    rw [hswap]
    exact tendsto_nhds_unique
      (intervalIntegral_tendsto_integral hdh_int tendsto_neg_atTop_atBot tendsto_id)
      (hlim_rhs.congr fun R ↦ (hibp R).symm)
  have hae_Sn : ∀ {g : ℝ → ℂ}, ∀ᵐ r ∂volume,
      Tendsto (fun n : ℕ ↦ (Sn n).indicator g r) atTop (𝓝 (g r)) := fun {g} ↦ by
    have h0 : ∀ᵐ r ∂volume, r ≠ (0 : ℝ) := by simp [ae_iff]
    refine h0.mono fun r hr0 ↦ tendsto_const_nhds.congr' ?_
    have hdiv : Tendsto (fun n : ℕ ↦ |r| * ((n : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (abs_pos.mpr hr0)
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    filter_upwards [hdiv.eventually_gt_atTop 1] with n hn
    have hle : δ n ≤ |r| := (inv_le_iff_one_le_mul₀ (by positivity)).mpr hn.le
    have hmem : r ∈ Sn n := by
      rcases le_or_gt 0 r with hr | hr
      · exact Or.inr (by rw [abs_of_nonneg hr] at hle; exact hle)
      · exact Or.inl (by rw [abs_of_neg hr] at hle; exact le_neg.mp hle)
    rw [indicator_of_mem hmem]
  have ht_lhs : Tendsto (fun n : ℕ ↦
      ∫ r : ℝ, (Sn n).indicator (fun r ↦ regularInvFourier f r * φ r) r) atTop
      (𝓝 (∫ r : ℝ, regularInvFourier f r * φ r)) :=
    tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖regularInvFourier f r * φ r‖)
      (.of_forall fun n ↦ (hV_mul_int φ).1.indicator (hSn_meas n))
      (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      (hV_mul_int φ).norm hae_Sn
  have hmaj_p : Integrable (fun p : ℝ ↦ M_dom / (1 + |p|) ^ (1 + ε)) volume := by
    refine ((integrable_one_add_abs_rpow hε₀).1.const_mul M_dom).congr (.of_forall fun p ↦ ?_)
    dsimp only; rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  have ht_rhs : Tendsto (fun n : ℕ ↦
      ∫ p : ℝ, f p * invFourierLine ((Sn n).indicator φ) p) atTop
      (𝓝 (∫ p : ℝ, f p * invFourierLine φ p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p ↦ M_dom / (1 + |p|) ^ (1 + ε))
      (.of_forall fun n ↦ hK.continuous.aestronglyMeasurable.mul
        (Continuous.invFourierLine_of_integrable
          (φ.integrable.indicator (hSn_meas n))).aestronglyMeasurable)
      (.of_forall fun n ↦ .of_forall fun p ↦ ?_) hmaj_p (.of_forall fun p ↦ ?_)
    · rw [norm_mul]
      calc ‖f p‖ * ‖invFourierLine ((Sn n).indicator φ) p‖
          ≤ ((max C 0 / ε) * (1 + |p|) ^ (-ε)) * ((Real.pi)⁻¹ * C_φ / (1 + |p|)) :=
            mul_le_mul (hf_decay p) (norm_invFourierLine_trunc_schwartz_le φ (hδ_pos n) p)
              (norm_nonneg _) (by positivity)
        _ = M_dom * ((1 + |p|) ^ (-ε) * (1 + |p|) ^ (-1 : ℝ)) := by
            dsimp only [M_dom]; rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
        _ = M_dom / (1 + |p|) ^ (1 + ε) := by
            rw [← Real.rpow_add (by positivity), div_eq_mul_inv,
              ← Real.rpow_neg (by positivity)]; congr 2; ring
    · have h_int : Tendsto (fun n : ℕ ↦
          ∫ r : ℝ, Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * (Sn n).indicator φ r) atTop
          (𝓝 (∫ r : ℝ, Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * φ r)) :=
        tendsto_integral_filter_of_dominated_convergence (fun r : ℝ ↦ ‖φ r‖)
          (.of_forall fun n ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
            (φ.integrable.indicator (hSn_meas n)).1)
          (.of_forall fun _ ↦ .of_forall fun r ↦ by
            rw [norm_mul, show Complex.I * (r : ℂ) * (p : ℂ) =
              ((r * p : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
            exact norm_indicator_le_norm_self _ _)
          φ.integrable.norm (hae_Sn.mono fun _ hr ↦ hr.const_mul _)
      have h_mul := (tendsto_const_nhds (x := f p)).mul (h_int.const_mul (2 * Real.pi : ℂ)⁻¹)
      simpa only [invFourierLine_def] using h_mul
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr fun n ↦ (hstep_n n).symm)

/-- Regular distributional inverse Fourier transform and `|r|^{-(1 - ε)}` singularity bound for a
Lipschitz function vanishing at `±∞` whose derivative decays like `(1 + |p|)^{-(1 + ε)}`. -/
theorem lemma_V_eps {ε C : ℝ} {f : ℝ → ℂ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hf_lip : ∃ K, LipschitzWith K f) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_bot : Tendsto f atBot (𝓝 0))
    (hf_deriv : ∀ p : ℝ, ‖deriv f p‖ ≤ C / (1 + |p|) ^ (1 + ε)) :
    IsRegularInvFourier f (regularInvFourier f) ∧
      ContinuousOn (regularInvFourier f) ({0}ᶜ) ∧
      ∃ C' ≥ 0, ∀ r : ℝ, r ≠ 0 → ‖regularInvFourier f r‖ ≤ C' / |r| ^ (1 - ε) := by
  obtain ⟨hreg, hcont, hbound⟩ := lemma_V_eps_quant hε₀ hε₁ hf_lip hf_top hf_bot hf_deriv
  exact ⟨hreg, hcont, auxConst2 ε * max C 0,
    mul_nonneg (auxConst2_nonneg hε₀ hε₁) (le_max_right C 0), hbound⟩

/-- Pointwise Fourier reconstruction `fourierLine V = f` for any continuous function `f` whose
regular inverse Fourier transform `V` is integrable on `ℝ`. -/
theorem IsRegularInvFourier.fourierLine_eq {f V : ℝ → ℂ}
    (hreg : IsRegularInvFourier f V) (hf_cont : Continuous f) (hV_int : Integrable V volume) :
    ∀ p : ℝ, fourierLine V p = f p := by
  rw [isRegularInvFourier_iff] at hreg; obtain ⟨_, _, hpair⟩ := hreg
  have hFV_cont : Continuous (fourierLine V) := by
    rw [funext (fourierLine_eq_fourier V)]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hV_int).comp (continuous_id.div_const _)
  have hae : fourierLine V =ᵐ[volume] f := by
    refine ae_eq_of_integral_contDiff_smul_eq hFV_cont.locallyIntegrable hf_cont.locallyIntegrable
      fun g hg_diff hg_supp ↦ ?_
    let ψ : 𝓢(ℝ, ℂ) := (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hg_diff.of_le (WithTop.coe_le_coe.mpr le_top)))
    have hψ : ∀ p : ℝ, ψ p = (g p : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _
    let φ : 𝓢(ℝ, ℂ) := fourierLineSchwartz ψ
    have hinv_φ : invFourierLine φ = ψ := by
      rw [← coe_invFourierLineSchwartz]
      exact congrArg DFunLike.coe (invFourierLineSchwartz_fourierLineSchwartz ψ)
    have hsmul (u : ℝ → ℂ) : (fun p : ℝ ↦ g p • u p) = fun p : ℝ ↦ u p * invFourierLine φ p := by
      funext p; rw [hinv_φ, hψ, Complex.real_smul, mul_comm]
    rw [hsmul (fourierLine V), hsmul f, ← hpair φ]
    symm
    calc ∫ r : ℝ, V r * φ r
        = ∫ r : ℝ, V r * ∫ p : ℝ, Complex.exp (((-1 * r * p : ℝ) : ℂ) * Complex.I) * ψ p := by
          refine integral_congr_ae (.of_forall fun r ↦ ?_)
          dsimp only [φ]; rw [fourierLineSchwartz_apply, fourierLine_def]
          congr 1; exact integral_congr_ae (.of_forall fun _ ↦
            by dsimp only; congr 2; push_cast; ring)
      _ = ∫ p : ℝ, fourierLine V p * invFourierLine φ p := by
          rw [(integral_oscillatory_swap_aux (-1) hV_int ψ.integrable).symm, hinv_φ]
          refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only; rw [fourierLine_def]
          congr 1; exact integral_congr_ae (.of_forall fun _ ↦
            by dsimp only; congr 2; push_cast; ring)
  exact congrFun ((Continuous.ae_eq_iff_eq volume hFV_cont hf_cont).mp hae)

/-- Pointwise Fourier reconstruction `fourierLine (regularInvFourier f) p = f p` when
`regularInvFourier f ∈ L¹(ℝ)`. -/
theorem fourierLine_regularInvFourier_eq {ε C : ℝ} {f : ℝ → ℂ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hf_lip : ∃ K, LipschitzWith K f) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_bot : Tendsto f atBot (𝓝 0))
    (hf_deriv : ∀ p : ℝ, ‖deriv f p‖ ≤ C / (1 + |p|) ^ (1 + ε))
    (hV_int : Integrable (regularInvFourier f) volume) (p : ℝ) :
    fourierLine (regularInvFourier f) p = f p := by
  obtain ⟨K, hK⟩ := hf_lip
  exact (lemma_V_eps_quant hε₀ hε₁ ⟨K, hK⟩ hf_top hf_bot hf_deriv).1.fourierLine_eq
    hK.continuous hV_int p

/-! ### Higher-Order Smoothness and Derivative Singularity Estimates -/

/-- Explicit inductive prefactor for higher-order derivative bounds on `regularInvFourier`. -/
noncomputable def auxConst3 : ℕ → ℝ → ℝ
  | 0, ε => auxConst2 ε
  | 1, ε => auxConst2 ε
  | m + 2, ε => ((2 * m + 3 : ℕ) : ℝ) * auxConst3 (m + 1) ε

/-- Nonnegativity of `auxConst3` for `0 < ε < 1`. -/
theorem auxConst3_nonneg (K : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 ≤ auxConst3 K ε := by
  induction K with
  | zero => exact auxConst2_nonneg hε₀ hε₁
  | succ k ih =>
    cases k with
    | zero => exact auxConst2_nonneg hε₀ hε₁
    | succ m => exact mul_nonneg (Nat.cast_nonneg _) ih

private lemma auxConst3_le_succ (m : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    auxConst3 (m + 1) ε ≤ auxConst3 (m + 2) ε :=
  le_mul_of_one_le_left (auxConst3_nonneg (m + 1) hε₀ hε₁) (by norm_cast; omega)

private lemma regularInvFourier_eq_pow_mul_invFourierLine_iteratedDeriv {M : ℕ} {ε C : ℝ}
    {f : ℝ → ℂ} (hM : 1 ≤ M) (hε : 0 < ε) (hf_smooth : ContDiff ℝ M f)
    (hf_deriv : ∀ k : ℕ, 1 ≤ k → k ≤ M → ∀ p : ℝ,
      ‖iteratedDeriv k f p‖ ≤ C / (1 + |p|) ^ ((k : ℝ) + ε))
    {r : ℝ} (hr : r ≠ 0) :
    regularInvFourier f r =
      (Complex.I / (r : ℂ)) ^ M * invFourierLine (iteratedDeriv M f) r := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · rw [pow_one, iteratedDeriv_one]; exact regularInvFourier_of_ne_zero f hr
    · have hm1 : 1 ≤ m := hm_pos
      rw [ih hm1 (hf_smooth.of_le (by exact_mod_cast Nat.le_succ m))
        (fun k hk1 hkm ↦ hf_deriv k hk1 (hkm.trans (Nat.le_succ m)))]
      let h : ℝ → ℂ := iteratedDeriv m f
      have hh_c1 : ContDiff ℝ 1 h :=
        contDiff_iteratedDeriv_of_add 1 m (by simpa [Nat.add_comm] using hf_smooth)
      have hdh_eq : deriv h = iteratedDeriv (m + 1) f :=
        (iteratedDeriv_succ (n := m) (f := f)).symm
      have hC0 : 0 ≤ C := by
        simpa using (norm_nonneg (iteratedDeriv 1 f 0)).trans (hf_deriv 1 le_rfl (by omega) 0)
      have hh_bound : ∀ p : ℝ, ‖h p‖ ≤ C / (1 + |p|) ^ (1 + ε) := fun p ↦
        (hf_deriv m hm1 (Nat.le_succ m) p).trans (div_le_div_of_nonneg_left hC0 (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
            (by linarith [(by exact_mod_cast hm1 : (1 : ℝ) ≤ m)])))
      have hdh_bound : ∀ p : ℝ, ‖deriv h p‖ ≤ C / (1 + |p|) ^ (1 + ε) := fun p ↦ by
        rw [hdh_eq]
        exact (hf_deriv (m + 1) (by omega) le_rfl p).trans
          (div_le_div_of_nonneg_left hC0 (by positivity) (Real.rpow_le_rpow_of_exponent_le
            (by linarith [abs_nonneg p])
            (by linarith [(by exact_mod_cast (by omega : 1 ≤ m + 1) : (1 : ℝ) ≤ (m + 1 : ℕ))])))
      obtain ⟨_, hh_int, _⟩ :=
        integrable_of_norm_le_one_add_abs_rpow hε hh_c1.continuous.aestronglyMeasurable hh_bound
      obtain ⟨_, hdh_int, _⟩ := integrable_of_norm_le_one_add_abs_rpow hε
        (measurable_deriv h).aestronglyMeasurable hdh_bound
      obtain ⟨hh_top, hh_bot⟩ := tendsto_zero_of_one_add_abs_rpow (by linarith) hh_bound
      let ϕ : ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * h p
      have hϕ_deriv : ∀ p : ℝ, HasDerivAt ϕ
          (Complex.I * (r : ℂ) * (Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * h p) +
            Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * deriv h p) p := fun p ↦ by
        have hd1 : HasDerivAt (fun q : ℝ ↦ Complex.I * (q : ℂ) * (r : ℂ))
            (Complex.I * (r : ℂ)) p := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := p)).const_mul Complex.I).mul_const (r : ℂ)
        exact (hd1.cexp.mul (hh_c1.differentiable one_ne_zero p).hasDerivAt).congr_deriv (by ring)
      have hftc : ∀ R : ℝ, ϕ R - ϕ (-R) =
          Complex.I * (r : ℂ) *
            (∫ p in (-R)..R, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * h p) +
            ∫ p in (-R)..R, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * deriv h p := fun R ↦ by
        have hi1 : IntervalIntegrable
            (fun p ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * h p) volume (-R) R :=
          (integrable_cexp_mul hh_int r).intervalIntegrable
        have hi2 : IntervalIntegrable
            (fun p ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * deriv h p) volume (-R) R :=
          (integrable_cexp_mul hdh_int r).intervalIntegrable
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hϕ_deriv p)
          ((hi1.const_mul (Complex.I * (r : ℂ))).add hi2)
        rw [intervalIntegral.integral_add (hi1.const_mul _) hi2,
          intervalIntegral.integral_const_mul] at heq
        exact heq.symm
      have ht_lhs : Tendsto (fun R : ℝ ↦ ϕ R - ϕ (-R)) atTop (𝓝 0) := by
        have hnorm_ϕ (s : ℝ) : ‖ϕ s‖ ≤ ‖h s‖ := by
          dsimp only [ϕ]
          rw [norm_mul, show Complex.I * (s : ℂ) * (r : ℂ) = ((s * r : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
        have ht1 : Tendsto (fun R : ℝ ↦ ϕ R) atTop (𝓝 0) :=
          squeeze_zero_norm hnorm_ϕ (by simpa using hh_top.norm)
        have ht2 : Tendsto (fun R : ℝ ↦ ϕ (-R)) atTop (𝓝 0) :=
          squeeze_zero_norm (fun R ↦ hnorm_ϕ (-R))
            (by simpa using (hh_bot.comp tendsto_neg_atTop_atBot).norm)
        simpa using ht1.sub ht2
      have hzero := tendsto_nhds_unique ht_lhs
        ((((intervalIntegral_tendsto_integral (integrable_cexp_mul hh_int r)
            tendsto_neg_atTop_atBot tendsto_id).const_mul _).add
          (intervalIntegral_tendsto_integral (integrable_cexp_mul hdh_int r)
            tendsto_neg_atTop_atBot tendsto_id)).congr fun R ↦ (hftc R).symm)
      have hinv_step : invFourierLine h r = (Complex.I / (r : ℂ)) * invFourierLine (deriv h) r := by
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
        rw [invFourierLine_def, invFourierLine_def, eq_neg_of_add_eq_zero_right hzero.symm]
        set I1 := ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * h p
        field_simp [hrC]; rw [Complex.I_sq]; ring
      rw [hinv_step, hdh_eq, pow_succ]; ring

private lemma hasDerivAt_invFourierLine_of_decay {ε B : ℝ} {h : ℝ → ℂ} (hε : 0 < ε)
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_bound : ∀ p : ℝ, ‖h p‖ ≤ B / (1 + |p|) ^ (2 + ε)) (r : ℝ) :
    HasDerivAt (invFourierLine h)
      (invFourierLine (fun p : ℝ ↦ Complex.I * (p : ℂ) * h p) r) r := by
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg (h 0)).trans (hh_bound 0)
  have hh_bound1 : ∀ p : ℝ, ‖h p‖ ≤ B / (1 + |p|) ^ (1 + ε) := fun p ↦
    (hh_bound p).trans (div_le_div_of_nonneg_left hB0 (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p]) (by linarith)))
  have hph_bound : ∀ p : ℝ, ‖Complex.I * (p : ℂ) * h p‖ ≤ B / (1 + |p|) ^ (1 + ε) := fun p ↦ by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_mul_div_one_add_abs_rpow_le p
      (by rw [show (1 + ε) + 1 = 2 + ε by ring]; exact hh_bound p)
  have hph_meas : AEStronglyMeasurable (fun p : ℝ ↦ Complex.I * (p : ℂ) * h p) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hh_meas
  obtain ⟨_, hh_int, _⟩ := integrable_of_norm_le_one_add_abs_rpow hε hh_meas hh_bound1
  obtain ⟨_, hph_int, _⟩ := integrable_of_norm_le_one_add_abs_rpow hε hph_meas hph_bound
  let F : ℝ → ℝ → ℂ := fun s p ↦ Complex.exp (Complex.I * (p : ℂ) * (s : ℂ)) * h p
  let F' : ℝ → ℝ → ℂ := fun s p ↦
    Complex.exp (Complex.I * (p : ℂ) * (s : ℂ)) * (Complex.I * (p : ℂ) * h p)
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') univ_mem
    (.of_forall fun s ↦ (integrable_cexp_mul hh_int s).1) (integrable_cexp_mul hh_int r)
    (integrable_cexp_mul hph_int r).1
    (.of_forall fun p s _ ↦ by
      rw [norm_mul, show Complex.I * (p : ℂ) * (s : ℂ) = ((p * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
    hph_int.norm (.of_forall fun p s _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (p : ℂ) * (t : ℂ))
          (Complex.I * (p : ℂ)) s := by
        simpa [mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (p : ℂ))
      exact (hd1.cexp.mul_const (h p)).congr_deriv (by ring))).2
  have hmul := hd_int.const_mul (2 * Real.pi : ℂ)⁻¹
  rw [show (fun s : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, F s p) = invFourierLine h from
    funext fun s ↦ (invFourierLine_def h s).symm] at hmul
  exact hmul.congr_deriv (invFourierLine_def _ r).symm

private lemma contDiff_invFourierLine_of_decay (m : ℕ) {ε B : ℝ} {h : ℝ → ℂ} (hε : 0 < ε)
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_bound : ∀ p : ℝ, ‖h p‖ ≤ B / (1 + |p|) ^ ((m : ℝ) + 1 + ε)) :
    ContDiff ℝ m (invFourierLine h) := by
  induction m generalizing h with
  | zero =>
    obtain ⟨_, hh_int, _⟩ :=
      integrable_of_norm_le_one_add_abs_rpow hε hh_meas (by simpa using hh_bound)
    exact contDiff_zero.mpr (Continuous.invFourierLine_of_integrable hh_int)
  | succ m ih =>
    have hB0 : 0 ≤ B := by simpa using (norm_nonneg (h 0)).trans (hh_bound 0)
    have hb2 : ∀ p : ℝ, ‖h p‖ ≤ B / (1 + |p|) ^ (2 + ε) := fun p ↦
      (hh_bound p).trans (div_le_div_of_nonneg_left hB0 (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
          (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])))
    have hderiv_at := hasDerivAt_invFourierLine_of_decay hε hh_meas hb2
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hderiv_at r).differentiableAt, fun hω ↦ absurd hω (by simp), ?_⟩
    rw [funext fun r ↦ (hderiv_at r).deriv]
    exact ih ((Continuous.aestronglyMeasurable (by fun_prop)).mul hh_meas) fun p ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_mul_div_one_add_abs_rpow_le p
        (by rw [show ((m : ℝ) + 1 + ε) + 1 = ((m + 1 : ℕ) : ℝ) + 1 + ε by push_cast; ring]
            exact hh_bound p)

private lemma iteratedDeriv_id_mul_deriv_eq (m : ℕ) {V : ℝ → ℂ} {x : ℝ}
    (hV : ContDiffAt ℝ (m + 1 : ℕ) V x) :
    iteratedDeriv m (fun s : ℝ ↦ (s : ℂ) * deriv V s) x =
      (x : ℂ) * iteratedDeriv (m + 1) V x + (m : ℂ) * iteratedDeriv m V x := by
  induction m generalizing x with
  | zero => simp [iteratedDeriv_one]
  | succ m ih =>
    have hev : iteratedDeriv m (fun s : ℝ ↦ (s : ℂ) * deriv V s) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (m + 1) V y + (m : ℂ) * iteratedDeriv m V y := by
      filter_upwards [hV.eventually (by simp)] with y hy
      exact ih (hy.of_le (by exact_mod_cast Nat.le_succ (m + 1)))
    have hd1 : DifferentiableAt ℝ (iteratedDeriv (m + 1) V) x :=
      (contDiffAt_iteratedDeriv_of_add 1 (m + 1)
        (by simpa [Nat.add_comm] using hV)).differentiableAt one_ne_zero
    have hd0 : DifferentiableAt ℝ (iteratedDeriv m V) x :=
      (contDiffAt_iteratedDeriv_of_add 1 m
        (hV.of_le (by exact_mod_cast (by omega : 1 + m ≤ m + 1 + 1)))).differentiableAt one_ne_zero
    have hd_prod : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (m + 1) V y)
        ((1 : ℂ) * iteratedDeriv (m + 1) V x +
          (x : ℂ) * deriv (iteratedDeriv (m + 1) V) x) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).mul hd1.hasDerivAt
    have hd_rhs : HasDerivAt
        (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (m + 1) V y + (m : ℂ) * iteratedDeriv m V y)
        ((1 : ℂ) * iteratedDeriv (m + 1) V x + (x : ℂ) * deriv (iteratedDeriv (m + 1) V) x +
          (m : ℂ) * deriv (iteratedDeriv m V) x) x :=
      hd_prod.add (hd0.hasDerivAt.const_mul (m : ℂ))
    rw [iteratedDeriv_succ, hev.deriv_eq, hd_rhs.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast; ring

private lemma iteratedDeriv_succ_id_mul_eq (m : ℕ) {f : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) :
    iteratedDeriv m (deriv (fun s : ℝ ↦ (s : ℂ) * f s)) x =
      (x : ℂ) * iteratedDeriv (m + 1) f x + ((m + 1 : ℕ) : ℂ) * iteratedDeriv m f x := by
  have hev_d : deriv (fun s : ℝ ↦ (s : ℂ) * f s) =ᶠ[𝓝 x] fun s : ℝ ↦ (s : ℂ) * deriv f s + f s := by
    filter_upwards [hf.eventually (by simp)] with y hy
    have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f s) ((1 : ℂ) * f y + (y : ℂ) * deriv f y) y :=
      (Complex.ofRealCLM.hasDerivAt (x := y)).mul (hy.differentiableAt (by positivity)).hasDerivAt
    rw [hd.deriv]; ring
  have hc1 : ContDiffAt ℝ m (fun s : ℝ ↦ (s : ℂ) * deriv f s) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.mul
      (by simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv_of_add m 1 hf)
  rw [hev_d.iteratedDeriv_eq m,
    iteratedDeriv_fun_add hc1 (hf.of_le (by exact_mod_cast Nat.le_succ m)),
    iteratedDeriv_id_mul_deriv_eq m hf]
  push_cast; ring

/-- Quantitative higher-order regularity and derivative bounds for `regularInvFourier f`. -/
theorem lemma_V_eps_high_order_quant {K : ℕ} {ε C : ℝ} {f : ℝ → ℂ}
    (hK : 1 ≤ K) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hf_smooth : ContDiff ℝ K f)
    (hf_top : Tendsto f atTop (𝓝 0)) (hf_bot : Tendsto f atBot (𝓝 0))
    (hf_deriv : ∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ p : ℝ,
      ‖iteratedDeriv k f p‖ ≤ C / (1 + |p|) ^ ((k : ℝ) + ε)) :
    IsRegularInvFourier f (regularInvFourier f) ∧
      ContDiffOn ℝ ((K - 1 : ℕ)) (regularInvFourier f) ({0}ᶜ) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ r : ℝ, r ≠ 0 →
        ‖iteratedDeriv (k - 1) (regularInvFourier f) r‖ ≤
          auxConst3 K ε * max C 0 / |r| ^ ((k : ℝ) - ε) := by
  have hcontDiff : ContDiffOn ℝ ((K - 1 : ℕ)) (regularInvFourier f) ({0}ᶜ) := by
    have h_inv : ContDiff ℝ (K - 1 : ℕ) (invFourierLine (iteratedDeriv K f)) :=
      contDiff_invFourierLine_of_decay (K - 1) hε₀
        (hf_smooth.continuous_iteratedDeriv K le_rfl).aestronglyMeasurable fun p ↦ by
          have hk_eq : ((K - 1 : ℕ) : ℝ) + 1 + ε = (K : ℝ) + ε := by
            have := Nat.sub_add_cancel hK
            exact_mod_cast congrArg (fun n : ℕ ↦ (n : ℝ) + ε) this
          rw [hk_eq]; exact hf_deriv K hK le_rfl p
    exact (((contDiffOn_I_div ((K - 1 : ℕ))).pow K).mul h_inv.contDiffOn).congr fun r hr ↦
      regularInvFourier_eq_pow_mul_invFourierLine_iteratedDeriv hK hε₀ hf_smooth hf_deriv hr
  induction K generalizing f C with
  | zero => omega
  | succ K' ih =>
    rcases eq_or_lt_of_le (Nat.zero_le K') with rfl | hK'_pos
    · have hd1_all : ∀ p : ℝ, ‖deriv f p‖ ≤ C / (1 + |p|) ^ (1 + ε) := fun p ↦ by
        simpa [iteratedDeriv_one] using hf_deriv 1 le_rfl le_rfl p
      let L_const : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
      have hf_lip : LipschitzWith L_const f := by
        refine lipschitzWith_of_nnNorm_deriv_le (hf_smooth.differentiable one_ne_zero) fun p ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, show (L_const : ℝ) = max C 0 from rfl]
        exact (hd1_all p).trans ((div_le_div_of_nonneg_right (le_max_left C 0)
          (by positivity)).trans (div_le_self (le_max_right C 0)
            (Real.one_le_rpow (by linarith [abs_nonneg p]) (by linarith))))
      obtain ⟨hreg, _, hb⟩ := lemma_V_eps_quant hε₀ hε₁ ⟨_, hf_lip⟩ hf_top hf_bot hd1_all
      refine ⟨hreg, hcontDiff, fun k hk1 hkK r hr ↦ ?_⟩
      obtain rfl : k = 1 := by omega
      simpa [iteratedDeriv_zero, auxConst3] using hb r hr
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK'_pos.ne'
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      obtain ⟨hreg, _, hb_f⟩ := ih hm1
        (hf_smooth.of_le (by exact_mod_cast Nat.le_succ (m + 1))) hf_top hf_bot
        (fun k hk1 hkm ↦ hf_deriv k hk1 (hkm.trans (Nat.le_succ (m + 1))))
        (hcontDiff.of_le (by exact_mod_cast Nat.le_succ m))
      let g : ℝ → ℂ := deriv (fun q : ℝ ↦ (q : ℂ) * f q)
      have hg_eq : ∀ p : ℝ, g p = f p + (p : ℂ) * deriv f p := fun p ↦ by
        dsimp only [g]
        have hd : HasDerivAt (fun q : ℝ ↦ (q : ℂ) * f q) ((1 : ℂ) * f p + (p : ℂ) * deriv f p) p :=
          (Complex.ofRealCLM.hasDerivAt (x := p)).mul
            (hf_smooth.differentiable (by positivity) p).hasDerivAt
        rw [hd.deriv]; ring
      have hg_smooth : ContDiff ℝ (m + 1 : ℕ) g := by
        simpa [g, iteratedDeriv_one] using
          contDiff_iteratedDeriv_of_add (m + 1) 1 (Complex.ofRealCLM.contDiff.mul hf_smooth)
      have hC0 : 0 ≤ C := by
        simpa using (norm_nonneg (iteratedDeriv 1 f 0)).trans (hf_deriv 1 le_rfl (by omega) 0)
      have hp_df_b : ∀ p : ℝ, ‖(p : ℂ) * deriv f p‖ ≤ max C 0 / (1 + |p|) ^ ε := fun p ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← iteratedDeriv_one]
        refine abs_mul_div_one_add_abs_rpow_le p ?_
        rw [max_eq_left hC0, show ε + 1 = (1 : ℝ) + ε by ring]
        simpa using hf_deriv 1 le_rfl (by omega) p
      obtain ⟨hpdf_top, hpdf_bot⟩ := tendsto_zero_of_one_add_abs_rpow hε₀ hp_df_b
      have hg_top : Tendsto g atTop (𝓝 0) := by rw [funext hg_eq]; simpa using hf_top.add hpdf_top
      have hg_bot : Tendsto g atBot (𝓝 0) := by rw [funext hg_eq]; simpa using hf_bot.add hpdf_bot
      let Cg : ℝ := ((m + 3 : ℕ) : ℝ) * max C 0
      have hg_deriv : ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → ∀ p : ℝ,
          ‖iteratedDeriv k g p‖ ≤ Cg / (1 + |p|) ^ ((k : ℝ) + ε) := fun k hk1 hkm p ↦ by
        rw [iteratedDeriv_succ_id_mul_eq k
          ((hf_smooth.of_le (by exact_mod_cast Nat.succ_le_succ hkm)).contDiffAt)]
        have ht1 : ‖(p : ℂ) * iteratedDeriv (k + 1) f p‖ ≤ max C 0 / (1 + |p|) ^ ((k : ℝ) + ε) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine abs_mul_div_one_add_abs_rpow_le p ?_
          rw [max_eq_left hC0, show ((k : ℝ) + ε) + 1 = ((k + 1 : ℕ) : ℝ) + ε by push_cast; ring]
          exact hf_deriv (k + 1) (by omega) (by omega) p
        have ht2 : ‖((k + 1 : ℕ) : ℂ) * iteratedDeriv k f p‖ ≤
            ((k + 1 : ℕ) : ℝ) * max C 0 / (1 + |p|) ^ ((k : ℝ) + ε) := by
          rw [norm_mul, Complex.norm_natCast, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (by rw [max_eq_left hC0]; exact hf_deriv k hk1 (by omega) p) (Nat.cast_nonneg _)
        calc ‖(p : ℂ) * iteratedDeriv (k + 1) f p + ((k + 1 : ℕ) : ℂ) * iteratedDeriv k f p‖
            ≤ max C 0 / (1 + |p|) ^ ((k : ℝ) + ε) +
                ((k + 1 : ℕ) : ℝ) * max C 0 / (1 + |p|) ^ ((k : ℝ) + ε) :=
              (norm_add_le _ _).trans (add_le_add ht1 ht2)
          _ = ((k + 2 : ℕ) : ℝ) * max C 0 / (1 + |p|) ^ ((k : ℝ) + ε) := by push_cast; ring
          _ ≤ Cg / (1 + |p|) ^ ((k : ℝ) + ε) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (by exact_mod_cast (by omega : k + 2 ≤ m + 3)) (le_max_right C 0)) (by positivity)
      have hg_cd : ContDiffOn ℝ (((m + 1) - 1 : ℕ)) (regularInvFourier g) ({0}ᶜ) := by
        have h_inv := contDiff_invFourierLine_of_decay m hε₀
          (hg_smooth.continuous_iteratedDeriv (m + 1) le_rfl).aestronglyMeasurable
          (fun p ↦ by simpa [add_assoc] using hg_deriv (m + 1) hm1 le_rfl p)
        exact (((contDiffOn_I_div m).pow (m + 1)).mul h_inv.contDiffOn).congr fun r hr ↦
          regularInvFourier_eq_pow_mul_invFourierLine_iteratedDeriv hm1 hε₀ hg_smooth hg_deriv hr
      obtain ⟨_, _, hb_g⟩ := ih hm1 hg_smooth hg_top hg_bot hg_deriv hg_cd
      have hW_eq : ∀ s : ℝ, s ≠ 0 →
          regularInvFourier g s = -(s : ℂ) * deriv (regularInvFourier f) s := fun s hs ↦ by
        have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
        have hV_eq2 : ∀ t : ℝ, t ≠ 0 →
            regularInvFourier f t = -((t : ℂ)⁻¹ ^ 2) * invFourierLine (iteratedDeriv 2 f) t :=
          fun t ht ↦ by
            rw [regularInvFourier_eq_pow_mul_invFourierLine_iteratedDeriv (M := 2) (by omega) hε₀
              (hf_smooth.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)))
              (fun k hk1 hk2 ↦ hf_deriv k hk1 (by omega)) ht, div_pow, Complex.I_sq, inv_pow,
              neg_div, one_div]
        have hev_V : regularInvFourier f =ᶠ[𝓝 s]
            fun t : ℝ ↦ -((t : ℂ)⁻¹ ^ 2) * invFourierLine (iteratedDeriv 2 f) t := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hs] with t ht using hV_eq2 t ht
        have hd_f2 := hasDerivAt_invFourierLine_of_decay hε₀
          (hf_smooth.continuous_iteratedDeriv 2
            (by exact_mod_cast (by omega : 2 ≤ m + 2))).aestronglyMeasurable
          (fun p ↦ by simpa using hf_deriv 2 (by omega) (by omega) p) s
        have hd_pow : HasDerivAt (fun t : ℝ ↦ -((t : ℂ)⁻¹ ^ 2)) (2 / (s : ℂ) ^ 3) s :=
          (hasDerivAt_inv_pow_complex 2 hs).neg.congr_deriv (by push_cast; field_simp [hsC])
        have hdg_eq : deriv g = fun p : ℝ ↦ 2 * deriv f p + (p : ℂ) * iteratedDeriv 2 f p := by
          funext p
          rw [← iteratedDeriv_one, iteratedDeriv_succ_id_mul_eq 1
            ((hf_smooth.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2))).contDiffAt),
            iteratedDeriv_one]; push_cast; ring
        have hf1_int := (integrable_of_norm_le_one_add_abs_rpow hε₀
          (measurable_deriv f).aestronglyMeasurable
          (fun p ↦ by simpa [iteratedDeriv_one] using hf_deriv 1 le_rfl (by omega) p)).2.1
        have hpf2_int : Integrable (fun p : ℝ ↦ (p : ℂ) * iteratedDeriv 2 f p) volume :=
          (integrable_of_norm_le_one_add_abs_rpow (C := max C 0) hε₀
            (Complex.continuous_ofReal.aestronglyMeasurable.mul
              (hf_smooth.continuous_iteratedDeriv 2
                (by exact_mod_cast (by omega : 2 ≤ m + 2))).aestronglyMeasurable)
            fun p ↦ by
              change ‖(p : ℂ) * iteratedDeriv 2 f p‖ ≤ _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              refine abs_mul_div_one_add_abs_rpow_le p ?_
              rw [max_eq_left hC0, show (1 + ε) + 1 = (2 : ℝ) + ε by ring]
              exact hf_deriv 2 (by omega) (by omega) p).2.1
        have hinv_f1 : invFourierLine (deriv f) s =
            (Complex.I / (s : ℂ)) * invFourierLine (iteratedDeriv 2 f) s := by
          have hv2 := (regularInvFourier_of_ne_zero f hs).symm.trans (hV_eq2 s hs)
          apply mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero hsC)
          rw [hv2]; field_simp [hsC]; rw [Complex.I_sq]; ring
        have hmul_deriv : deriv
              (fun t : ℝ ↦ -((t : ℂ)⁻¹ ^ 2) * invFourierLine (iteratedDeriv 2 f) t) s =
            (2 / (s : ℂ) ^ 3) * invFourierLine (iteratedDeriv 2 f) s +
              (-((s : ℂ)⁻¹ ^ 2)) *
                invFourierLine (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 f p) s :=
          (hd_pow.mul hd_f2).deriv
        rw [regularInvFourier_of_ne_zero g hs, hdg_eq,
          invFourierLine_add (hf1_int.const_mul 2) hpf2_int, invFourierLine_const_mul 2,
          hinv_f1, hev_V.deriv_eq, hmul_deriv]
        have hI_pull : invFourierLine (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 f p) s =
            Complex.I * invFourierLine (fun p : ℝ ↦ (p : ℂ) * iteratedDeriv 2 f p) s := by
          simpa [mul_assoc] using
            invFourierLine_const_mul Complex.I (fun p : ℝ ↦ (p : ℂ) * iteratedDeriv 2 f p) s
        rw [hI_pull]; field_simp [hsC]; ring_nf; rw [Complex.I_sq]; ring
      refine ⟨hreg, hcontDiff, fun k hk1 hkK r hr ↦ ?_⟩
      rcases lt_or_eq_of_le hkK with hk_lt | rfl
      · exact (hb_f k hk1 (by omega) r hr).trans (by gcongr; exact auxConst3_le_succ m hε₀ hε₁)
      · have hrpos : 0 < |r| := abs_pos.mpr hr
        have hev_W : regularInvFourier g =ᶠ[𝓝 r]
            fun s : ℝ ↦ -((s : ℂ) * deriv (regularInvFourier f) s) := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hr] with s hs; rw [hW_eq s hs, neg_mul]
        have hW_m : iteratedDeriv m (regularInvFourier g) r =
            -((r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier f) r +
              (m : ℂ) * iteratedDeriv m (regularInvFourier f) r) := by
          rw [hev_W.iteratedDeriv_eq m, iteratedDeriv_fun_neg,
            iteratedDeriv_id_mul_deriv_eq m
              (hcontDiff.contDiffAt (isOpen_compl_singleton.mem_nhds hr))]
        have hmul_eq : (r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier f) r =
            -iteratedDeriv m (regularInvFourier g) r -
              (m : ℂ) * iteratedDeriv m (regularInvFourier f) r := by linear_combination hW_m
        have hnorm_W : ‖iteratedDeriv m (regularInvFourier g) r‖ ≤
            auxConst3 (m + 1) ε * Cg / |r| ^ (((m + 1 : ℕ) : ℝ) - ε) := by
          have hbg := hb_g (m + 1) hm1 le_rfl r hr
          rw [max_eq_left (by dsimp only [Cg]; positivity : 0 ≤ Cg)] at hbg
          exact hbg
        have hnorm_Vm : ‖iteratedDeriv m (regularInvFourier f) r‖ ≤
            auxConst3 (m + 1) ε * max C 0 / |r| ^ (((m + 1 : ℕ) : ℝ) - ε) := by
          simpa using hb_f (m + 1) hm1 le_rfl r hr
        have hprod_le : |r| * ‖iteratedDeriv (m + 1) (regularInvFourier f) r‖ ≤
            auxConst3 (m + 2) ε * max C 0 / |r| ^ (((m + 1 : ℕ) : ℝ) - ε) := by
          rw [show |r| * ‖iteratedDeriv (m + 1) (regularInvFourier f) r‖ =
            ‖(r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier f) r‖ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs], hmul_eq]
          calc ‖-iteratedDeriv m (regularInvFourier g) r -
                  (m : ℂ) * iteratedDeriv m (regularInvFourier f) r‖
              ≤ ‖iteratedDeriv m (regularInvFourier g) r‖ +
                  (m : ℝ) * ‖iteratedDeriv m (regularInvFourier f) r‖ := by
                refine (norm_sub_le _ _).trans ?_; rw [norm_neg, norm_mul, Complex.norm_natCast]
            _ ≤ auxConst3 (m + 2) ε * max C 0 / |r| ^ (((m + 1 : ℕ) : ℝ) - ε) := by
                refine (add_le_add hnorm_W
                  (mul_le_mul_of_nonneg_left hnorm_Vm (Nat.cast_nonneg m))).trans_eq ?_
                dsimp only [Cg]
                change _ = ((2 * m + 3 : ℕ) : ℝ) * auxConst3 (m + 1) ε * max C 0 / _
                push_cast; ring
        have hdiv := (le_div_iff₀' hrpos).mpr hprod_le
        refine (by simpa using hdiv :
          ‖iteratedDeriv ((m + 2) - 1) (regularInvFourier f) r‖ ≤ _).trans_eq ?_
        have hrpow_mul : |r| ^ ((m : ℝ) + 1 - ε) * |r| =
            |r| ^ (((m.succ + 1 : ℕ) : ℝ) - ε) := by
          calc |r| ^ ((m : ℝ) + 1 - ε) * |r|
              = |r| ^ ((m : ℝ) + 1 - ε) * |r| ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = |r| ^ (((m.succ + 1 : ℕ) : ℝ) - ε) := by
                rw [← Real.rpow_add hrpos]; congr 1; push_cast; ring
        rw [div_div, hrpow_mul]

/-- Smoothness of `regularInvFourier f` on `ℝ \ {0}` up to order `K - 1` and singularity estimates
`|∂^{k - 1} V(r)| ≤ C' / |r|^{k - ε}` (`1 ≤ k ≤ K`). -/
theorem lemma_V_eps_high_order {K : ℕ} {ε C : ℝ} {f : ℝ → ℂ}
    (hK : 1 ≤ K) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hf_smooth : ContDiff ℝ K f)
    (hf_top : Tendsto f atTop (𝓝 0)) (hf_bot : Tendsto f atBot (𝓝 0))
    (hf_deriv : ∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ p : ℝ,
      ‖iteratedDeriv k f p‖ ≤ C / (1 + |p|) ^ ((k : ℝ) + ε)) :
    IsRegularInvFourier f (regularInvFourier f) ∧
      ContDiffOn ℝ ((K - 1 : ℕ)) (regularInvFourier f) ({0}ᶜ) ∧
      ∃ C' ≥ 0, ∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ r : ℝ, r ≠ 0 →
        ‖iteratedDeriv (k - 1) (regularInvFourier f) r‖ ≤ C' / |r| ^ ((k : ℝ) - ε) := by
  obtain ⟨hreg, hcd, hb⟩ :=
    lemma_V_eps_high_order_quant hK hε₀ hε₁ hf_smooth hf_top hf_bot hf_deriv
  exact ⟨hreg, hcd, auxConst3 K ε * max C 0,
    mul_nonneg (auxConst3_nonneg K hε₀ hε₁) (le_max_right C 0), hb⟩

end Papers.arxiv_2410_20093
