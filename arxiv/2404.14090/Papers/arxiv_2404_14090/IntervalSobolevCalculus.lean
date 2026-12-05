module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Density
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# One-Dimensional `W^{1,1}((0, 1))` Calculus for Transport Equations on Metric Edges

This module develops the one-dimensional first-order Sobolev calculus on `(0, 1)` in Lean with
standard axioms for buffered transport flows with variable edge velocities `c_e ∈ W^{1,1}((0, 1))`:
continuous representatives `w11Rep` and endpoint traces `evalZeroL`, `evalOneL` with sharp `L¹`
bounds and the fundamental theorem of calculus; Banach-algebra multiplication `w11Mul` and
reciprocal `w11Inv` with uniform graph-norm equivalence; the weighted 1D Stampacchia positive-part
boundary identity; the transport ODE resolvent primitive `odeResolventW11` solving
`λ u - (c u)' = w` with integrating-factor and uniform `W^{1,1}` bounds; and boundary-prescribed
`W^{1,1}((0, 1))` density in `L¹((0, 1))` preserving nonnegativity.

## Main declarations

* `Papers.«arxiv-2404.14090».UnitIntervalW11`, `Papers.«arxiv-2404.14090».UnitIntervalL1`:
  canonical `W^{1,1}((0, 1))` and `L¹((0, 1))` spaces.
* `Papers.«arxiv-2404.14090».w11Rep`, `Papers.«arxiv-2404.14090».evalZeroL`,
  `Papers.«arxiv-2404.14090».evalOneL`, `Papers.«arxiv-2404.14090».abs_w11Rep_le`,
  `Papers.«arxiv-2404.14090».integral_gradient_eq_evalOne_sub_evalZero`: continuous representative,
  endpoint traces, supremum estimate, and fundamental theorem of calculus.
* `Papers.«arxiv-2404.14090».w11Mul`, `Papers.«arxiv-2404.14090».w11MulCLM`,
  `Papers.«arxiv-2404.14090».w11Inv`, `Papers.«arxiv-2404.14090».norm_w11Mul_le`,
  `Papers.«arxiv-2404.14090».norm_le_mul_value_add_gradient_w11Mul`: Banach-algebra product,
  reciprocal, and uniform graph-norm equivalence.
* `Papers.«arxiv-2404.14090».w11Rep_posPart_apply`,
  `Papers.«arxiv-2404.14090».integral_gradient_w11Mul_mul_pos_indicator`: positive-part trace and
  Stampacchia boundary identity.
* `Papers.«arxiv-2404.14090».odeExponentDeriv`, `Papers.«arxiv-2404.14090».odeExponent`,
  `Papers.«arxiv-2404.14090».w11Rep_mul_exp_odeExponent`,
  `Papers.«arxiv-2404.14090».odeResolventW11`, `Papers.«arxiv-2404.14090».odeResolventW11_ode`,
  `Papers.«arxiv-2404.14090».norm_odeResolventW11_le`: transport ODE resolvent primitive,
  integrating-factor identity, differential equation, endpoint formulas, and uniform norm estimate.
* `Papers.«arxiv-2404.14090».exists_unitIntervalW11_trace_and_l1_approx`,
  `Papers.«arxiv-2404.14090».exists_nonneg_unitIntervalW11_trace_and_l1_approx`:
  boundary-prescribed `W^{1,1}((0, 1))` density in `L¹((0, 1))` and its nonnegative refinement.

## Source correspondence

* Section 2 (`network_flow.tex`, lines 281--286) and Section 4 (`network_flow.tex`, lines 461--498):
  `W^{1,1}((0, 1))` embedding into `C([0, 1])`, velocity product `c_e u_e`, and endpoint traces.
* Lemma 4.3 (`\label{lemma:C-is-dispersive}`, lines 548--573): positive-part integration identity
  (`integral_gradient_w11Mul_mul_pos_indicator`).
* Lemma 4.5 (`\label{lemma:lambda-C-is-surjective}`, `\eqref{eq:resolvent-c}`, lines 597--638):
  `odeResolventW11`, endpoint formulas, exponent lower bounds, and uniform `W^{1,1}` bounds.
* Proposition 4.6 (`\label{proposition:well-posedness-of-network-flow-without-perturbation}`,
  lines 644--658) and Lemma 4.7 (`\label{lemma:functional-1-in-kernel-of-A}`, lines 662--678):
  prescribed-trace `W^{1,1}((0, 1))` density in `L¹((0, 1))` and divergence integral identity.
* Lemma 5.3 (`\label{lemma:characteristic-equation}`, lines 742--756): reciprocal `w11Inv`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2404_14090

/-! ### Section 1: Canonical carriers, continuous representative, and endpoint traces -/

/-- The first-order Sobolev space `W^{1,1}((0, 1))` on the open unit interval. -/
abbrev UnitIntervalW11 : Type :=
  TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1

/-- The Lebesgue space `L¹((0, 1))` on the open unit interval. -/
abbrev UnitIntervalL1 : Type :=
  MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Scoped finite-measure instance on the open unit interval carrier for `TauCeti.W1p.const`. -/
scoped instance instIsFiniteMeasureUnitIntervalOpens :
    IsFiniteMeasure (MeasureTheory.volume.restrict
      (((⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) : Set ℝ)) :=
  ⟨by simp⟩

private lemma zero_le_one_real : (0 : ℝ) ≤ 1 := zero_le_one
private def iccZero : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one_real⟩
private def iccOne : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one_real⟩

/-- Continuous linear map sending `u ∈ W^{1,1}((0, 1))` to its continuous representative on
`[0, 1]`. -/
def w11Rep : UnitIntervalW11 →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one

/-- Definitional unfolding of `w11Rep`. -/
theorem w11Rep_def : w11Rep = TauCeti.W1p.intervalRepresentativeL (p := 1) zero_lt_one := by
  rw [w11Rep]

/-- Continuous linear functional evaluating `w11Rep u` at `0`. -/
def evalZeroL : UnitIntervalW11 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨0, Set.left_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).comp w11Rep

/-- Definitional unfolding of `evalZeroL`. -/
theorem evalZeroL_def :
    evalZeroL = (ContinuousMap.evalCLM ℝ
      (⟨0, Set.left_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).comp w11Rep := by
  rw [evalZeroL]

/-- Pointwise evaluation of `evalZeroL` at `0 ∈ [0, 1]`. -/
@[simp, grind =]
theorem evalZeroL_apply (u : UnitIntervalW11) :
    evalZeroL u = w11Rep u ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ := by
  rw [evalZeroL, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]

/-- Continuous linear functional evaluating `w11Rep u` at `1`. -/
def evalOneL : UnitIntervalW11 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨1, Set.right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).comp w11Rep

/-- Definitional unfolding of `evalOneL`. -/
theorem evalOneL_def :
    evalOneL = (ContinuousMap.evalCLM ℝ
      (⟨1, Set.right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).comp w11Rep := by
  rw [evalOneL]

/-- Pointwise evaluation of `evalOneL` at `1 ∈ [0, 1]`. -/
@[simp, grind =]
theorem evalOneL_apply (u : UnitIntervalW11) :
    evalOneL u = w11Rep u ⟨1, Set.right_mem_Icc.2 zero_le_one⟩ := by
  rw [evalOneL, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]

/-- Almost everywhere on `(0, 1)`, `W1p.value u` agrees with `w11Rep u` extended via `projIcc`. -/
theorem value_ae_eq_w11Rep (u : UnitIntervalW11) :
    TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ w11Rep u (Set.projIcc 0 1 zero_le_one t) := by
  rw [w11Rep_def]; exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u

/-- Uniqueness characterization of `w11Rep u` by almost-everywhere agreement on `(0, 1)`. -/
theorem w11Rep_eq_iff (u : UnitIntervalW11) (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    w11Rep u = w ↔ TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ w (Set.projIcc 0 1 zero_le_one t) := by
  rw [w11Rep_def]; exact TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one u w

/-- The continuous representative map `w11Rep` is injective on `UnitIntervalW11`. -/
theorem w11Rep_injective : Function.Injective w11Rep := by
  rw [w11Rep_def]; exact TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one

/-- The continuous representative of a constant Sobolev class on `(0, 1)` is constant
on `[0, 1]`. -/
@[simp, grind =]
theorem w11Rep_const (c : ℝ) :
    w11Rep (TauCeti.W1p.const c) = ContinuousMap.const (Set.Icc (0 : ℝ) 1) c := by
  rw [w11Rep_def]; exact TauCeti.W1p.intervalRepresentativeL_const zero_lt_one c

/-- Pointwise evaluation of `w11Rep` on a constant Sobolev class. -/
@[grind =]
theorem w11Rep_const_apply (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    w11Rep (TauCeti.W1p.const c) x = c := by rw [w11Rep_const, ContinuousMap.const_apply]

/-- Left endpoint trace of a constant Sobolev class. -/
@[grind =]
theorem evalZeroL_const (c : ℝ) : evalZeroL (TauCeti.W1p.const c) = c := by simp

/-- Right endpoint trace of a constant Sobolev class. -/
@[grind =]
theorem evalOneL_const (c : ℝ) : evalOneL (TauCeti.W1p.const c) = c := by simp

/-- Absolute continuity of `w11Rep u` on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_w11Rep (u : UnitIntervalW11) :
    AbsolutelyContinuousOnInterval (fun t ↦ w11Rep u (Set.projIcc 0 1 zero_le_one t)) 0 1 := by
  rw [w11Rep_def]
  exact TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one u

/-- Almost everywhere on `(0, 1]`, `w11Rep u` has classical derivative `W1p.gradient u`. -/
theorem ae_hasDerivAt_w11Rep (u : UnitIntervalW11) :
    ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ w11Rep u (Set.projIcc 0 1 zero_le_one s))
        (TauCeti.W1p.gradient u t) t := by
  rw [w11Rep_def]; exact TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one u

/-- Sharp `L^\infty([0, 1])` bound for `u ∈ W^{1,1}((0, 1))` in terms of `‖u‖_{L¹}` and
`‖u'‖_{L¹}`. -/
theorem abs_w11Rep_le (u : UnitIntervalW11) (x : Set.Icc (0 : ℝ) 1) :
    |w11Rep u x| ≤ ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ := by
  simpa only [w11Rep_def, sub_zero, inv_one, one_mul] using
    TauCeti.W1p.abs_intervalRepresentativeL_le_one zero_lt_one u x

/-- Supremum norm bound `‖w11Rep u‖ ≤ ‖value u‖ + ‖gradient u‖`. -/
theorem norm_w11Rep_le_value_add_gradient (u : UnitIntervalW11) :
    ‖w11Rep u‖ ≤ ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ :=
  (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ Real.norm_eq_abs _ ▸ abs_w11Rep_le u x

/-- Left endpoint trace bound `|evalZeroL u| ≤ ‖value u‖ + ‖gradient u‖`. -/
theorem abs_evalZeroL_le (u : UnitIntervalW11) :
    |evalZeroL u| ≤ ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ :=
  evalZeroL_apply u ▸ abs_w11Rep_le u _

/-- Right endpoint trace bound `|evalOneL u| ≤ ‖value u‖ + ‖gradient u‖`. -/
theorem abs_evalOneL_le (u : UnitIntervalW11) :
    |evalOneL u| ≤ ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ :=
  evalOneL_apply u ▸ abs_w11Rep_le u _

private lemma unitIntervalL1_integrable (f : UnitIntervalL1) :
    IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := (Lp.memLp f).integrable le_rfl

private lemma integrableOn_abs_unitIntervalL1 (f : UnitIntervalL1) :
    IntegrableOn (fun x ↦ |f x|) (Set.Ioo (0 : ℝ) 1) volume := by
  rw [IntegrableOn]
  simpa only [Real.norm_eq_abs] using (unitIntervalL1_integrable f).norm

private lemma integral_abs_unitIntervalL1 (f : UnitIntervalL1) :
    ∫ x in Set.Ioo (0 : ℝ) 1, |f x| = ‖f‖ := by
  simpa only [Real.norm_eq_abs] using (L1.norm_eq_integral_norm f).symm

private lemma norm_value_add_norm_gradient_le_three_halves (u : UnitIntervalW11) :
    ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ ≤ (3 / 2 : ℝ) * ‖u‖ := by
  let J : TauCeti.Sobolev1JetLp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1 := u
  have hv : ‖TauCeti.W1p.value u‖ = ∫ x in Ioo (0 : ℝ) 1, ‖TauCeti.W1p.value u x‖ :=
    L1.norm_eq_integral_norm (TauCeti.W1p.value u)
  have hg : ‖TauCeti.W1p.gradient u‖ = ∫ x in Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient u x‖ :=
    L1.norm_eq_integral_norm (TauCeti.W1p.gradient u)
  have hJ : ‖u‖ = ∫ x in Ioo (0 : ℝ) 1, ‖J x‖ := L1.norm_eq_integral_norm J
  have hvi := (unitIntervalL1_integrable (TauCeti.W1p.value u)).norm
  have hgi := (unitIntervalL1_integrable (TauCeti.W1p.gradient u)).norm
  have hJi : Integrable (fun x ↦ ‖J x‖) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((Lp.memLp J).integrable le_rfl).norm
  rw [hv, hg, hJ, ← integral_add hvi hgi, ← integral_const_mul]
  refine integral_mono_ae (hvi.add hgi) (hJi.const_mul (3 / 2 : ℝ)) ?_
  filter_upwards [TauCeti.W1p.norm_apply_sq_ae u] with x hsq
  have hsq_le : (‖TauCeti.W1p.value u x‖ + ‖TauCeti.W1p.gradient u x‖) ^ 2 ≤
      ((3 / 2 : ℝ) * ‖J x‖) ^ 2 := by
    have hsq' : ‖J x‖ ^ 2 = ‖TauCeti.W1p.value u x‖ ^ 2 + ‖TauCeti.W1p.gradient u x‖ ^ 2 := hsq
    nlinarith [sq_nonneg (‖TauCeti.W1p.value u x‖ - ‖TauCeti.W1p.gradient u x‖), hsq']
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt

/-- Pointwise bound `|w11Rep u x| ≤ (3 / 2) * ‖u‖` for `u ∈ W^{1,1}((0, 1))`. -/
theorem abs_w11Rep_le_three_halves_mul_norm (u : UnitIntervalW11) (x : Set.Icc (0 : ℝ) 1) :
    |w11Rep u x| ≤ (3 / 2 : ℝ) * ‖u‖ :=
  (abs_w11Rep_le u x).trans (norm_value_add_norm_gradient_le_three_halves u)

/-- Supremum norm bound `‖w11Rep u‖ ≤ (3 / 2) * ‖u‖`. -/
theorem norm_w11Rep_le (u : UnitIntervalW11) : ‖w11Rep u‖ ≤ (3 / 2 : ℝ) * ‖u‖ :=
  (norm_w11Rep_le_value_add_gradient u).trans (norm_value_add_norm_gradient_le_three_halves u)

/-- Fundamental theorem of calculus between any two points of `[0, 1]` for `u ∈ W^{1,1}((0, 1))`. -/
theorem integral_gradient_eq_w11Rep_sub (u : UnitIntervalW11) (s t : Set.Icc (0 : ℝ) 1) :
    ∫ r in s.val..t.val, TauCeti.W1p.gradient u r = w11Rep u t - w11Rep u s := by
  rw [w11Rep_def]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u s t

/-- Fundamental theorem of calculus on `(0, 1)`: `∫_0^1 u'(x) dx = evalOneL u - evalZeroL u`. -/
theorem integral_gradient_eq_evalOne_sub_evalZero (u : UnitIntervalW11) :
    ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u x = evalOneL u - evalZeroL u := by
  have h := integral_gradient_eq_w11Rep_sub u iccZero iccOne
  dsimp only [iccZero, iccOne] at h
  rwa [← evalZeroL_apply, ← evalOneL_apply, intervalIntegral.integral_of_le zero_le_one_real,
    integral_Ioc_eq_integral_Ioo] at h

/-- Compactness of the canonical embedding `W^{1,1}((0, 1)) → L¹((0, 1))`. -/
theorem isCompactOperator_unitIntervalValueL :
    IsCompactOperator (TauCeti.W1p.valueL : UnitIntervalW11 →L[ℝ] UnitIntervalL1) :=
  TauCeti.W1p.isCompactOperator_valueL_interval ENNReal.one_ne_top zero_lt_one

/-! ### Section 2: AC constructor, Banach-algebra product `w11Mul`, and reciprocal `w11Inv` -/

private lemma integral_const_Ioo_zero_one (C : ℝ) : ∫ _x in Set.Ioo (0 : ℝ) 1, C = C := by simp

private lemma integrableOn_mul_cont {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IntegrableOn (fun x ↦ f x * g (Set.projIcc 0 1 zero_le_one_real x))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have h : IntegrableOn (fun x ↦ g (Set.projIcc 0 1 zero_le_one_real x) * f x)
      (Set.Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn] at hf ⊢
    exact hf.bdd_mul (g.continuous.comp continuous_projIcc).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ g.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one_real x))
  exact h.congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo

private lemma norm_unitIntervalL1_le_integral {f : UnitIntervalL1} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume)
    (h : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), |f x| ≤ g x) :
    ‖f‖ ≤ ∫ x in Set.Ioo (0 : ℝ) 1, g x := by
  rw [L1.norm_eq_integral_norm]
  refine integral_mono_ae (unitIntervalL1_integrable f).norm hg ?_
  filter_upwards [h] with x hx; rwa [Real.norm_eq_abs]

private lemma norm_unitIntervalL1_le_of_ae_bound {f : UnitIntervalL1} {C : ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), |f x| ≤ C) : ‖f‖ ≤ C :=
  (norm_unitIntervalL1_le_integral
    (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)) h).trans_eq
    (integral_const_Ioo_zero_one C)

private lemma exists_w11_of_ac {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume)
    (hd : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt f (g t) t) :
    ∃ u : UnitIntervalW11,
      (∀ x : Set.Icc (0 : ℝ) 1, w11Rep u x = f x.1) ∧
      TauCeti.W1p.value u =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] f ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
  have hderiv_ae : deriv f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hd] with t ht hmem; exact (ht hmem).deriv
  obtain ⟨u, huv, hug⟩ := hf.exists_w1p_value_gradient_ae_eq
    ((memLp_one_iff_integrable.2 hg).ae_eq hderiv_ae.symm)
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    uIcc_of_le zero_le_one_real ▸ hf.continuousOn
  let wMap : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ f x.1, hf_cont.domRestrict⟩
  have hrep : w11Rep u = wMap := by
    apply (w11Rep_eq_iff u wMap).2
    filter_upwards [huv, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmem)]; exact ht
  exact ⟨u, fun x ↦ congrArg (fun m : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ m x) hrep,
    huv, hug.trans hderiv_ae⟩

private theorem exists_w11Mul (c u : UnitIntervalW11) :
    ∃ v : UnitIntervalW11,
      (∀ x : Set.Icc (0 : ℝ) 1, w11Rep v x = w11Rep c x * w11Rep u x) ∧
      TauCeti.W1p.value v =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x ↦ TauCeti.W1p.value c x * TauCeti.W1p.value u x) ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x ↦ TauCeti.W1p.gradient c x * TauCeti.W1p.value u x +
          TauCeti.W1p.value c x * TauCeti.W1p.gradient u x) := by
  let Fc : ℝ → ℝ := fun t ↦ w11Rep c (Set.projIcc 0 1 zero_le_one_real t)
  let Fu : ℝ → ℝ := fun t ↦ w11Rep u (Set.projIcc 0 1 zero_le_one_real t)
  let g : ℝ → ℝ := fun t ↦ TauCeti.W1p.gradient c t * Fu t + Fc t * TauCeti.W1p.gradient u t
  have hprod :=
    (absolutelyContinuousOnInterval_w11Rep c).fun_mul (absolutelyContinuousOnInterval_w11Rep u)
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_mul_cont (unitIntervalL1_integrable (TauCeti.W1p.gradient c)) (w11Rep u)).add
      ((integrableOn_mul_cont (unitIntervalL1_integrable (TauCeti.W1p.gradient u))
        (w11Rep c)).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo)
  have hd : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt (fun s ↦ Fc s * Fu s) (g t) t := by
    filter_upwards [ae_hasDerivAt_w11Rep c, ae_hasDerivAt_w11Rep u] with t hdc hdu ht
    have huIoc : t ∈ Set.uIoc (0 : ℝ) 1 :=
      uIoc_of_le zero_le_one_real ▸ Set.Ioo_subset_Ioc_self ht
    exact (hdc huIoc).mul (hdu huIoc)
  obtain ⟨v, hvrep, hvval, hvgrad⟩ := exists_w11_of_ac hprod hg_int hd
  refine ⟨v, fun x ↦ by simpa only [Fc, Fu, Set.projIcc_of_mem zero_le_one_real x.2] using hvrep x,
    ?_, ?_⟩
  · filter_upwards [hvval, value_ae_eq_w11Rep c, value_ae_eq_w11Rep u] with t hvt hct hut
    rw [hvt, hct, hut]
  · filter_upwards [hvgrad, value_ae_eq_w11Rep c, value_ae_eq_w11Rep u] with t hgt hct hut
    dsimp only [g] at hgt; rw [hgt, hct, hut]

/-- Pointwise Banach-algebra product `c * u` on `UnitIntervalW11`. -/
def w11Mul (c u : UnitIntervalW11) : UnitIntervalW11 := (exists_w11Mul c u).choose

/-- Pointwise evaluation of the continuous representative of `w11Mul c u`. -/
@[grind =]
theorem w11Rep_w11Mul_apply (c u : UnitIntervalW11) (x : Set.Icc (0 : ℝ) 1) :
    w11Rep (w11Mul c u) x = w11Rep c x * w11Rep u x := by
  rw [w11Mul]; exact (exists_w11Mul c u).choose_spec.1 x

/-- The continuous representative of `w11Mul c u` is `w11Rep c * w11Rep u`. -/
@[simp]
theorem w11Rep_w11Mul (c u : UnitIntervalW11) : w11Rep (w11Mul c u) = w11Rep c * w11Rep u := by
  ext x; exact w11Rep_w11Mul_apply c u x

/-- Left endpoint trace of `w11Mul c u`. -/
@[grind =]
theorem evalZeroL_w11Mul (c u : UnitIntervalW11) :
    evalZeroL (w11Mul c u) = evalZeroL c * evalZeroL u := by
  simp only [evalZeroL_apply, w11Rep_w11Mul_apply]

/-- Right endpoint trace of `w11Mul c u`. -/
@[grind =]
theorem evalOneL_w11Mul (c u : UnitIntervalW11) :
    evalOneL (w11Mul c u) = evalOneL c * evalOneL u := by
  simp only [evalOneL_apply, w11Rep_w11Mul_apply]

/-- Almost everywhere on `(0, 1)`, `W1p.value (w11Mul c u)` is the pointwise product of values. -/
theorem value_w11Mul_ae (c u : UnitIntervalW11) :
    TauCeti.W1p.value (w11Mul c u) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ TauCeti.W1p.value c x * TauCeti.W1p.value u x := by
  rw [w11Mul]; exact (exists_w11Mul c u).choose_spec.2.1

/-- Almost everywhere on `(0, 1)`, `W1p.gradient (w11Mul c u)` satisfies the Leibniz rule. -/
theorem gradient_w11Mul_ae (c u : UnitIntervalW11) :
    TauCeti.W1p.gradient (w11Mul c u) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ TauCeti.W1p.gradient c x * TauCeti.W1p.value u x +
        TauCeti.W1p.value c x * TauCeti.W1p.gradient u x := by
  rw [w11Mul]; exact (exists_w11Mul c u).choose_spec.2.2

/-- Commutativity of `w11Mul`. -/
theorem w11Mul_comm (c u : UnitIntervalW11) : w11Mul c u = w11Mul u c := by
  apply w11Rep_injective; ext x; simp [mul_comm]

/-- Associativity of `w11Mul`. -/
theorem w11Mul_assoc (a b c : UnitIntervalW11) :
    w11Mul (w11Mul a b) c = w11Mul a (w11Mul b c) := by
  apply w11Rep_injective; ext x; simp [mul_assoc]

/-- Right distributivity of `w11Mul` over addition. -/
@[simp]
theorem w11Mul_add (c u v : UnitIntervalW11) : w11Mul c (u + v) = w11Mul c u + w11Mul c v := by
  apply w11Rep_injective; ext x; simp [mul_add]

/-- Left distributivity of `w11Mul` over addition. -/
@[simp]
theorem add_w11Mul (a b u : UnitIntervalW11) : w11Mul (a + b) u = w11Mul a u + w11Mul b u := by
  apply w11Rep_injective; ext x; simp [add_mul]

/-- Right annihilation of `w11Mul` at zero. -/
@[simp]
theorem w11Mul_zero (c : UnitIntervalW11) : w11Mul c 0 = 0 := by
  apply w11Rep_injective; ext x; simp

/-- Left annihilation of `w11Mul` at zero. -/
@[simp]
theorem zero_w11Mul (u : UnitIntervalW11) : w11Mul 0 u = 0 := by
  apply w11Rep_injective; ext x; simp

/-- Scalar homogeneity of `w11Mul` in the right factor. -/
@[simp]
theorem w11Mul_smul (c : UnitIntervalW11) (r : ℝ) (u : UnitIntervalW11) :
    w11Mul c (r • u) = r • w11Mul c u := by apply w11Rep_injective; ext x; simp

/-- Scalar homogeneity of `w11Mul` in the left factor. -/
@[simp]
theorem smul_w11Mul (r : ℝ) (c u : UnitIntervalW11) :
    w11Mul (r • c) u = r • w11Mul c u := by apply w11Rep_injective; ext x; simp

/-- Right distributivity of `w11Mul` over subtraction. -/
theorem w11Mul_sub (c u v : UnitIntervalW11) : w11Mul c (u - v) = w11Mul c u - w11Mul c v := by
  rw [sub_eq_add_neg, w11Mul_add, ← neg_one_smul ℝ v, w11Mul_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Left distributivity of `w11Mul` over subtraction. -/
theorem sub_w11Mul (a b u : UnitIntervalW11) : w11Mul (a - b) u = w11Mul a u - w11Mul b u := by
  rw [w11Mul_comm, w11Mul_sub, w11Mul_comm u a, w11Mul_comm u b]

/-- Multiplication on the right by a constant Sobolev class equals scalar multiplication. -/
@[simp]
theorem w11Mul_const (u : UnitIntervalW11) (r : ℝ) : w11Mul u (TauCeti.W1p.const r) = r • u := by
  apply w11Rep_injective; ext x; simp [mul_comm]

/-- Multiplication on the left by a constant Sobolev class equals scalar multiplication. -/
@[simp]
theorem const_w11Mul (r : ℝ) (u : UnitIntervalW11) : w11Mul (TauCeti.W1p.const r) u = r • u := by
  apply w11Rep_injective; ext x; simp

/-- `TauCeti.W1p.const 1` is a right multiplicative identity for `w11Mul`. -/
theorem w11Mul_const_one (u : UnitIntervalW11) : w11Mul u (TauCeti.W1p.const 1) = u := by
  rw [w11Mul_const, one_smul]

/-- `TauCeti.W1p.const 1` is a left multiplicative identity for `w11Mul`. -/
theorem const_one_w11Mul (u : UnitIntervalW11) : w11Mul (TauCeti.W1p.const 1) u = u := by
  rw [const_w11Mul, one_smul]

/-- `L¹` bound for the value of `w11Mul c u` in terms of `‖w11Rep c‖` and `‖value u‖`. -/
theorem norm_value_w11Mul_le (c u : UnitIntervalW11) :
    ‖TauCeti.W1p.value (w11Mul c u)‖ ≤ ‖w11Rep c‖ * ‖TauCeti.W1p.value u‖ := by
  have hint := (integrableOn_abs_unitIntervalL1 (TauCeti.W1p.value u)).const_mul ‖w11Rep c‖
  refine (norm_unitIntervalL1_le_integral hint ?_).trans_eq ?_
  · filter_upwards [value_w11Mul_ae c u, value_ae_eq_w11Rep c] with x hmul hc
    rw [hmul, hc, abs_mul]
    exact mul_le_mul_of_nonneg_right ((w11Rep c).norm_coe_le_norm _) (abs_nonneg _)
  · rw [integral_const_mul, integral_abs_unitIntervalL1]

/-- `L¹` bound for the weak gradient of `w11Mul c u`. -/
theorem norm_gradient_w11Mul_le (c u : UnitIntervalW11) :
    ‖TauCeti.W1p.gradient (w11Mul c u)‖ ≤
      ‖TauCeti.W1p.gradient c‖ * ‖w11Rep u‖ + ‖w11Rep c‖ * ‖TauCeti.W1p.gradient u‖ := by
  have h1 := (integrableOn_abs_unitIntervalL1 (TauCeti.W1p.gradient c)).mul_const ‖w11Rep u‖
  have h2 := (integrableOn_abs_unitIntervalL1 (TauCeti.W1p.gradient u)).const_mul ‖w11Rep c‖
  have hsum : IntegrableOn
      (fun x ↦ |TauCeti.W1p.gradient c x| * ‖w11Rep u‖ + ‖w11Rep c‖ * |TauCeti.W1p.gradient u x|)
      (Set.Ioo (0 : ℝ) 1) volume := h1.add h2
  refine (norm_unitIntervalL1_le_integral hsum ?_).trans_eq ?_
  · filter_upwards [gradient_w11Mul_ae c u, value_ae_eq_w11Rep c, value_ae_eq_w11Rep u]
      with x hg hc hu
    rw [hg, hc, hu]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((w11Rep u).norm_coe_le_norm _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ((w11Rep c).norm_coe_le_norm _) (abs_nonneg _))
  · rw [integral_add h1 h2, integral_mul_const, integral_const_mul,
      integral_abs_unitIntervalL1, integral_abs_unitIntervalL1]

/-- Uniform Banach-algebra norm estimate `‖w11Mul c u‖ ≤ 4 * ‖c‖ * ‖u‖` on `W^{1,1}((0, 1))`. -/
theorem norm_w11Mul_le (c u : UnitIntervalW11) : ‖w11Mul c u‖ ≤ 4 * ‖c‖ * ‖u‖ := by
  have h1 : ‖w11Rep c‖ * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) ≤
      ((3 / 2 : ℝ) * ‖c‖) * ((3 / 2 : ℝ) * ‖u‖) :=
    mul_le_mul (norm_w11Rep_le c) (norm_value_add_norm_gradient_le_three_halves u)
      (by positivity) (by positivity)
  have h2 : ‖TauCeti.W1p.gradient c‖ * ‖w11Rep u‖ ≤ ‖c‖ * ((3 / 2 : ℝ) * ‖u‖) :=
    mul_le_mul (TauCeti.W1p.norm_gradient_le c) (norm_w11Rep_le u)
      (norm_nonneg _) (norm_nonneg _)
  linarith [TauCeti.W1p.norm_le_norm_value_add_norm_gradient (w11Mul c u),
    norm_value_w11Mul_le c u, norm_gradient_w11Mul_le c u,
    mul_nonneg (norm_nonneg c) (norm_nonneg u)]

/-- Left multiplication by `c ∈ W^{1,1}((0, 1))` as a continuous linear operator on
`UnitIntervalW11`. -/
def w11MulCLM (c : UnitIntervalW11) : UnitIntervalW11 →L[ℝ] UnitIntervalW11 :=
  LinearMap.mkContinuous
    { toFun := w11Mul c
      map_add' := w11Mul_add c
      map_smul' := fun r u ↦ by simp only [RingHom.id_apply, w11Mul_smul] }
    (4 * ‖c‖) (norm_w11Mul_le c)

/-- Definitional evaluation of `w11MulCLM`. -/
@[simp, grind =]
theorem w11MulCLM_apply (c u : UnitIntervalW11) : w11MulCLM c u = w11Mul c u := by
  rw [w11MulCLM]; rfl

/-- Operator norm bound `‖w11MulCLM c‖ ≤ 4 * ‖c‖`. -/
theorem norm_w11MulCLM_le (c : UnitIntervalW11) : ‖w11MulCLM c‖ ≤ 4 * ‖c‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem exists_w11Inv (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) :
    ∃ v : UnitIntervalW11,
      (∀ x : Set.Icc (0 : ℝ) 1, w11Rep v x = (w11Rep c x)⁻¹) ∧
      TauCeti.W1p.value v =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x ↦ (TauCeti.W1p.value c x)⁻¹) ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x ↦ -TauCeti.W1p.gradient c x / (TauCeti.W1p.value c x) ^ 2) := by
  let Fc : ℝ → ℝ := fun t ↦ w11Rep c (Set.projIcc 0 1 zero_le_one_real t)
  have hFc_ne : ∀ t : ℝ, Fc t ≠ 0 := fun _ ↦ (hc _).ne'
  have hinv_ac := (absolutelyContinuousOnInterval_w11Rep c).inv fun t _ ↦ hFc_ne t
  let g : ℝ → ℝ := fun t ↦ -TauCeti.W1p.gradient c t / (Fc t) ^ 2
  let invSq : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ ((w11Rep c x) ^ 2)⁻¹,
      ((w11Rep c).continuous.pow 2).inv₀ fun x ↦ pow_ne_zero 2 (hc x).ne'⟩
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_mul_cont (unitIntervalL1_integrable (TauCeti.W1p.gradient c)).neg invSq).congr_fun
      (fun _ _ ↦ by simp [g, invSq, Fc, div_eq_mul_inv]) measurableSet_Ioo
  have hd : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt (fun s ↦ (Fc s)⁻¹) (g t) t := by
    filter_upwards [ae_hasDerivAt_w11Rep c] with t hdc ht
    exact (hdc (uIoc_of_le zero_le_one_real ▸ Set.Ioo_subset_Ioc_self ht)).inv (hFc_ne t)
  obtain ⟨v, hvrep, hvval, hvgrad⟩ := exists_w11_of_ac hinv_ac hg_int hd
  refine ⟨v, fun x ↦ by
      simpa only [Fc, Pi.inv_apply, Set.projIcc_of_mem zero_le_one_real x.2] using hvrep x,
    ?_, ?_⟩
  · filter_upwards [hvval, value_ae_eq_w11Rep c] with t hvt hct
    rw [hvt, Pi.inv_apply, hct]
  · filter_upwards [hvgrad, value_ae_eq_w11Rep c] with t hgt hct
    dsimp only [g] at hgt; rw [hgt, hct]

/-- Reciprocal `c⁻¹ ∈ W^{1,1}((0, 1))` of a strictly positive Sobolev class `c`. -/
def w11Inv (c : UnitIntervalW11) (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) :
    UnitIntervalW11 := (exists_w11Inv c hc).choose

/-- Pointwise evaluation of the continuous representative of `w11Inv c hc`. -/
@[simp, grind =]
theorem w11Rep_w11Inv_apply (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (x : Set.Icc (0 : ℝ) 1) :
    w11Rep (w11Inv c hc) x = (w11Rep c x)⁻¹ := by
  rw [w11Inv]; exact (exists_w11Inv c hc).choose_spec.1 x

/-- Left endpoint trace of `w11Inv c hc`. -/
@[grind =]
theorem evalZeroL_w11Inv (c : UnitIntervalW11) (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) :
    evalZeroL (w11Inv c hc) = (evalZeroL c)⁻¹ := by simp

/-- Right endpoint trace of `w11Inv c hc`. -/
@[grind =]
theorem evalOneL_w11Inv (c : UnitIntervalW11) (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) :
    evalOneL (w11Inv c hc) = (evalOneL c)⁻¹ := by simp

/-- Almost everywhere on `(0, 1)`, `W1p.value (w11Inv c hc)` is the pointwise reciprocal. -/
theorem value_w11Inv_ae (c : UnitIntervalW11) (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) :
    TauCeti.W1p.value (w11Inv c hc) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ (TauCeti.W1p.value c x)⁻¹ := by
  rw [w11Inv]; exact (exists_w11Inv c hc).choose_spec.2.1

/-- Almost everywhere on `(0, 1)`, `W1p.gradient (w11Inv c hc)` equals `-c' / c²`. -/
theorem gradient_w11Inv_ae (c : UnitIntervalW11) (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) :
    TauCeti.W1p.gradient (w11Inv c hc) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ -TauCeti.W1p.gradient c x / (TauCeti.W1p.value c x) ^ 2 := by
  rw [w11Inv]; exact (exists_w11Inv c hc).choose_spec.2.2

/-- Right inverse law `w11Mul c (w11Inv c hc) = const 1`. -/
@[simp]
theorem w11Mul_w11Inv (c : UnitIntervalW11) (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) :
    w11Mul c (w11Inv c hc) = TauCeti.W1p.const 1 := by
  apply w11Rep_injective; ext x; simp [(hc x).ne']

/-- Left inverse law `w11Mul (w11Inv c hc) c = const 1`. -/
@[simp]
theorem w11Inv_w11Mul (c : UnitIntervalW11) (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) :
    w11Mul (w11Inv c hc) c = TauCeti.W1p.const 1 := by rw [w11Mul_comm, w11Mul_w11Inv]

/-- Left cancellation of `w11Mul c` by `w11Inv c hc`. -/
@[simp]
theorem w11Mul_w11Inv_cancel_left (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (u : UnitIntervalW11) :
    w11Mul (w11Inv c hc) (w11Mul c u) = u := by
  rw [← w11Mul_assoc, w11Inv_w11Mul, const_one_w11Mul]

/-- Right cancellation of `w11Mul (w11Inv c hc)` by `c`. -/
@[simp]
theorem w11Mul_w11Inv_cancel_right (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (u : UnitIntervalW11) :
    w11Mul c (w11Mul (w11Inv c hc) u) = u := by
  rw [← w11Mul_assoc, w11Mul_w11Inv, const_one_w11Mul]

/-- Explicit `W^{1,1}` norm bound on `w11Inv c hc` when `w11Rep c ≥ cMin > 0`. -/
theorem norm_w11Inv_le {c : UnitIntervalW11} {cMin : ℝ} (hcMin_pos : 0 < cMin)
    (hcMin : ∀ x : Set.Icc (0 : ℝ) 1, cMin ≤ w11Rep c x) :
    ‖w11Inv c (fun x ↦ lt_of_lt_of_le hcMin_pos (hcMin x))‖ ≤ cMin⁻¹ + (cMin ^ 2)⁻¹ * ‖c‖ := by
  let hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x := fun x ↦ lt_of_lt_of_le hcMin_pos (hcMin x)
  have hv : ‖TauCeti.W1p.value (w11Inv c hc)‖ ≤ cMin⁻¹ := by
    refine norm_unitIntervalL1_le_of_ae_bound ?_
    filter_upwards [value_w11Inv_ae c hc, value_ae_eq_w11Rep c] with x hx hcx
    rw [hx, hcx, abs_inv, abs_of_pos (hc _)]; exact inv_anti₀ hcMin_pos (hcMin _)
  have hg : ‖TauCeti.W1p.gradient (w11Inv c hc)‖ ≤ (cMin ^ 2)⁻¹ * ‖TauCeti.W1p.gradient c‖ := by
    have hint := (integrableOn_abs_unitIntervalL1 (TauCeti.W1p.gradient c)).const_mul (cMin ^ 2)⁻¹
    refine (norm_unitIntervalL1_le_integral hint ?_).trans_eq ?_
    · filter_upwards [gradient_w11Inv_ae c hc, value_ae_eq_w11Rep c] with x hxg hcx
      rw [hxg, hcx, abs_div, abs_neg, abs_pow, abs_of_pos (hc _), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hcMin_pos) (pow_le_pow_left₀ hcMin_pos.le (hcMin _) 2))
        (abs_nonneg _)
    · rw [integral_const_mul, integral_abs_unitIntervalL1]
  have hg' : (cMin ^ 2)⁻¹ * ‖TauCeti.W1p.gradient c‖ ≤ (cMin ^ 2)⁻¹ * ‖c‖ :=
    mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le c) (by positivity)
  linarith [TauCeti.W1p.norm_le_norm_value_add_norm_gradient (w11Inv c hc)]

/-- Uniform equivalence bound controlling `‖u‖_{W^{1,1}}` by `‖value u‖_{L¹} + ‖(c u)'‖_{L¹}` with
a constant depending only on `cMin` and an upper bound `M` on `‖c‖`. -/
theorem norm_le_mul_value_add_gradient_w11Mul {c : UnitIntervalW11} {cMin M : ℝ}
    (hcMin_pos : 0 < cMin) (hcMin : ∀ x : Set.Icc (0 : ℝ) 1, cMin ≤ w11Rep c x)
    (hcM : ‖c‖ ≤ M) (u : UnitIntervalW11) :
    ‖u‖ ≤ 4 * (cMin⁻¹ + (cMin ^ 2)⁻¹ * M) * (2 * M + 1) *
      (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul c u)‖) := by
  let hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x := fun x ↦ lt_of_lt_of_le hcMin_pos (hcMin x)
  have hM0 : 0 ≤ M := (norm_nonneg c).trans hcM
  have hinv : ‖w11Inv c hc‖ ≤ cMin⁻¹ + (cMin ^ 2)⁻¹ * M :=
    (norm_w11Inv_le hcMin_pos hcMin).trans (by gcongr)
  have hrc : ‖w11Rep c‖ ≤ 2 * M := by linarith [norm_w11Rep_le c, norm_nonneg c]
  have hv_mul := (norm_value_w11Mul_le c u).trans (mul_le_mul_of_nonneg_right hrc (norm_nonneg _))
  have hcu : ‖w11Mul c u‖ ≤
      (2 * M + 1) * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul c u)‖) := by
    nlinarith [TauCeti.W1p.norm_le_norm_value_add_norm_gradient (w11Mul c u),
      norm_nonneg (TauCeti.W1p.value u), norm_nonneg (TauCeti.W1p.gradient (w11Mul c u))]
  calc
    ‖u‖ = ‖w11Mul (w11Inv c hc) (w11Mul c u)‖ :=
      congrArg norm (w11Mul_w11Inv_cancel_left c hc u).symm
    _ ≤ 4 * ‖w11Inv c hc‖ * ‖w11Mul c u‖ := norm_w11Mul_le _ _
    _ ≤ 4 * (cMin⁻¹ + (cMin ^ 2)⁻¹ * M) *
          ((2 * M + 1) * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul c u)‖)) :=
      mul_le_mul (by linarith) hcu (norm_nonneg _) (by positivity)
    _ = 4 * (cMin⁻¹ + (cMin ^ 2)⁻¹ * M) * (2 * M + 1) *
          (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul c u)‖) := by ring

/-- Specialization of `norm_le_mul_value_add_gradient_w11Mul` with `M = ‖c‖`. -/
theorem norm_le_mul_value_add_gradient_w11Mul_self {c : UnitIntervalW11} {cMin : ℝ}
    (hcMin_pos : 0 < cMin) (hcMin : ∀ x : Set.Icc (0 : ℝ) 1, cMin ≤ w11Rep c x)
    (u : UnitIntervalW11) :
    ‖u‖ ≤ 4 * (cMin⁻¹ + (cMin ^ 2)⁻¹ * ‖c‖) * (2 * ‖c‖ + 1) *
      (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul c u)‖) :=
  norm_le_mul_value_add_gradient_w11Mul hcMin_pos hcMin le_rfl u

/-- Reverse uniform bound `‖value u‖ + ‖(c u)'‖ ≤ (4 * M + 1) * ‖u‖` when `‖c‖ ≤ M`. -/
theorem norm_value_add_gradient_w11Mul_le {c : UnitIntervalW11} {M : ℝ}
    (hcM : ‖c‖ ≤ M) (u : UnitIntervalW11) :
    ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul c u)‖ ≤ (4 * M + 1) * ‖u‖ := by
  have hc4 : 4 * ‖c‖ ≤ 4 * M := by linarith
  have hg := (TauCeti.W1p.norm_gradient_le _).trans
    ((norm_w11Mul_le c u).trans (mul_le_mul_of_nonneg_right hc4 (norm_nonneg u)))
  linarith [TauCeti.W1p.norm_value_le u]

/-! ### Section 3: Positive-part trace and 1D Stampacchia boundary identity -/

/-- Pointwise evaluation of the continuous representative of `TauCeti.W1p.posPart` on `[0, 1]`. -/
@[simp, grind =]
theorem w11Rep_posPart_apply (v : UnitIntervalW11) (x : Set.Icc (0 : ℝ) 1) :
    w11Rep (TauCeti.W1p.posPart ENNReal.one_ne_top v) x = max (w11Rep v x) 0 := by
  let wMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun y ↦ max (w11Rep v y) 0, (w11Rep v).continuous.max continuous_const⟩
  have heq : w11Rep (TauCeti.W1p.posPart ENNReal.one_ne_top v) = wMap := by
    apply (w11Rep_eq_iff _ wMap).2
    rw [TauCeti.W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value v), value_ae_eq_w11Rep v] with t hpos hv
    rw [hpos, hv]; rfl
  exact congrArg (fun m : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ m x) heq

/-- Left endpoint trace of `TauCeti.W1p.posPart`. -/
@[grind =]
theorem evalZeroL_posPart (v : UnitIntervalW11) :
    evalZeroL (TauCeti.W1p.posPart ENNReal.one_ne_top v) = max (evalZeroL v) 0 := by simp

/-- Right endpoint trace of `TauCeti.W1p.posPart`. -/
@[grind =]
theorem evalOneL_posPart (v : UnitIntervalW11) :
    evalOneL (TauCeti.W1p.posPart ENNReal.one_ne_top v) = max (evalOneL v) 0 := by simp

/-- Unweighted Stampacchia positive-part boundary identity on `(0, 1)`. -/
theorem integral_gradient_mul_pos_indicator (v : UnitIntervalW11) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
      TauCeti.W1p.gradient v x * (if 0 < TauCeti.W1p.value v x then (1 : ℝ) else 0) =
      max (evalOneL v) 0 - max (evalZeroL v) 0 := by
  have hftc := integral_gradient_eq_evalOne_sub_evalZero (TauCeti.W1p.posPart ENNReal.one_ne_top v)
  rw [evalOneL_posPart, evalZeroL_posPart] at hftc
  rw [← hftc]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.gradient_posPart_ae ENNReal.one_ne_top v] with x hx
  rw [hx]; by_cases hpos : 0 < TauCeti.W1p.value v x <;> simp [hpos]

/-- Weighted 1D Stampacchia positive-part boundary identity for `(c u)' · 1_{u > 0}` when
`w11Rep c` is strictly positive on `[0, 1]`. -/
theorem integral_gradient_w11Mul_mul_pos_indicator (c u : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
      TauCeti.W1p.gradient (w11Mul c u) x *
        (if 0 < TauCeti.W1p.value u x then (1 : ℝ) else 0) =
      max (evalOneL c * evalOneL u) 0 - max (evalZeroL c * evalZeroL u) 0 := by
  have h := integral_gradient_mul_pos_indicator (w11Mul c u)
  rw [evalOneL_w11Mul, evalZeroL_w11Mul] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [value_w11Mul_ae c u, value_ae_eq_w11Rep c] with x hmul hcx
  have hiff : 0 < TauCeti.W1p.value u x ↔ 0 < TauCeti.W1p.value (w11Mul c u) x := by
    rw [hmul]; exact (mul_pos_iff_of_pos_left (hcx ▸ hc _)).symm
  by_cases hu : 0 < TauCeti.W1p.value u x
  · rw [ite_eq_left_iff.2 (fun hn ↦ absurd hu hn),
      ite_eq_left_iff.2 (fun hn ↦ absurd (hiff.mp hu) hn)]
  · rw [ite_eq_right_iff.2 (fun hp ↦ absurd hp hu),
      ite_eq_right_iff.2 (fun hp ↦ absurd (hiff.mpr hp) hu)]

/-! ### Section 4: Transport ODE resolvent primitive and uniform bounds -/

/-- Logarithmic-transport integrand `d_{λ}(y) = (λ - c'(y)) / c(y)` extended via `Set.projIcc`. -/
def odeExponentDeriv (c : UnitIntervalW11) (lam y : ℝ) : ℝ :=
  (lam - TauCeti.W1p.gradient c y) / w11Rep c (Set.projIcc 0 1 zero_le_one y)

/-- Definitional formula for `odeExponentDeriv`. -/
theorem odeExponentDeriv_def (c : UnitIntervalW11) (lam y : ℝ) :
    odeExponentDeriv c lam y =
      (lam - TauCeti.W1p.gradient c y) / w11Rep c (Set.projIcc 0 1 zero_le_one y) := by
  rw [odeExponentDeriv]

/-- Primitive exponent `D_{λ}(x) = ∫_0^x d_{λ}(y) dy` of the transport equation. -/
def odeExponent (c : UnitIntervalW11) (lam x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, odeExponentDeriv c lam y

/-- Definitional formula for `odeExponent`. -/
theorem odeExponent_def (c : UnitIntervalW11) (lam x : ℝ) :
    odeExponent c lam x = ∫ y in (0 : ℝ)..x, odeExponentDeriv c lam y := by rw [odeExponent]

/-- At `x = 0`, the transport exponent `odeExponent c lam 0` vanishes. -/
@[simp, grind =]
theorem odeExponent_zero (c : UnitIntervalW11) (lam : ℝ) : odeExponent c lam 0 = 0 := by
  rw [odeExponent_def, intervalIntegral.integral_same]

private lemma integrableOn_odeExponentDeriv (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) :
    IntegrableOn (odeExponentDeriv c lam) (Set.Ioo (0 : ℝ) 1) volume := by
  let invC : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ (w11Rep c x)⁻¹, (w11Rep c).continuous.inv₀ fun x ↦ (hc x).ne'⟩
  have hnum := (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)).sub
    (unitIntervalL1_integrable (TauCeti.W1p.gradient c))
  exact (integrableOn_mul_cont hnum invC).congr_fun
    (fun _ _ ↦ by simp [odeExponentDeriv_def, invC, div_eq_mul_inv]) measurableSet_Ioo

private lemma intervalIntegrable_odeExponentDeriv (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) :
    IntervalIntegrable (odeExponentDeriv c lam) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_real).2
    (integrableOn_odeExponentDeriv c hc lam)

private lemma ac_odeExponent (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) :
    AbsolutelyContinuousOnInterval (odeExponent c lam) 0 1 :=
  ((intervalIntegrable_odeExponentDeriv c hc lam).absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc).congr fun x _ ↦ (odeExponent_def c lam x).symm

private lemma ae_hasDerivAt_odeExponent (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) :
    ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (odeExponent c lam) (odeExponentDeriv c lam x) x := by
  filter_upwards [(intervalIntegrable_odeExponentDeriv c hc lam).ae_hasDerivAt_integral]
    with x hx hxIoo
  exact (hx (uIcc_of_le zero_le_one_real ▸ Set.Ioo_subset_Icc_self hxIoo) 0
    left_mem_uIcc).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ odeExponent_def c lam t)

/-- Exact integrating-factor identity `c(x) e^{D_λ(x)} = c(0) exp(∫_0^x (λ / c(y)) dy)` for all
`x ∈ [0, 1]` when `w11Rep c > 0`. -/
theorem w11Rep_mul_exp_odeExponent (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    w11Rep c x * Real.exp (odeExponent c lam x.1) =
      evalZeroL c * Real.exp (∫ y in (0 : ℝ)..x.1,
        lam / w11Rep c (Set.projIcc 0 1 zero_le_one y)) := by
  let Fc : ℝ → ℝ := fun y ↦ w11Rep c (Set.projIcc 0 1 zero_le_one_real y)
  have hx_uIcc : x.1 ∈ Set.uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one_real]; exact x.2
  have hFc_ac : AbsolutelyContinuousOnInterval Fc 0 x.1 :=
    (absolutelyContinuousOnInterval_w11Rep c).mono (uIcc_subset_uIcc left_mem_uIcc hx_uIcc)
  have hne : ∀ y ∈ Set.uIcc (0 : ℝ) x.1, Fc y ≠ 0 := fun _ _ ↦ (hc _).ne'
  have hderiv : ∀ᵐ y, y ∈ Set.uIoc (0 : ℝ) x.1 → HasDerivAt Fc (TauCeti.W1p.gradient c y) y := by
    filter_upwards [ae_hasDerivAt_w11Rep c] with y hy hyIoc
    rw [uIoc_of_le x.2.1] at hyIoc
    exact hy (uIoc_of_le zero_le_one_real ▸ Set.Ioc_subset_Ioc_right x.2.2 hyIoc)
  have hlog := hFc_ac.integral_div_eq_log_sub_log hne hderiv
  have hint_c := hFc_ac.intervalIntegrable_div_of_ae_hasDerivAt hne hderiv
  have hint_lam : IntervalIntegrable (fun y ↦ lam / Fc y) volume 0 x.1 :=
    (continuous_const.div ((w11Rep c).continuous.comp continuous_projIcc)
      fun _ ↦ (hc _).ne').intervalIntegrable 0 x.1
  have hsplit : odeExponent c lam x.1 =
      (∫ y in (0 : ℝ)..x.1, lam / Fc y) - (Real.log (Fc x.1) - Real.log (Fc 0)) := by
    rw [odeExponent_def, show (fun y ↦ odeExponentDeriv c lam y) =
        fun y ↦ lam / Fc y - TauCeti.W1p.gradient c y / Fc y from
          funext fun y ↦ (odeExponentDeriv_def c lam y).trans (sub_div _ _ _),
      intervalIntegral.integral_sub hint_lam hint_c, hlog]
  have hFc_x : Fc x.1 = w11Rep c x := by simp [Fc, Set.projIcc_of_mem zero_le_one_real x.2]
  have hFc_0 : Fc 0 = evalZeroL c := by simp [Fc]
  have hc0_pos : 0 < evalZeroL c := evalZeroL_apply c ▸ hc _
  rw [hsplit, hFc_x, hFc_0, sub_sub_eq_add_sub, Real.exp_sub, Real.exp_add,
    Real.exp_log (hc x), Real.exp_log hc0_pos]
  have hcx_ne : w11Rep c x ≠ 0 := (hc x).ne'
  field_simp; rfl

private def odeResolventIntegrand (c : UnitIntervalW11) (lam : ℝ)
    (w : UnitIntervalL1) (y : ℝ) : ℝ :=
  (w y / w11Rep c (Set.projIcc 0 1 zero_le_one_real y)) * Real.exp (-odeExponent c lam y)

private lemma integrableOn_odeResolventIntegrand (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) (w : UnitIntervalL1) :
    IntegrableOn (odeResolventIntegrand c lam w) (Set.Ioo (0 : ℝ) 1) volume := by
  have hD_cont : ContinuousOn (odeExponent c lam) (Set.Icc (0 : ℝ) 1) :=
    uIcc_of_le zero_le_one_real ▸ (ac_odeExponent c hc lam).continuousOn
  let weightMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ (w11Rep c x)⁻¹ * Real.exp (-odeExponent c lam x.1),
      ((w11Rep c).continuous.inv₀ fun x ↦ (hc x).ne').mul
        (Real.continuous_exp.comp hD_cont.domRestrict.neg)⟩
  refine (integrableOn_mul_cont (unitIntervalL1_integrable w) weightMap).congr_fun
    (fun y hy ↦ ?_) measurableSet_Ioo
  simp only [odeResolventIntegrand, weightMap, ContinuousMap.coe_mk,
    Set.projIcc_of_mem zero_le_one_real (Set.Ioo_subset_Icc_self hy), div_eq_mul_inv, mul_assoc]

private lemma exists_odeResolventW11 (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) (w : UnitIntervalL1) (μ : ℝ) :
    ∃ u : UnitIntervalW11,
      (∀ x : Set.Icc (0 : ℝ) 1,
        w11Rep u x = Real.exp (odeExponent c lam x.1) * μ +
          Real.exp (odeExponent c lam x.1) * ∫ y in x.1..(1 : ℝ),
            (w y / w11Rep c (Set.projIcc 0 1 zero_le_one y)) * Real.exp (-odeExponent c lam y)) ∧
      TauCeti.W1p.value u =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x ↦ Real.exp (odeExponent c lam x) * μ +
          Real.exp (odeExponent c lam x) * ∫ y in x..(1 : ℝ), odeResolventIntegrand c lam w y) ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x ↦ ((Real.exp (odeExponent c lam x) * μ +
            Real.exp (odeExponent c lam x) *
              ∫ y in x..(1 : ℝ), odeResolventIntegrand c lam w y) *
          (lam - TauCeti.W1p.gradient c x) - w x) /
          w11Rep c (Set.projIcc 0 1 zero_le_one_real x)) := by
  let D : ℝ → ℝ := odeExponent c lam
  let E : ℝ → ℝ := fun x ↦ Real.exp (D x)
  let h : ℝ → ℝ := odeResolventIntegrand c lam w
  let J : ℝ → ℝ := fun x ↦ ∫ y in x..(1 : ℝ), h y
  let R : ℝ → ℝ := fun x ↦ E x * μ + E x * J x
  let Fc : ℝ → ℝ := fun x ↦ w11Rep c (Set.projIcc 0 1 zero_le_one_real x)
  let R' : ℝ → ℝ := fun x ↦ (R x * (lam - TauCeti.W1p.gradient c x) - w x) / Fc x
  have hE_ac : AbsolutelyContinuousOnInterval E 0 1 :=
    (ac_odeExponent c hc lam).comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦
      Real.contDiff_exp.contDiffAt
  have hh_int : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_real).2
      (integrableOn_odeResolventIntegrand c hc lam w)
  have hJ_eq : J = fun x ↦ -∫ y in (1 : ℝ)..x, h y :=
    funext fun x ↦ intervalIntegral.integral_symm 1 x
  have hJ_ac : AbsolutelyContinuousOnInterval J 0 1 := by
    rw [hJ_eq]
    exact (hh_int.absolutelyContinuousOnInterval_intervalIntegral' right_mem_uIcc).fun_neg
  have hR_ac : AbsolutelyContinuousOnInterval R 0 1 :=
    ((AbsolutelyContinuousOnInterval.const_mul μ hE_ac).congr fun x _ ↦
      mul_comm μ (E x)).fun_add (hE_ac.fun_mul hJ_ac)
  have hR'_int : IntegrableOn R' (Set.Ioo (0 : ℝ) 1) volume := by
    have hR_cont : ContinuousOn R (Set.Icc (0 : ℝ) 1) :=
      uIcc_of_le zero_le_one_real ▸ hR_ac.continuousOn
    let RMap : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ R x.1, hR_cont.domRestrict⟩
    let invC : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ (w11Rep c x)⁻¹, (w11Rep c).continuous.inv₀ fun x ↦ (hc x).ne'⟩
    have hlam_c : IntegrableOn (fun x ↦ lam - TauCeti.W1p.gradient c x)
        (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)).sub
        (unitIntervalL1_integrable (TauCeti.W1p.gradient c))
    have h1 : IntegrableOn
        (fun x ↦ RMap (Set.projIcc 0 1 zero_le_one_real x) * (lam - TauCeti.W1p.gradient c x))
        (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_mul_cont hlam_c RMap).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo
    have hnum : IntegrableOn
        (fun x ↦ RMap (Set.projIcc 0 1 zero_le_one_real x) *
          (lam - TauCeti.W1p.gradient c x) - w x) (Set.Ioo (0 : ℝ) 1) volume :=
      h1.sub (unitIntervalL1_integrable w)
    refine (integrableOn_mul_cont hnum invC).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    change (RMap (Set.projIcc 0 1 zero_le_one_real x) *
        (lam - TauCeti.W1p.gradient c x) - w x) *
        invC (Set.projIcc 0 1 zero_le_one_real x) = R' x
    simp only [R', RMap, invC, Fc, ContinuousMap.coe_mk,
      Set.projIcc_of_mem zero_le_one_real hxIcc, div_eq_mul_inv]
    rfl
  have hd : ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt R (R' x) x := by
    filter_upwards [ae_hasDerivAt_odeExponent c hc lam, hh_int.ae_hasDerivAt_integral]
      with x hDx hJx hxIoo
    have hxu : x ∈ Set.uIcc (0 : ℝ) 1 :=
      uIcc_of_le zero_le_one_real ▸ Set.Ioo_subset_Icc_self hxIoo
    have hdE : HasDerivAt E (E x * odeExponentDeriv c lam x) x :=
      (Real.hasDerivAt_exp (D x)).comp x (hDx hxIoo)
    have hdJ : HasDerivAt J (-h x) x := by rw [hJ_eq]; exact (hJx hxu 1 right_mem_uIcc).neg
    refine ((hdE.mul_const μ).add (hdE.mul hdJ)).congr_deriv ?_
    have hFc_ne : Fc x ≠ 0 := (hc _).ne'
    have hexp_cancel : E x * Real.exp (-D x) = 1 := by
      dsimp only [E]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [odeExponentDeriv_def]
    dsimp only [R', R, h, odeResolventIntegrand, Fc, D] at hexp_cancel ⊢
    calc
      E x * ((lam - TauCeti.W1p.gradient c x) / Fc x) * μ +
          (E x * ((lam - TauCeti.W1p.gradient c x) / Fc x) * J x +
            E x * -((w x / Fc x) * Real.exp (-D x)))
        = (E x * μ + E x * J x) * ((lam - TauCeti.W1p.gradient c x) / Fc x) -
            (w x / Fc x) * (E x * Real.exp (-D x)) := by ring
      _ = ((E x * μ + E x * J x) * (lam - TauCeti.W1p.gradient c x) - w x) / Fc x := by
        rw [hexp_cancel, mul_one]; field_simp
  exact exists_w11_of_ac hR_ac hR'_int hd

/-- The `W^{1,1}((0, 1))` transport ODE resolvent primitive solving `λ u - (c u)' = w` with right
endpoint parameter `μ`. -/
def odeResolventW11 (c : UnitIntervalW11) (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x)
    (lam : ℝ) (w : UnitIntervalL1) (μ : ℝ) : UnitIntervalW11 :=
  (exists_odeResolventW11 c hc lam w μ).choose

/-- Explicit formula for the continuous representative of `odeResolventW11` on `[0, 1]`. -/
@[simp, grind =]
theorem w11Rep_odeResolventW11_apply (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) (w : UnitIntervalL1) (μ : ℝ)
    (x : Set.Icc (0 : ℝ) 1) :
    w11Rep (odeResolventW11 c hc lam w μ) x =
      Real.exp (odeExponent c lam x.1) * μ +
        Real.exp (odeExponent c lam x.1) * ∫ y in x.1..(1 : ℝ),
          (w y / w11Rep c (Set.projIcc 0 1 zero_le_one y)) * Real.exp (-odeExponent c lam y) := by
  rw [odeResolventW11]; exact (exists_odeResolventW11 c hc lam w μ).choose_spec.1 x

private lemma value_odeResolventW11_ae (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) (w : UnitIntervalL1) (μ : ℝ) :
    TauCeti.W1p.value (odeResolventW11 c hc lam w μ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ Real.exp (odeExponent c lam x) * μ +
        Real.exp (odeExponent c lam x) * ∫ y in x..(1 : ℝ), odeResolventIntegrand c lam w y := by
  rw [odeResolventW11]; exact (exists_odeResolventW11 c hc lam w μ).choose_spec.2.1

private lemma gradient_odeResolventW11_ae (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) (w : UnitIntervalL1) (μ : ℝ) :
    TauCeti.W1p.gradient (odeResolventW11 c hc lam w μ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ ((Real.exp (odeExponent c lam x) * μ +
          Real.exp (odeExponent c lam x) *
            ∫ y in x..(1 : ℝ), odeResolventIntegrand c lam w y) *
        (lam - TauCeti.W1p.gradient c x) - w x) /
        w11Rep c (Set.projIcc 0 1 zero_le_one_real x) := by
  rw [odeResolventW11]; exact (exists_odeResolventW11 c hc lam w μ).choose_spec.2.2

/-- Differential equation `λ • value u - gradient (w11Mul c u) = w` in `UnitIntervalL1` satisfied
by `odeResolventW11`. -/
@[simp]
theorem odeResolventW11_ode (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) (w : UnitIntervalL1) (μ : ℝ) :
    lam • TauCeti.W1p.value (odeResolventW11 c hc lam w μ) -
      TauCeti.W1p.gradient (w11Mul c (odeResolventW11 c hc lam w μ)) = w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (lam • TauCeti.W1p.value (odeResolventW11 c hc lam w μ))
      (TauCeti.W1p.gradient (w11Mul c (odeResolventW11 c hc lam w μ))),
    Lp.coeFn_smul lam (TauCeti.W1p.value (odeResolventW11 c hc lam w μ)),
    gradient_w11Mul_ae c (odeResolventW11 c hc lam w μ), value_ae_eq_w11Rep c,
    value_odeResolventW11_ae c hc lam w μ, gradient_odeResolventW11_ae c hc lam w μ]
    with x hsub hsmul hgmul hcx huv hug
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hgmul, hcx, huv, hug]
  have hFc_ne : w11Rep c (Set.projIcc 0 1 zero_le_one_real x) ≠ 0 := (hc _).ne'
  field_simp; ring

/-- Right endpoint value `u(1) = exp(D_λ(1)) * μ` of `odeResolventW11`. -/
@[grind =]
theorem evalOneL_odeResolventW11 (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) (w : UnitIntervalL1) (μ : ℝ) :
    evalOneL (odeResolventW11 c hc lam w μ) = Real.exp (odeExponent c lam 1) * μ := by simp

/-- Left endpoint value `u(0) = μ + ∫_0^1 (w(y) / c(y)) exp(-D_λ(y)) dy` of `odeResolventW11`. -/
@[grind =]
theorem evalZeroL_odeResolventW11 (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) (w : UnitIntervalL1) (μ : ℝ) :
    evalZeroL (odeResolventW11 c hc lam w μ) =
      μ + ∫ y in (0 : ℝ)..1,
        (w y / w11Rep c (Set.projIcc 0 1 zero_le_one y)) * Real.exp (-odeExponent c lam y) := by
  simp

/-- Nonnegativity of `odeResolventW11` when `0 ≤ w` in `UnitIntervalL1` and `0 ≤ μ`. -/
theorem nonneg_odeResolventW11 (c : UnitIntervalW11)
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x) (lam : ℝ) {w : UnitIntervalL1} {μ : ℝ}
    (hw : 0 ≤ w) (hμ : 0 ≤ μ) :
    0 ≤ TauCeti.W1p.value (odeResolventW11 c hc lam w μ) ∧
      ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ w11Rep (odeResolventW11 c hc lam w μ) x := by
  have hrep : ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ w11Rep (odeResolventW11 c hc lam w μ) x := by
    intro x
    rw [w11Rep_odeResolventW11_apply]
    refine add_nonneg (mul_nonneg (Real.exp_nonneg _) hμ) (mul_nonneg (Real.exp_nonneg _) ?_)
    rw [intervalIntegral.integral_of_le x.2.2]
    have hw_ae := (ae_restrict_iff' measurableSet_Ioo).1 ((Lp.coeFn_nonneg w).2 hw)
    refine integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
    filter_upwards [hw_ae, volume.ae_ne (1 : ℝ)] with y hwy hy1 hyI
    exact mul_nonneg
      (div_nonneg (hwy ⟨lt_of_le_of_lt x.2.1 hyI.1, lt_of_le_of_ne hyI.2 hy1⟩) (hc _).le)
      (Real.exp_nonneg _)
  refine ⟨(Lp.coeFn_nonneg _).1 ?_, hrep⟩
  filter_upwards [value_ae_eq_w11Rep (odeResolventW11 c hc lam w μ)] with x hx
  rw [hx]; exact hrep _

/-- Pointwise bound `|odeExponent c lam x| ≤ (lam + M) / cMin` on `[0, 1]` when `w11Rep c ≥ cMin`,
`‖c‖ ≤ M`, and `0 < lam`. -/
theorem abs_odeExponent_le {c : UnitIntervalW11} {cMin M lam : ℝ}
    (hcMin_pos : 0 < cMin) (hcMin : ∀ x : Set.Icc (0 : ℝ) 1, cMin ≤ w11Rep c x)
    (hcM : ‖c‖ ≤ M) (hlam : 0 < lam) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |odeExponent c lam x| ≤ (lam + M) / cMin := by
  let hc : ∀ y : Set.Icc (0 : ℝ) 1, 0 < w11Rep c y := fun y ↦ lt_of_lt_of_le hcMin_pos (hcMin y)
  have hint := integrableOn_odeExponentDeriv c hc lam
  have h1 : IntegrableOn (fun _ : ℝ ↦ lam) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)
  have h2 := integrableOn_abs_unitIntervalL1 (TauCeti.W1p.gradient c)
  rw [odeExponent_def, intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
    ← Real.norm_eq_abs]
  calc
    ‖∫ y in Set.Ioo (0 : ℝ) x, odeExponentDeriv c lam y‖
      ≤ ∫ y in Set.Ioo (0 : ℝ) x, ‖odeExponentDeriv c lam y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ioo (0 : ℝ) 1, ‖odeExponentDeriv c lam y‖ :=
      setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ hy ↦ Set.Ioo_subset_Ioo_right hx.2 hy)
    _ ≤ ∫ y in Set.Ioo (0 : ℝ) 1, (lam + |TauCeti.W1p.gradient c y|) / cMin := by
      refine integral_mono_ae hint.norm ((h1.add h2).div_const cMin)
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, odeExponentDeriv_def, abs_div, abs_of_pos (hc _)]
      have hnum : |lam - TauCeti.W1p.gradient c y| ≤ lam + |TauCeti.W1p.gradient c y| :=
        (abs_sub _ _).trans_eq (by rw [abs_of_pos hlam])
      exact (div_le_div_of_nonneg_right hnum (hc _).le).trans
        (div_le_div_of_nonneg_left (by positivity) hcMin_pos (hcMin _))
    _ = (lam + ‖TauCeti.W1p.gradient c‖) / cMin := by
      rw [integral_div, integral_add h1 h2, integral_const_Ioo_zero_one,
        integral_abs_unitIntervalL1]
    _ ≤ (lam + M) / cMin :=
      div_le_div_of_nonneg_right (by linarith [TauCeti.W1p.norm_gradient_le c]) hcMin_pos.le

/-- Lower bound `λ / cMax - M / cMin ≤ odeExponent c λ 1` for `0 < λ`. -/
theorem odeExponent_one_ge {c : UnitIntervalW11} {cMin cMax M lam : ℝ}
    (hcMin_pos : 0 < cMin) (hcMin : ∀ x : Set.Icc (0 : ℝ) 1, cMin ≤ w11Rep c x)
    (hcMax : ∀ x : Set.Icc (0 : ℝ) 1, w11Rep c x ≤ cMax)
    (hcM : ‖c‖ ≤ M) (hlam : 0 < lam) :
    lam / cMax - M / cMin ≤ odeExponent c lam 1 := by
  let hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x := fun x ↦ lt_of_lt_of_le hcMin_pos (hcMin x)
  have hg_ii : IntervalIntegrable (fun y ↦ |TauCeti.W1p.gradient c y| / cMin) volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_real).2
      (integrableOn_abs_unitIntervalL1 (TauCeti.W1p.gradient c))).div_const cMin
  have hle_int : ∫ y in (0 : ℝ)..1, (lam / cMax - |TauCeti.W1p.gradient c y| / cMin) ≤
      odeExponent c lam 1 := by
    rw [odeExponent_def]
    refine intervalIntegral.integral_mono_on zero_le_one_real
      (intervalIntegrable_const.sub hg_ii) (intervalIntegrable_odeExponentDeriv c hc lam)
      fun y _ ↦ ?_
    rw [odeExponentDeriv_def, sub_div]
    let py : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one y
    have h1 : lam / cMax ≤ lam / w11Rep c py :=
      div_le_div_of_nonneg_left hlam.le (hc py) (hcMax py)
    have h2 : TauCeti.W1p.gradient c y / w11Rep c py ≤ |TauCeti.W1p.gradient c y| / cMin :=
      (div_le_div_of_nonneg_right (le_abs_self _) (hc py).le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hcMin_pos (hcMin py))
    linarith
  rw [intervalIntegral.integral_sub intervalIntegrable_const hg_ii,
    intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_of_le zero_le_one_real, integral_Ioc_eq_integral_Ioo,
    integral_div, integral_abs_unitIntervalL1] at hle_int
  linarith [div_le_div_of_nonneg_right ((TauCeti.W1p.norm_gradient_le c).trans hcM) hcMin_pos.le]

/-- Integrating-factor lower bound `c(0) * exp(λ / cMax) ≤ c(1) * exp(D_λ(1))` for `0 < λ`. -/
theorem evalZero_mul_exp_le_evalOne_mul_exp_odeExponent {c : UnitIntervalW11} {cMax lam : ℝ}
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x)
    (hcMax : ∀ x : Set.Icc (0 : ℝ) 1, w11Rep c x ≤ cMax) (hlam : 0 < lam) :
    evalZeroL c * Real.exp (lam / cMax) ≤ evalOneL c * Real.exp (odeExponent c lam 1) := by
  have hid := w11Rep_mul_exp_odeExponent c hc lam iccOne
  dsimp only [iccOne] at hid
  rw [← evalOneL_apply] at hid
  rw [hid]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (evalZeroL_apply c ▸ (hc _).le)
  have hcont : Continuous fun y ↦ lam / w11Rep c (Set.projIcc 0 1 zero_le_one y) :=
    continuous_const.div ((w11Rep c).continuous.comp continuous_projIcc) fun _ ↦ (hc _).ne'
  rw [show lam / cMax = ∫ _y in (0 : ℝ)..1, lam / cMax by simp]
  exact intervalIntegral.integral_mono_on zero_le_one_real intervalIntegrable_const
    (hcont.intervalIntegrable 0 1) fun y _ ↦ div_le_div_of_nonneg_left hlam.le (hc _) (hcMax _)

/-- Uniform diagonal lower bound `cMin * exp(λ / cMax) ≤ c(1) * exp(D_λ(1))` for `0 < λ`. -/
theorem cMin_mul_exp_le_evalOne_mul_exp_odeExponent {c : UnitIntervalW11} {cMin cMax lam : ℝ}
    (hcMin_pos : 0 < cMin) (hcMin : ∀ x : Set.Icc (0 : ℝ) 1, cMin ≤ w11Rep c x)
    (hcMax : ∀ x : Set.Icc (0 : ℝ) 1, w11Rep c x ≤ cMax) (hlam : 0 < lam) :
    cMin * Real.exp (lam / cMax) ≤ evalOneL c * Real.exp (odeExponent c lam 1) :=
  (mul_le_mul_of_nonneg_right (evalZeroL_apply c ▸ hcMin _) (Real.exp_nonneg _)).trans
    (evalZero_mul_exp_le_evalOne_mul_exp_odeExponent
      (fun x ↦ lt_of_lt_of_le hcMin_pos (hcMin x)) hcMax hlam)

/-- Uniform upper bound on the integral term `∫_x^1 (w(y) / c(y)) exp(-D_λ(y)) dy`. -/
theorem abs_integral_div_mul_exp_neg_odeExponent_le {c : UnitIntervalW11} {cMin M lam : ℝ}
    (hcMin_pos : 0 < cMin) (hcMin : ∀ x : Set.Icc (0 : ℝ) 1, cMin ≤ w11Rep c x)
    (hcM : ‖c‖ ≤ M) (hlam : 0 < lam) (w : UnitIntervalL1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∫ y in x..(1 : ℝ),
        (w y / w11Rep c (Set.projIcc 0 1 zero_le_one y)) * Real.exp (-odeExponent c lam y)| ≤
      (Real.exp ((lam + M) / cMin) / cMin) * ‖w‖ := by
  let hc : ∀ z : Set.Icc (0 : ℝ) 1, 0 < w11Rep c z := fun z ↦ lt_of_lt_of_le hcMin_pos (hcMin z)
  set K : ℝ := Real.exp ((lam + M) / cMin)
  have hint := integrableOn_odeResolventIntegrand c hc lam w
  rw [intervalIntegral.integral_of_le hx.2, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
  change ‖∫ y in Set.Ioo x (1 : ℝ), odeResolventIntegrand c lam w y‖ ≤ (K / cMin) * ‖w‖
  calc
    ‖∫ y in Set.Ioo x (1 : ℝ), odeResolventIntegrand c lam w y‖
      ≤ ∫ y in Set.Ioo x (1 : ℝ), ‖odeResolventIntegrand c lam w y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ioo (0 : ℝ) 1, ‖odeResolventIntegrand c lam w y‖ :=
      setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ hy ↦ Set.Ioo_subset_Ioo_left hx.1 hy)
    _ ≤ ∫ y in Set.Ioo (0 : ℝ) 1, (K / cMin) * |w y| := by
      refine integral_mono_ae hint.norm
        ((integrableOn_abs_unitIntervalL1 w).const_mul (K / cMin)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hexp : Real.exp (-odeExponent c lam y) ≤ K := Real.exp_le_exp.2
        ((neg_le_abs _).trans
          (abs_odeExponent_le hcMin_pos hcMin hcM hlam (Set.Ioo_subset_Icc_self hy)))
      rw [Real.norm_eq_abs, odeResolventIntegrand, abs_mul, abs_div,
        abs_of_pos (hc _), abs_of_pos (Real.exp_pos _)]
      calc
        (|w y| / w11Rep c (Set.projIcc 0 1 zero_le_one_real y)) * Real.exp (-odeExponent c lam y)
          ≤ (|w y| / cMin) * K :=
            mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hcMin_pos (hcMin _)) hexp
              (Real.exp_nonneg _) (div_nonneg (abs_nonneg _) hcMin_pos.le)
        _ = (K / cMin) * |w y| := by ring
    _ = (K / cMin) * ‖w‖ := by rw [integral_const_mul, integral_abs_unitIntervalL1]

/-- Explicit uniform constant bounding `‖odeResolventW11 c hc lam w μ‖` in terms of `cMin`, `M`,
and `lam` alone. -/
def odeResolventNormConst (cMin M lam : ℝ) : ℝ :=
  4 * (cMin⁻¹ + (cMin ^ 2)⁻¹ * M) * (2 * M + 1) *
    ((1 + lam) * (Real.exp ((lam + M) / cMin) + Real.exp ((lam + M) / cMin) ^ 2 / cMin) + 1)

/-- Definitional formula for `odeResolventNormConst`. -/
theorem odeResolventNormConst_def (cMin M lam : ℝ) :
    odeResolventNormConst cMin M lam =
      4 * (cMin⁻¹ + (cMin ^ 2)⁻¹ * M) * (2 * M + 1) *
        ((1 + lam) *
          (Real.exp ((lam + M) / cMin) + Real.exp ((lam + M) / cMin) ^ 2 / cMin) + 1) := by
  rw [odeResolventNormConst]

/-- Nonnegativity of `odeResolventNormConst` when `0 < cMin`, `0 ≤ M`, and `0 < lam`. -/
theorem odeResolventNormConst_nonneg {cMin M lam : ℝ}
    (hcMin_pos : 0 < cMin) (hM : 0 ≤ M) (hlam : 0 < lam) :
    0 ≤ odeResolventNormConst cMin M lam := by rw [odeResolventNormConst_def]; positivity

/-- Uniform `W^{1,1}((0, 1))` norm bound on `odeResolventW11`, with constant depending only on
`cMin`, `M`, and `lam`. -/
theorem norm_odeResolventW11_le {c : UnitIntervalW11} {cMin M lam : ℝ}
    (hcMin_pos : 0 < cMin) (hcMin : ∀ x : Set.Icc (0 : ℝ) 1, cMin ≤ w11Rep c x)
    (hcM : ‖c‖ ≤ M) (hlam : 0 < lam) (w : UnitIntervalL1) (μ : ℝ) :
    ‖odeResolventW11 c (fun x ↦ lt_of_lt_of_le hcMin_pos (hcMin x)) lam w μ‖ ≤
      odeResolventNormConst cMin M lam * (|μ| + ‖w‖) := by
  let hc : ∀ x : Set.Icc (0 : ℝ) 1, 0 < w11Rep c x := fun x ↦ lt_of_lt_of_le hcMin_pos (hcMin x)
  set u := odeResolventW11 c hc lam w μ
  set K : ℝ := Real.exp ((lam + M) / cMin)
  set B₀ : ℝ := K + K ^ 2 / cMin
  have hM0 : 0 ≤ M := (norm_nonneg c).trans hcM
  have hK_pos : 0 < K := Real.exp_pos _
  have hrep_le : ∀ x : Set.Icc (0 : ℝ) 1, |w11Rep u x| ≤ B₀ * (|μ| + ‖w‖) := by
    intro x
    rw [w11Rep_odeResolventW11_apply]
    have hexp : Real.exp (odeExponent c lam x.1) ≤ K := Real.exp_le_exp.2
      ((le_abs_self _).trans (abs_odeExponent_le hcMin_pos hcMin hcM hlam x.2))
    have hint_le : |∫ y in x.1..(1 : ℝ),
        (w y / w11Rep c (Set.projIcc 0 1 zero_le_one y)) * Real.exp (-odeExponent c lam y)| ≤
        (K / cMin) * ‖w‖ :=
      abs_integral_div_mul_exp_neg_odeExponent_le hcMin_pos hcMin hcM hlam w x.2
    calc
      |Real.exp (odeExponent c lam x.1) * μ +
          Real.exp (odeExponent c lam x.1) * ∫ y in x.1..(1 : ℝ),
            (w y / w11Rep c (Set.projIcc 0 1 zero_le_one y)) * Real.exp (-odeExponent c lam y)|
        ≤ Real.exp (odeExponent c lam x.1) * |μ| +
            Real.exp (odeExponent c lam x.1) * |∫ y in x.1..(1 : ℝ),
              (w y / w11Rep c (Set.projIcc 0 1 zero_le_one y)) * Real.exp (-odeExponent c lam y)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)])
      _ ≤ K * |μ| + K * ((K / cMin) * ‖w‖) :=
          add_le_add (mul_le_mul_of_nonneg_right hexp (abs_nonneg μ))
            (mul_le_mul hexp hint_le (abs_nonneg _) hK_pos.le)
      _ = K * |μ| + (K ^ 2 / cMin) * ‖w‖ := by ring
      _ ≤ B₀ * (|μ| + ‖w‖) := by
          dsimp only [B₀]
          linarith [show 0 ≤ (K ^ 2 / cMin) * |μ| by positivity,
            mul_nonneg hK_pos.le (norm_nonneg w)]
  have hv_le : ‖TauCeti.W1p.value u‖ ≤ B₀ * (|μ| + ‖w‖) := by
    refine norm_unitIntervalL1_le_of_ae_bound ?_
    filter_upwards [value_ae_eq_w11Rep u] with x hx; rw [hx]; exact hrep_le _
  have hg_mul_le : ‖TauCeti.W1p.gradient (w11Mul c u)‖ ≤ lam * ‖TauCeti.W1p.value u‖ + ‖w‖ := by
    have hode_eq : TauCeti.W1p.gradient (w11Mul c u) = lam • TauCeti.W1p.value u - w := by
      rw [← odeResolventW11_ode c hc lam w μ]; abel
    rw [hode_eq]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam])
  have hsum_le : ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul c u)‖ ≤
      ((1 + lam) * B₀ + 1) * (|μ| + ‖w‖) := by
    linarith [mul_le_mul_of_nonneg_left hv_le (by positivity : 0 ≤ 1 + lam), abs_nonneg μ]
  calc
    ‖u‖ ≤ 4 * (cMin⁻¹ + (cMin ^ 2)⁻¹ * M) * (2 * M + 1) *
          (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul c u)‖) :=
      norm_le_mul_value_add_gradient_w11Mul hcMin_pos hcMin hcM u
    _ ≤ 4 * (cMin⁻¹ + (cMin ^ 2)⁻¹ * M) * (2 * M + 1) * (((1 + lam) * B₀ + 1) * (|μ| + ‖w‖)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = odeResolventNormConst cMin M lam * (|μ| + ‖w‖) := by
      rw [odeResolventNormConst_def]; dsimp only [B₀, K]; ring

/-! ### Section 5: Boundary-prescribed `W^{1,1}((0, 1))` density in `L¹((0, 1))` -/

private def xCoordW11 : UnitIntervalW11 := TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 1)
private lemma w11Rep_xCoordW11_apply (x : Set.Icc (0 : ℝ) 1) : w11Rep xCoordW11 x = x.1 := by
  rw [w11Rep_def, xCoordW11]; exact TauCeti.W1p.intervalRepresentativeL_intervalCoord zero_lt_one x

private def leftRampW11 (δ : ℝ) : UnitIntervalW11 :=
  TauCeti.W1p.posPart ENNReal.one_ne_top (TauCeti.W1p.const 1 - δ⁻¹ • xCoordW11)
private def rightRampW11 (δ : ℝ) : UnitIntervalW11 :=
  TauCeti.W1p.posPart ENNReal.one_ne_top
    (TauCeti.W1p.const 1 - δ⁻¹ • (TauCeti.W1p.const 1 - xCoordW11))

private lemma w11Rep_leftRampW11_apply (δ : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    w11Rep (leftRampW11 δ) x = max (1 - δ⁻¹ * x.1) 0 := by
  simp [leftRampW11, w11Rep_xCoordW11_apply]
private lemma w11Rep_rightRampW11_apply (δ : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    w11Rep (rightRampW11 δ) x = max (1 - δ⁻¹ * (1 - x.1)) 0 := by
  simp [rightRampW11, w11Rep_xCoordW11_apply]

private lemma leftRampW11_endpoints {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) :
    evalZeroL (leftRampW11 δ) = 1 ∧ evalOneL (leftRampW11 δ) = 0 := by
  refine ⟨by rw [evalZeroL_apply, w11Rep_leftRampW11_apply]; simp, ?_⟩
  rw [evalOneL_apply, w11Rep_leftRampW11_apply]
  have hgt : 1 < δ⁻¹ * (1 : ℝ) := by rw [mul_one, one_lt_inv₀ hδ_pos]; linarith
  exact max_eq_right (by linarith)

private lemma rightRampW11_endpoints {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) :
    evalZeroL (rightRampW11 δ) = 0 ∧ evalOneL (rightRampW11 δ) = 1 := by
  refine ⟨?_, by rw [evalOneL_apply, w11Rep_rightRampW11_apply]; simp⟩
  rw [evalZeroL_apply, w11Rep_rightRampW11_apply]
  have hgt : 1 < δ⁻¹ * ((1 : ℝ) - 0) := by rw [sub_zero, mul_one, one_lt_inv₀ hδ_pos]; linarith
  exact max_eq_right (by linarith)

private lemma leftRampW11_bounds {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2)
    (x : Set.Icc (0 : ℝ) 1) :
    0 ≤ w11Rep (leftRampW11 δ) x ∧ w11Rep (leftRampW11 δ) x ≤ 1 ∧
      (1 / 2 ≤ x.1 → w11Rep (leftRampW11 δ) x = 0) := by
  rw [w11Rep_leftRampW11_apply]
  refine ⟨le_max_right _ _, max_le (by linarith [mul_nonneg (inv_nonneg.2 hδ_pos.le) x.2.1])
    zero_le_one, fun hx ↦ max_eq_right ?_⟩
  have hge : 1 ≤ δ⁻¹ * x.1 := by rw [← div_eq_inv_mul, one_le_div hδ_pos]; linarith
  linarith

private lemma rightRampW11_bounds {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2)
    (x : Set.Icc (0 : ℝ) 1) :
    0 ≤ w11Rep (rightRampW11 δ) x ∧ w11Rep (rightRampW11 δ) x ≤ 1 ∧
      (x.1 ≤ 1 / 2 → w11Rep (rightRampW11 δ) x = 0) := by
  rw [w11Rep_rightRampW11_apply]
  refine ⟨le_max_right _ _,
    max_le (by linarith [mul_nonneg (inv_nonneg.2 hδ_pos.le) (sub_nonneg.2 x.2.2)]) zero_le_one,
    fun hx ↦ max_eq_right ?_⟩
  have hge : 1 ≤ δ⁻¹ * (1 - x.1) := by rw [← div_eq_inv_mul, one_le_div hδ_pos]; linarith
  linarith

private lemma integral_indicator_Ioo_le {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x ≤ b - a := by
  rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one]
  exact (measureReal_mono Set.inter_subset_right (by simp)).trans_eq
    (by rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab)])

private lemma norm_value_leftRampW11_le {δ : ℝ} (hδ_pos : 0 < δ) :
    ‖TauCeti.W1p.value (leftRampW11 δ)‖ ≤ δ := by
  have hind : IntegrableOn ((Set.Ioo (0 : ℝ) δ).indicator fun _ ↦ (1 : ℝ))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)).indicator
      measurableSet_Ioo
  refine (norm_unitIntervalL1_le_integral hind ?_).trans
    ((integral_indicator_Ioo_le hδ_pos.le).trans_eq (sub_zero δ))
  filter_upwards [value_ae_eq_w11Rep (leftRampW11 δ), ae_restrict_mem measurableSet_Ioo]
    with x hx hxIoo
  rw [hx, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hxIoo),
    w11Rep_leftRampW11_apply, abs_of_nonneg (le_max_right _ _)]
  rcases lt_or_ge x δ with hlt | hge
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) δ from ⟨hxIoo.1, hlt⟩)]
    exact max_le (by linarith [mul_nonneg (inv_nonneg.2 hδ_pos.le) hxIoo.1.le]) zero_le_one
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioo (0 : ℝ) δ from fun h ↦ h.2.not_ge hge)]
    have h1 : 1 ≤ δ⁻¹ * x := by rwa [← div_eq_inv_mul, one_le_div hδ_pos]
    exact max_le (by linarith) le_rfl

private lemma norm_value_rightRampW11_le {δ : ℝ} (hδ_pos : 0 < δ) :
    ‖TauCeti.W1p.value (rightRampW11 δ)‖ ≤ δ := by
  have hind : IntegrableOn ((Set.Ioo (1 - δ) (1 : ℝ)).indicator fun _ ↦ (1 : ℝ))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)).indicator
      measurableSet_Ioo
  refine (norm_unitIntervalL1_le_integral hind ?_).trans
    ((integral_indicator_Ioo_le (by linarith)).trans_eq (by ring))
  filter_upwards [value_ae_eq_w11Rep (rightRampW11 δ), ae_restrict_mem measurableSet_Ioo]
    with x hx hxIoo
  rw [hx, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hxIoo),
    w11Rep_rightRampW11_apply, abs_of_nonneg (le_max_right _ _)]
  rcases lt_or_ge (1 - δ) x with hgt | hle
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioo (1 - δ) (1 : ℝ) from ⟨hgt, hxIoo.2⟩)]
    exact max_le
      (by linarith [mul_nonneg (inv_nonneg.2 hδ_pos.le) (sub_nonneg.2 hxIoo.2.le)]) zero_le_one
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioo (1 - δ) (1 : ℝ) from fun h ↦ h.1.not_ge hle)]
    have h1 : 1 ≤ δ⁻¹ * (1 - x) := by rw [← div_eq_inv_mul, one_le_div hδ_pos]; linarith
    exact max_le (by linarith) le_rfl

/-- Boundary-prescribed `W^{1,1}((0, 1))` density in `L¹((0, 1))`: for any `w ∈ L¹((0, 1))`,
`z₀, z₁ ∈ ℝ`, and `ε > 0`, there exists `u ∈ W^{1,1}((0, 1))` with `evalZeroL u = z₀`,
`evalOneL u = z₁`, and `‖value u - w‖ < ε`, preserving nonnegativity when `0 ≤ w`, `0 ≤ z₀`, and
`0 ≤ z₁`. -/
theorem exists_unitIntervalW11_trace_and_l1_approx (w : UnitIntervalL1) (z₀ z₁ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : UnitIntervalW11, evalZeroL u = z₀ ∧ evalOneL u = z₁ ∧ ‖TauCeti.W1p.value u - w‖ < ε ∧
      (0 ≤ w → 0 ≤ z₀ → 0 ≤ z₁ →
        0 ≤ TauCeti.W1p.value u ∧ ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ w11Rep u x) := by
  classical
  obtain ⟨g, -, hgs, hwg⟩ :=
    (Lp.memLp w).exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl (by positivity : 0 < ε / 4)
  obtain ⟨v₀, hv₀v, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 1) isOpen_univ
    (hgs.of_le (by exact_mod_cast le_top)).contDiffOn isCompact_Icc Set.Ioo_subset_Icc_self
    (Set.subset_univ _)
  have hv₀_dist : ‖TauCeti.W1p.value v₀ - w‖ ≤ ε / 4 := by
    rw [Lp.norm_def]
    change (eLpNorm (⇑(TauCeti.W1p.value v₀ - w)) 1 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal ≤
      ε / 4
    have hv₀v' : ⇑(TauCeti.W1p.value v₀) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := hv₀v
    have hae : ⇑(TauCeti.W1p.value v₀ - w) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g - ⇑w := by
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value v₀) w, hv₀v'] with x hsub hx
      change (TauCeti.W1p.value v₀ - w) x = g x - w x; rw [hsub, Pi.sub_apply, hx]
    rw [eLpNorm_congr_ae hae, eLpNorm_sub_comm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hwg
  set v₁ : UnitIntervalW11 := if 0 ≤ w then TauCeti.W1p.posPart ENNReal.one_ne_top v₀ else v₀
  have hv₁_dist : ‖TauCeti.W1p.value v₁ - w‖ ≤ ε / 4 := by
    by_cases hw : 0 ≤ w
    · simp only [v₁, hw, ↓reduceIte, TauCeti.W1p.value_posPart]
      refine (Lp.norm_le_norm_of_ae_le ?_).trans hv₀_dist
      filter_upwards [Lp.coeFn_sub (Lp.posPart (TauCeti.W1p.value v₀)) w,
        Lp.coeFn_sub (TauCeti.W1p.value v₀) w, Lp.coeFn_posPart (TauCeti.W1p.value v₀),
        (Lp.coeFn_nonneg w).2 hw] with x hsub1 hsub2 hpos hwx
      have hwx' : 0 ≤ w x := hwx
      rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, hpos, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total (TauCeti.W1p.value v₀ x) 0 with hle | hge
      · rw [max_eq_right hle, zero_sub, abs_neg, abs_of_nonneg hwx', abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hge]
    · simp only [v₁, hw, ↓reduceIte]; exact hv₀_dist
  have hv₁_nonneg : 0 ≤ w → ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ w11Rep v₁ x := fun hw x ↦ by
    simp only [v₁, hw, ↓reduceIte, w11Rep_posPart_apply]; exact le_max_right _ _
  set C : ℝ := 2 * ‖w11Rep v₁‖ + |z₀| + |z₁| + 1
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := min (1 / 4 : ℝ) ((ε / 2) / C)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (half_pos hε) hC_pos)
  have hδ_lt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  let χ : UnitIntervalW11 := TauCeti.W1p.const 1 - leftRampW11 δ - rightRampW11 δ
  let u : UnitIntervalW11 := w11Mul χ v₁ + z₀ • leftRampW11 δ + z₁ • rightRampW11 δ
  have hL_end := leftRampW11_endpoints hδ_pos hδ_lt
  have hR_end := rightRampW11_endpoints hδ_pos hδ_lt
  have hχ0 : evalZeroL χ = 0 := by simp only [χ, map_sub, evalZeroL_const, hL_end.1, hR_end.1]; ring
  have hχ1 : evalOneL χ = 0 := by simp only [χ, map_sub, evalOneL_const, hL_end.2, hR_end.2]; ring
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · simp only [u, map_add, map_smul, evalZeroL_w11Mul, hχ0, hL_end.1, hR_end.1, smul_eq_mul]; ring
  · simp only [u, map_add, map_smul, evalOneL_w11Mul, hχ1, hL_end.2, hR_end.2, smul_eq_mul]; ring
  · have hcut_eq : w11Mul χ v₁ - v₁ = -w11Mul v₁ (leftRampW11 δ + rightRampW11 δ) := by
      apply w11Rep_injective; ext x; simp [χ]; ring
    have hcut_norm : ‖TauCeti.W1p.value (w11Mul χ v₁) - TauCeti.W1p.value v₁‖ ≤
        2 * ‖w11Rep v₁‖ * δ := by
      have hval_sub : TauCeti.W1p.value (w11Mul χ v₁) - TauCeti.W1p.value v₁ =
          -TauCeti.W1p.value (w11Mul v₁ (leftRampW11 δ + rightRampW11 δ)) := by
        rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← map_sub, hcut_eq, map_neg,
          TauCeti.W1p.valueL_apply]
      have hLR : ‖TauCeti.W1p.value (leftRampW11 δ + rightRampW11 δ)‖ ≤ 2 * δ := by
        rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
        linarith [norm_add_le (TauCeti.W1p.value (leftRampW11 δ))
            (TauCeti.W1p.value (rightRampW11 δ)),
          norm_value_leftRampW11_le hδ_pos, norm_value_rightRampW11_le hδ_pos]
      rw [hval_sub, norm_neg]
      exact (norm_value_w11Mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left hLR (norm_nonneg _)).trans_eq (by ring))
    have hz₀_norm : ‖TauCeti.W1p.value (z₀ • leftRampW11 δ)‖ ≤ |z₀| * δ := by
      rw [← TauCeti.W1p.valueL_apply, map_smul, norm_smul, Real.norm_eq_abs,
        TauCeti.W1p.valueL_apply]
      exact mul_le_mul_of_nonneg_left (norm_value_leftRampW11_le hδ_pos) (abs_nonneg z₀)
    have hz₁_norm : ‖TauCeti.W1p.value (z₁ • rightRampW11 δ)‖ ≤ |z₁| * δ := by
      rw [← TauCeti.W1p.valueL_apply, map_smul, norm_smul, Real.norm_eq_abs,
        TauCeti.W1p.valueL_apply]
      exact mul_le_mul_of_nonneg_left (norm_value_rightRampW11_le hδ_pos) (abs_nonneg z₁)
    have hsplit : TauCeti.W1p.value u - w =
        (TauCeti.W1p.value (w11Mul χ v₁) - TauCeti.W1p.value v₁) + (TauCeti.W1p.value v₁ - w) +
          TauCeti.W1p.value (z₀ • leftRampW11 δ) + TauCeti.W1p.value (z₁ • rightRampW11 δ) := by
      simp only [u, ← TauCeti.W1p.valueL_apply, map_add]; abel
    have hsum_le : ‖TauCeti.W1p.value u - w‖ ≤ ε / 4 + (2 * ‖w11Rep v₁‖ + |z₀| + |z₁|) * δ := by
      rw [hsplit]
      linarith [norm_add_le
          ((TauCeti.W1p.value (w11Mul χ v₁) - TauCeti.W1p.value v₁) +
            (TauCeti.W1p.value v₁ - w) + TauCeti.W1p.value (z₀ • leftRampW11 δ))
          (TauCeti.W1p.value (z₁ • rightRampW11 δ)),
        norm_add_le
          ((TauCeti.W1p.value (w11Mul χ v₁) - TauCeti.W1p.value v₁) + (TauCeti.W1p.value v₁ - w))
          (TauCeti.W1p.value (z₀ • leftRampW11 δ)),
        norm_add_le (TauCeti.W1p.value (w11Mul χ v₁) - TauCeti.W1p.value v₁)
          (TauCeti.W1p.value v₁ - w)]
    have hCδ : C * δ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq
        (mul_div_cancel₀ _ hC_pos.ne')
    have hstrict : (2 * ‖w11Rep v₁‖ + |z₀| + |z₁|) * δ < C * δ :=
      mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) hδ_pos
    linarith
  · intro hw hz₀ hz₁
    have hrep_u : ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ w11Rep u x := by
      intro x
      have hL := leftRampW11_bounds hδ_pos hδ_lt x
      have hR := rightRampW11_bounds hδ_pos hδ_lt x
      have hχ_nonneg : 0 ≤ w11Rep χ x := by
        simp only [χ, map_sub, ContinuousMap.sub_apply, w11Rep_const_apply]
        rcases le_total x.1 (1 / 2) with hle | hge
        · rw [hR.2.2 hle, sub_zero]; linarith [hL.2.1]
        · rw [hL.2.2 hge]; linarith [hR.2.1]
      simp only [u, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, w11Rep_w11Mul_apply]
      exact add_nonneg
        (add_nonneg (mul_nonneg hχ_nonneg (hv₁_nonneg hw x)) (mul_nonneg hz₀ hL.1))
        (mul_nonneg hz₁ hR.1)
    refine ⟨(Lp.coeFn_nonneg _).1 ?_, hrep_u⟩
    filter_upwards [value_ae_eq_w11Rep u] with x hx; rw [hx]; exact hrep_u _

/-- Nonnegative boundary-prescribed `W^{1,1}((0, 1))` density in `L¹_+((0, 1))`. -/
theorem exists_nonneg_unitIntervalW11_trace_and_l1_approx {w : UnitIntervalL1} {z₀ z₁ ε : ℝ}
    (hw : 0 ≤ w) (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hε : 0 < ε) :
    ∃ u : UnitIntervalW11, evalZeroL u = z₀ ∧ evalOneL u = z₁ ∧ ‖TauCeti.W1p.value u - w‖ < ε ∧
      0 ≤ TauCeti.W1p.value u ∧ ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ w11Rep u x := by
  obtain ⟨u, hu0, hu1, hdist, hnn⟩ := exists_unitIntervalW11_trace_and_l1_approx w z₀ z₁ hε
  obtain ⟨hv_nn, hrep_nn⟩ := hnn hw hz₀ hz₁
  exact ⟨u, hu0, hu1, hdist, hv_nn, hrep_nn⟩

end Papers.arxiv_2404_14090

end
