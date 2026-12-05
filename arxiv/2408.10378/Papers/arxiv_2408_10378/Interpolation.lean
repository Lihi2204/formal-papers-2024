module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Sun, Jun Zheng, Guchuan Zhu,
   "Finite-time input-to-state stability for infinite-dimensional systems", arXiv:2408.10378
   (v1), https://arxiv.org/abs/2408.10378. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Gagliardo–Nirenberg Interpolation on Left-Zero Interval Sobolev Spaces

This module formalizes (`arXiv:2408.10378v1`) under standard Lean axioms the left-zero first-order
Sobolev space $W^{1,p}_{[0]}(0, 1) := \{g \in W^{1,p}(0, 1) \mid g(0) = 0\}$ on canonical
`TauCeti.W1p` carriers together with the one-dimensional Gagliardo–Nirenberg $L^\infty$
interpolation inequality and its weighted $L^2$–$L^{1+r}$ Young-inequality specialization used to
analyze parabolic PDEs with sublinear terms.

## Main declarations

* `Papers.«arxiv-2408.10378».unitIntervalOpen`: the open unit interval `(0, 1)` as an `Opens ℝ`.
* `Papers.«arxiv-2408.10378».leftTraceL`: the continuous linear left-endpoint trace
  `W^{1,p}(0, 1) →L[ℝ] ℝ` evaluating the continuous representative at `0`.
* `Papers.«arxiv-2408.10378».w1pLeftZeroSubmodule`: the closed submodule
  $W^{1,p}_{[0]}(0, 1) = \ker(\mathrm{leftTraceL})$ of classes vanishing at `0`.
* `Papers.«arxiv-2408.10378».memLp_value_top`, `Papers.«arxiv-2408.10378».memLp_value_ofReal`,
  `Papers.«arxiv-2408.10378».eLpNorm_value_top_toReal_eq_norm_intervalRepresentativeL`:
  essential boundedness, $L^q$-integrability, and identification of the $L^\infty(0, 1)$ norm of a
  Sobolev class with the supremum norm of its continuous representative on `[0, 1]`.
* `Papers.«arxiv-2408.10378».abs_intervalRepresentativeL_le_of_mem_w1pLeftZeroSubmodule`,
  `Papers.«arxiv-2408.10378».eLpNorm_value_top_toReal_le_of_mem_w1pLeftZeroSubmodule`,
  `Papers.«arxiv-2408.10378».eLpNorm_value_top_toReal_le_of_mem_w1pLeftZeroSubmodule_ofReal`:
  one-dimensional Gagliardo–Nirenberg $L^\infty$ interpolation on $W^{1,p}_{[0]}(0, 1)$ with sharp
  prefactor $\delta^{-\delta}$.
* `Papers.«arxiv-2408.10378».norm_value_rpow_le_gradient_sq_add_eLpNorm_rpow`,
  `Papers.«arxiv-2408.10378».norm_value_rpow_le_gradient_sq_add_setIntegral`:
  weighted $L^2$–$L^{1+r}$ interpolation on $W^{1,2}_{[0]}(0, 1)$ in both $L^{1+r}$-norm and
  integral forms.
* `Papers.«arxiv-2408.10378».w1p0Submodule_lt_w1pLeftZeroSubmodule`,
  `Papers.«arxiv-2408.10378».intervalCoord_norm_value_rpow_le`: strict inclusion
  $W^{1,p}_0(0, 1) \subsetneq W^{1,p}_{[0]}(0, 1)$ witnessed by `t ↦ t` and concrete verification
  of the weighted interpolation inequality on `intervalCoord`.

## Source correspondence

* Notation (`ftiss.tex`, line 238): $W^{1,p}_{[0]}(0, 1) := \{g \in W^{1,p}(0, 1) \mid g(0) = 0\}$
  corresponds to `w1pLeftZeroSubmodule`.
* Lemma 2 (`\label{lem}`, `\eqref{x}`, `\eqref{9}`, lines 1194–1254): corresponds to
  `eLpNorm_value_top_toReal_le_of_mem_w1pLeftZeroSubmodule` and
  `eLpNorm_value_top_toReal_le_of_mem_w1pLeftZeroSubmodule_ofReal` (with pointwise version
  `abs_intervalRepresentativeL_le_of_mem_w1pLeftZeroSubmodule`).
* Corollary 1 (`\label{coro}`, `\eqref{interpolation-estimate}`, lines 1257–1301): corresponds to
  `norm_value_rpow_le_gradient_sq_add_eLpNorm_rpow` and
  `norm_value_rpow_le_gradient_sq_add_setIntegral`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_2408_10378

/-! ### Open unit interval and the left-zero Sobolev space $W^{1,p}_{[0]}(0, 1)$ -/

/-- The open unit interval `(0, 1)` viewed as an open subset of `ℝ`. -/
abbrev unitIntervalOpen : Opens ℝ :=
  ⟨Ioo 0 1, isOpen_Ioo⟩

/-- The underlying set of `unitIntervalOpen` is `Set.Ioo 0 1`. -/
@[simp, grind =]
theorem coe_unitIntervalOpen : (unitIntervalOpen : Set ℝ) = Ioo 0 1 := by
  rfl

private local instance : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private local instance : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- The continuous linear left-endpoint trace on `W^{1,p}(0, 1)`, evaluating the unique continuous
representative on `[0, 1]` at the left endpoint `0`. -/
@[expose]
def leftTraceL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    TauCeti.W1p volume unitIntervalOpen p →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL zero_lt_one)

/-- Defining formula for `leftTraceL` as the first projection of `TauCeti.W1p.intervalTraceL`. -/
theorem leftTraceL_def {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    leftTraceL (p := p) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL zero_lt_one) := by
  rfl

/-- `leftTraceL` evaluates the continuous representative on `[0, 1]` at `0`. -/
@[grind =]
theorem leftTraceL_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : TauCeti.W1p volume unitIntervalOpen p) :
    leftTraceL v =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one v ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
  rw [leftTraceL_def, ContinuousLinearMap.comp_apply,
    TauCeti.W1p.intervalTraceL_apply zero_lt_one]
  rfl

/-- The closed subspace $W^{1,p}_{[0]}(0, 1) = \{g \in W^{1,p}(0, 1) \mid g(0) = 0\}$ of Sobolev
classes on `(0, 1)` whose continuous representative vanishes at the left endpoint `0`. -/
@[expose]
def w1pLeftZeroSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (TauCeti.W1p volume unitIntervalOpen p) :=
  (leftTraceL (p := p)).ker

/-- Defining characterization of `w1pLeftZeroSubmodule` as the kernel of `leftTraceL`. -/
theorem w1pLeftZeroSubmodule_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    w1pLeftZeroSubmodule p = (leftTraceL (p := p)).ker := by
  rfl

/-- Membership in `w1pLeftZeroSubmodule p` holds if and only if the left-endpoint trace vanishes. -/
@[simp, grind =]
theorem mem_w1pLeftZeroSubmodule_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : TauCeti.W1p volume unitIntervalOpen p) :
    v ∈ w1pLeftZeroSubmodule p ↔ leftTraceL v = 0 :=
  Iff.rfl

/-- Membership in `w1pLeftZeroSubmodule p` expressed directly via the continuous representative at
`0`. -/
theorem mem_w1pLeftZeroSubmodule_iff_intervalRepresentativeL_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : TauCeti.W1p volume unitIntervalOpen p) :
    v ∈ w1pLeftZeroSubmodule p ↔
      TauCeti.W1p.intervalRepresentativeL zero_lt_one v ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
  rw [mem_w1pLeftZeroSubmodule_iff, leftTraceL_apply]

/-- The left-zero Sobolev space $W^{1,p}_{[0]}(0, 1)$ is closed in $W^{1,p}(0, 1)$. -/
theorem isClosed_w1pLeftZeroSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (w1pLeftZeroSubmodule p : Set (TauCeti.W1p volume unitIntervalOpen p)) :=
  isClosed_eq (leftTraceL (p := p)).continuous continuous_const

/-- Every zero-boundary Sobolev class in $W^{1,p}_0(0, 1)$ belongs to $W^{1,p}_{[0]}(0, 1)$. -/
theorem w1p0Submodule_le_w1pLeftZeroSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (TauCeti.w1p0Submodule volume unitIntervalOpen p).toSubmodule ≤ w1pLeftZeroSubmodule p := by
  intro v hv
  have htr : TauCeti.W1p.intervalTraceL zero_lt_one v = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hv
  rw [mem_w1pLeftZeroSubmodule_iff, leftTraceL_def, ContinuousLinearMap.comp_apply, htr, map_zero]

/-! ### Essential boundedness, $L^q$ membership, and $L^\infty$ norm identification -/

/-- The value component of any class in $W^{1,p}(0, 1)$ belongs to $L^\infty(0, 1)$. -/
theorem memLp_value_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : TauCeti.W1p volume unitIntervalOpen p) :
    MemLp (TauCeti.W1p.value v) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let w := TauCeti.W1p.intervalRepresentativeL zero_lt_one v
  have hcont : Continuous (fun t : ℝ ↦ w (projIcc 0 1 zero_le_one t)) :=
    w.continuous.comp continuous_projIcc
  have htop : MemLp (fun t : ℝ ↦ w (projIcc 0 1 zero_le_one t)) ⊤
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_top_of_bound hcont.aestronglyMeasurable ‖w‖
      (Eventually.of_forall fun t ↦ w.norm_coe_le_norm _)
  exact htop.ae_eq (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v).symm

/-- The value component of any class in $W^{1,p}(0, 1)$ belongs to $L^q(0, 1)$ for every exponent
`q : ℝ≥0∞`. -/
theorem memLp_value_of_exponent {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : TauCeti.W1p volume unitIntervalOpen p) (q : ℝ≥0∞) :
    MemLp (TauCeti.W1p.value v) q (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_value_top v).mono_exponent le_top

/-- The value component of any class in $W^{1,p}(0, 1)$ belongs to $L^q(0, 1)$ for every real
exponent `q`. -/
theorem memLp_value_ofReal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : TauCeti.W1p volume unitIntervalOpen p) (q : ℝ) :
    MemLp (TauCeti.W1p.value v) (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_value_of_exponent v (ENNReal.ofReal q)

/-- The essential supremum norm of `TauCeti.W1p.value v` on `(0, 1)` equals the supremum norm of its
continuous representative on `[0, 1]`. -/
theorem eLpNorm_value_top_toReal_eq_norm_intervalRepresentativeL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : TauCeti.W1p volume unitIntervalOpen p) :
    (eLpNorm (TauCeti.W1p.value v) ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal =
      ‖TauCeti.W1p.intervalRepresentativeL zero_lt_one v‖ := by
  let w := TauCeti.W1p.intervalRepresentativeL zero_lt_one v
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hae : TauCeti.W1p.value v =ᵐ[μ] fun t ↦ w (projIcc 0 1 zero_le_one t) :=
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v
  have hcont : Continuous (fun t : ℝ ↦ w (projIcc 0 1 zero_le_one t)) :=
    w.continuous.comp continuous_projIcc
  apply le_antisymm
  · rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top hcont.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg w)
      (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun t ↦ w.norm_coe_le_norm _))
  · set M := (eLpNorm (TauCeti.W1p.value v) ⊤ μ).toReal
    apply (ContinuousMap.norm_le w ENNReal.toReal_nonneg).2
    intro y
    have hfin : eLpNorm (TauCeti.W1p.value v) ⊤ μ ≠ ⊤ := (memLp_value_top v).eLpNorm_ne_top
    have hae_le : ∀ᵐ t ∂μ, ‖w (projIcc 0 1 zero_le_one t)‖ ≤ M := by
      have h1 : eLpNorm (fun t ↦ w (projIcc 0 1 zero_le_one t)) ⊤ μ = ENNReal.ofReal M := by
        rw [← eLpNorm_congr_ae hae, ENNReal.ofReal_toReal hfin]
      rw [eLpNorm_exponent_top hcont.aestronglyMeasurable] at h1
      filter_upwards [ae_le_eLpNormEssSup (f := fun t ↦ w (projIcc 0 1 zero_le_one t)) (μ := μ)]
        with t ht
      rw [h1, ← ofReal_norm] at ht
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 ht
    have hae_Icc : (fun t ↦ max ‖w (projIcc 0 1 zero_le_one t)‖ M) =ᵐ[volume.restrict (Icc 0 1)]
        fun _ ↦ M := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact hae_le.mono fun t ht ↦ max_eq_right ht
    have heq := Measure.eqOn_Icc_of_ae_eq volume zero_lt_one.ne hae_Icc
      (hcont.norm.max continuous_const).continuousOn continuousOn_const y.property
    simpa only [projIcc_of_mem zero_le_one y.property, max_eq_right_iff] using heq

/-- For positive real `q`, the `q`-th power of the $L^q(0, 1)$ norm of `TauCeti.W1p.value v` is the
integral of `|v(y)| ^ q` over `(0, 1)`. -/
theorem eLpNorm_value_ofReal_toReal_rpow_eq_setIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : TauCeti.W1p volume unitIntervalOpen p) {q : ℝ} (hq : 0 < q) :
    (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal q)
      (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ q =
      ∫ y in Ioo (0 : ℝ) 1, |TauCeti.W1p.value v y| ^ q := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hI_nonneg : 0 ≤ ∫ y, ‖TauCeti.W1p.value v y‖ ^ q ∂μ :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) q
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop (memLp_value_ofReal v q).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, ← Real.rpow_mul hI_nonneg, inv_mul_cancel₀ hq.ne',
    Real.rpow_one]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs]

/-- On the unit interval `(0, 1)` of measure `1`, the $L^p(0, 1)$ norm of `TauCeti.W1p.value v` is
at most its $L^\infty(0, 1)$ norm. -/
theorem norm_value_le_eLpNorm_value_top_toReal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : TauCeti.W1p volume unitIntervalOpen p) :
    ‖TauCeti.W1p.value v‖ ≤
      (eLpNorm (TauCeti.W1p.value v) ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal := by
  rw [eLpNorm_value_top_toReal_eq_norm_intervalRepresentativeL]
  let w := TauCeti.W1p.intervalRepresentativeL zero_lt_one v
  have hbound : ∀ᵐ x ∂volume.restrict (unitIntervalOpen : Set ℝ),
      ‖TauCeti.W1p.value v x‖ ≤ ‖w‖ := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v] with x hx
    rw [hx]
    exact w.norm_coe_le_norm _
  have h := Lp.norm_le_of_ae_bound (norm_nonneg w) hbound
  have hmeas : measureUnivNNReal (volume.restrict (unitIntervalOpen : Set ℝ)) = 1 := by
    ext
    simp [measureUnivNNReal, Real.volume_Ioo]
  rwa [hmeas, NNReal.coe_one, Real.one_rpow, one_mul] at h

/-! ### One-dimensional Gagliardo–Nirenberg $L^\infty$ interpolation on $W^{1,p}_{[0]}(0, 1)$ -/

/-- Pointwise Gagliardo–Nirenberg interpolation on $W^{1,p}_{[0]}(0, 1)$: for `1 < p < ∞`,
`1 < q`, and `0 < δ < 1` satisfying `δ * (1 / q + 1 - 1 / p.toReal) = 1 / q`, every value on
`[0, 1]` of the continuous representative of `v ∈ w1pLeftZeroSubmodule p` is bounded by
`(1 / δ ^ δ) * ‖gradient v‖ ^ δ * ‖v‖_{L^q(0, 1)} ^ (1 - δ)`. -/
theorem abs_intervalRepresentativeL_le_of_mem_w1pLeftZeroSubmodule
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {q δ : ℝ} (hq : 1 < q) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : δ * (1 / q + 1 - 1 / p.toReal) = 1 / q)
    {v : TauCeti.W1p volume unitIntervalOpen p} (hv : v ∈ w1pLeftZeroSubmodule p)
    (y : Icc (0 : ℝ) 1) :
    |TauCeti.W1p.intervalRepresentativeL zero_lt_one v y| ≤
      (1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ *
        (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal q)
          (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ (1 - δ) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let w := TauCeti.W1p.intervalRepresentativeL zero_lt_one v
  let γ : ℝ → ℝ := fun t ↦ w (projIcc 0 1 zero_le_one t)
  set α : ℝ := 1 / δ
  have hα : 1 < α := one_lt_one_div hδ0 hδ1
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  -- Step 1: Fundamental theorem of calculus along the absolutely continuous representative `γ`
  -- composed with the `C¹` function `s ↦ ‖s‖ ^ α`.
  let φ : ℝ → ℝ := fun s ↦ ‖s‖ ^ α
  have hφ : ContDiff ℝ 1 φ := contDiff_norm_rpow hα
  have hγ_ac01 : AbsolutelyContinuousOnInterval γ 0 1 :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one v
  have hsub : uIcc 0 y.val ⊆ uIcc 0 1 := by
    rw [uIcc_of_le y.property.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right y.property.2
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 y.val := hγ_ac01.mono hsub
  have hγ_deriv01 : ∀ᵐ t, t ∈ uIoc 0 1 → HasDerivAt γ (TauCeti.W1p.gradient v t) t :=
    TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one v
  have hsub_oc : uIoc 0 y.val ⊆ uIoc 0 1 := by
    rw [uIoc_of_le y.property.1, uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc_right y.property.2
  have hγ_deriv : ∀ᵐ t, t ∈ uIoc 0 y.val → HasDerivAt γ (TauCeti.W1p.gradient v t) t :=
    hγ_deriv01.mono fun t ht hmem ↦ ht (hsub_oc hmem)
  have hftc : ∫ z in 0..y.val, fderiv ℝ φ (γ z) (TauCeti.W1p.gradient v z) =
      φ (γ y.val) - φ (γ 0) :=
    hγ_ac.integral_fderiv_apply_eq_sub hγ_deriv hφ
  have hγ0 : γ 0 = 0 := by
    have hv0 := (mem_w1pLeftZeroSubmodule_iff_intervalRepresentativeL_zero v).1 hv
    simpa only [γ, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)] using hv0
  have hφ0 : φ (γ 0) = 0 := by
    simp only [φ, hγ0, norm_zero, Real.zero_rpow hα_pos.ne']
  have hφy : φ (γ y.val) = |w y| ^ α := by
    simp only [φ, γ, projIcc_of_mem zero_le_one y.property, Real.norm_eq_abs]
  -- Step 2: Estimate `|w y| ^ α` by the integral over `(0, 1)` of `α * |γ z| ^ (α - 1) * |v_z z|`.
  have hint_comp : IntervalIntegrable
      (fun z ↦ ‖fderiv ℝ φ (γ z) (TauCeti.W1p.gradient v z)‖) volume 0 y.val := by
    have hcomp_ac : AbsolutelyContinuousOnInterval (φ ∘ γ) 0 y.val :=
      hγ_ac.comp_of_contDiffAt fun _ _ ↦ hφ.contDiffAt
    have hae_der : deriv (φ ∘ γ) =ᵐ[volume.restrict (uIoc 0 y.val)]
        fun z ↦ fderiv ℝ φ (γ z) (TauCeti.W1p.gradient v z) := by
      apply (ae_restrict_iff' measurableSet_uIoc).2
      filter_upwards [hγ_deriv] with z hz hmem
      exact (HasFDerivAt.comp_hasDerivAt z
        (hφ.differentiable one_ne_zero (γ z)).hasFDerivAt (hz hmem)).deriv
    exact (hcomp_ac.intervalIntegrable_deriv.congr_ae hae_der).norm
  have hcont_weight : Continuous (fun z : ℝ ↦ α * ‖γ z‖ ^ (α - 1)) :=
    continuous_const.mul
      ((w.continuous.comp continuous_projIcc).norm.rpow_const fun _ ↦ Or.inr hα1_pos.le)
  have hint_grad01 : IntervalIntegrable (fun z ↦ ‖TauCeti.W1p.gradient v z‖) volume 0 1 := by
    have hint_on : IntegrableOn (TauCeti.W1p.gradient v) (Ioo 0 1) volume :=
      (Lp.memLp (TauCeti.W1p.gradient v)).integrable Fact.out
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint_on).norm
  have hint_prod01 : IntervalIntegrable
      (fun z ↦ α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖) volume 0 1 :=
    hint_grad01.continuousOn_mul hcont_weight.continuousOn
  have hint_prod_y : IntervalIntegrable
      (fun z ↦ α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖) volume 0 y.val :=
    hint_prod01.mono_set hsub
  have hpt_fderiv : ∀ z, ‖fderiv ℝ φ (γ z) (TauCeti.W1p.gradient v z)‖ ≤
      α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖ := fun z ↦ by
    calc ‖fderiv ℝ φ (γ z) (TauCeti.W1p.gradient v z)‖
        ≤ ‖fderiv ℝ φ (γ z)‖ * ‖TauCeti.W1p.gradient v z‖ :=
          (fderiv ℝ φ (γ z)).le_opNorm _
      _ = α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖ := by
          rw [norm_fderiv_norm_id_rpow (γ z) hα]
  have hstep1 : |w y| ^ α ≤
      ∫ z in Ioo (0 : ℝ) 1, α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖ := by
    have hwy_eq : |w y| ^ α = ‖∫ z in 0..y.val, fderiv ℝ φ (γ z) (TauCeti.W1p.gradient v z)‖ := by
      rw [hftc, hφ0, sub_zero, hφy, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc |w y| ^ α
        = ‖∫ z in 0..y.val, fderiv ℝ φ (γ z) (TauCeti.W1p.gradient v z)‖ := hwy_eq
      _ ≤ ∫ z in 0..y.val, ‖fderiv ℝ φ (γ z) (TauCeti.W1p.gradient v z)‖ :=
          intervalIntegral.norm_integral_le_integral_norm y.property.1
      _ ≤ ∫ z in 0..y.val, α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖ :=
          intervalIntegral.integral_mono_on y.property.1 hint_comp hint_prod_y
            fun z _ ↦ hpt_fderiv z
      _ ≤ ∫ z in 0..1, α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖ :=
          intervalIntegral.integral_mono_interval le_rfl y.property.1 y.property.2
            (Eventually.of_forall fun z ↦ by positivity) hint_prod01
      _ = ∫ z in Ioo (0 : ℝ) 1, α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖ := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  -- Step 3: Apply Hölder's inequality with conjugate exponents `r = q / (α - 1)` and `p.toReal`.
  set r : ℝ := q / (α - 1)
  have hr_pos : 0 < r := div_pos hq_pos hα1_pos
  have hconj_eq : p.toReal⁻¹ + r⁻¹ = 1 := by
    have h1 : δ * (1 / q + 1 - 1 / p.toReal) / δ = (1 / q) / δ := congrArg (· / δ) hδ
    rw [mul_div_cancel_left₀ _ hδ0.ne'] at h1
    have h2 : (1 / q) / δ = α / q := by
      simp only [α]
      ring
    rw [h2] at h1
    have h3 : r⁻¹ = α / q - 1 / q := by
      simp only [r, inv_div, sub_div]
    rw [h3, ← one_div]
    linarith
  have hrp : r.HolderConjugate p.toReal :=
    (Real.holderConjugate_iff.mpr ⟨hp_real, hconj_eq⟩).symm
  let f : ℝ → ℝ := fun z ↦ ‖γ z‖ ^ (α - 1)
  have hf_cont : Continuous f :=
    (w.continuous.comp continuous_projIcc).norm.rpow_const fun _ ↦ Or.inr hα1_pos.le
  have hf_memLp : MemLp f (ENNReal.ofReal r) μ := by
    have hftop : MemLp f ⊤ μ :=
      memLp_top_of_bound hf_cont.aestronglyMeasurable (‖w‖ ^ (α - 1))
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (w.norm_coe_le_norm _) hα1_pos.le)
    exact hftop.mono_exponent le_top
  have hg_memLp : MemLp (TauCeti.W1p.gradient v) (ENNReal.ofReal p.toReal) μ := by
    have hg := Lp.memLp (TauCeti.W1p.gradient v)
    rwa [ENNReal.ofReal_toReal hp_top]
  have hholder := integral_mul_norm_le_Lp_mul_Lq hrp hf_memLp hg_memLp
  -- Identify the integral on the left and both norms on the right.
  have hInt_lhs : ∫ z in Ioo (0 : ℝ) 1, α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖ =
      α * ∫ z, ‖f z‖ * ‖TauCeti.W1p.gradient v z‖ ∂μ := by
    calc ∫ z in Ioo (0 : ℝ) 1, α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖
        = ∫ z, α * (‖f z‖ * ‖TauCeti.W1p.gradient v z‖) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            simp only [f, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc]
      _ = α * ∫ z, ‖f z‖ * ‖TauCeti.W1p.gradient v z‖ ∂μ := integral_const_mul _ _
  set A := (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal q) μ).toReal
  have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
  have hInt_f : (∫ z, ‖f z‖ ^ r ∂μ) ^ (1 / r) = A ^ (α - 1) := by
    have hf_pow : ∫ z, ‖f z‖ ^ r ∂μ = ∫ z in Ioo (0 : ℝ) 1, |TauCeti.W1p.value v z| ^ q := by
      have hae_val := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v
      refine integral_congr_ae (hae_val.symm.mono fun z hz ↦ ?_)
      dsimp only at hz ⊢
      have hfn : ‖f z‖ = |γ z| ^ (α - 1) := by
        simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rw [hfn, ← Real.rpow_mul (abs_nonneg _),
        mul_div_cancel₀ _ hα1_pos.ne', ← hz]
    rw [hf_pow, ← eLpNorm_value_ofReal_toReal_rpow_eq_setIntegral v hq_pos,
      ← Real.rpow_mul hA_nonneg]
    congr 1
    simp only [r]
    field_simp
  have hInt_g : (∫ z, ‖TauCeti.W1p.gradient v z‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) =
      ‖TauCeti.W1p.gradient v‖ := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hgrad_int := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (TauCeti.W1p.gradient v)
    simp only [coe_unitIntervalOpen] at hgrad_int
    rw [hgrad_int, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hstep2 : |w y| ^ α ≤ α * A ^ (α - 1) * ‖TauCeti.W1p.gradient v‖ := by
    calc |w y| ^ α
        ≤ ∫ z in Ioo (0 : ℝ) 1, α * ‖γ z‖ ^ (α - 1) * ‖TauCeti.W1p.gradient v z‖ := hstep1
      _ = α * ∫ z, ‖f z‖ * ‖TauCeti.W1p.gradient v z‖ ∂μ := hInt_lhs
      _ ≤ α * ((∫ z, ‖f z‖ ^ r ∂μ) ^ (1 / r) *
            (∫ z, ‖TauCeti.W1p.gradient v z‖ ^ p.toReal ∂μ) ^ (1 / p.toReal)) :=
          mul_le_mul_of_nonneg_left hholder hα_pos.le
      _ = α * A ^ (α - 1) * ‖TauCeti.W1p.gradient v‖ := by
          rw [hInt_f, hInt_g, mul_assoc]
  -- Step 4: Raise both sides to the `δ`-th power and simplify the exponents.
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hstep2 hδ0.le
  have hlhs : (|w y| ^ α) ^ δ = |w y| := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    have hαδ : α * δ = 1 := one_div_mul_cancel hδ0.ne'
    rw [hαδ, Real.rpow_one]
  have hrhs : (α * A ^ (α - 1) * ‖TauCeti.W1p.gradient v‖) ^ δ =
      (1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ * A ^ (1 - δ) := by
    rw [Real.mul_rpow (mul_nonneg hα_pos.le (Real.rpow_nonneg hA_nonneg _)) (norm_nonneg _),
      Real.mul_rpow hα_pos.le (Real.rpow_nonneg hA_nonneg _),
      ← Real.rpow_mul hA_nonneg]
    have hα_rpow : α ^ δ = 1 / δ ^ δ := by
      simp only [α]
      rw [Real.div_rpow zero_le_one hδ0.le, Real.one_rpow]
    have hexpA : (α - 1) * δ = 1 - δ := by
      simp only [α]
      field_simp
    rw [hα_rpow, hexpA]
    ring
  rwa [hlhs, hrhs] at hpow

/-- Supremum-norm Gagliardo–Nirenberg interpolation on $W^{1,p}_{[0]}(0, 1)$ for the continuous
representative on `[0, 1]`. -/
theorem norm_intervalRepresentativeL_le_of_mem_w1pLeftZeroSubmodule
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {q δ : ℝ} (hq : 1 < q) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : δ * (1 / q + 1 - 1 / p.toReal) = 1 / q)
    {v : TauCeti.W1p volume unitIntervalOpen p} (hv : v ∈ w1pLeftZeroSubmodule p) :
    ‖TauCeti.W1p.intervalRepresentativeL zero_lt_one v‖ ≤
      (1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ *
        (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal q)
          (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ (1 - δ) := by
  have hB_nonneg : 0 ≤ (1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ *
      (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal q)
        (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ (1 - δ) := by
    positivity
  refine (ContinuousMap.norm_le _ hB_nonneg).2 fun y ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_intervalRepresentativeL_le_of_mem_w1pLeftZeroSubmodule hp hp_top hq hδ0 hδ1 hδ hv y

/-- Essential-supremum Gagliardo–Nirenberg interpolation on $W^{1,p}_{[0]}(0, 1)$: for
`1 < p < ∞`, `1 < q`, and `0 < δ < 1` satisfying `δ * (1 / q + 1 - 1 / p.toReal) = 1 / q`,
`‖v‖_{L^\infty(0, 1)} ≤ (1 / δ ^ δ) * ‖v_y‖_{L^p(0, 1)} ^ δ * ‖v‖_{L^q(0, 1)} ^ (1 - δ)`. -/
theorem eLpNorm_value_top_toReal_le_of_mem_w1pLeftZeroSubmodule
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {q δ : ℝ} (hq : 1 < q) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : δ * (1 / q + 1 - 1 / p.toReal) = 1 / q)
    {v : TauCeti.W1p volume unitIntervalOpen p} (hv : v ∈ w1pLeftZeroSubmodule p) :
    (eLpNorm (TauCeti.W1p.value v) ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal ≤
      (1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ *
        (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal q)
          (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ (1 - δ) := by
  rw [eLpNorm_value_top_toReal_eq_norm_intervalRepresentativeL]
  exact norm_intervalRepresentativeL_le_of_mem_w1pLeftZeroSubmodule hp hp_top hq hδ0 hδ1 hδ hv

/-- Pointwise Gagliardo–Nirenberg interpolation on $W^{1,p}_{[0]}(0, 1)$ parameterized directly by
real exponents `p, q ∈ (1, +∞)` and `δ ∈ (0, 1)`. -/
theorem abs_intervalRepresentativeL_le_of_mem_w1pLeftZeroSubmodule_ofReal
    (p : ℝ) {q δ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hq : 1 < q) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : δ * (1 / q + 1 - 1 / p) = 1 / q)
    {v : TauCeti.W1p volume unitIntervalOpen (ENNReal.ofReal p)}
    (hv : v ∈ w1pLeftZeroSubmodule (ENNReal.ofReal p))
    (y : Icc (0 : ℝ) 1) :
    |TauCeti.W1p.intervalRepresentativeL zero_lt_one v y| ≤
      (1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ *
        (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal q)
          (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ (1 - δ) := by
  have hp_enn : 1 < ENNReal.ofReal p := (ENNReal.one_lt_ofReal).2 hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hδ' : δ * (1 / q + 1 - 1 / (ENNReal.ofReal p).toReal) = 1 / q := by
    rwa [ENNReal.toReal_ofReal hp_pos.le]
  exact abs_intervalRepresentativeL_le_of_mem_w1pLeftZeroSubmodule
    hp_enn ENNReal.ofReal_ne_top hq hδ0 hδ1 hδ' hv y

/-- Essential-supremum Gagliardo–Nirenberg interpolation on $W^{1,p}_{[0]}(0, 1)$ parameterized
directly by real exponents `p, q ∈ (1, +∞)` and `δ ∈ (0, 1)`. -/
theorem eLpNorm_value_top_toReal_le_of_mem_w1pLeftZeroSubmodule_ofReal
    (p : ℝ) {q δ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hq : 1 < q) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : δ * (1 / q + 1 - 1 / p) = 1 / q)
    {v : TauCeti.W1p volume unitIntervalOpen (ENNReal.ofReal p)}
    (hv : v ∈ w1pLeftZeroSubmodule (ENNReal.ofReal p)) :
    (eLpNorm (TauCeti.W1p.value v) ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal ≤
      (1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ *
        (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal q)
          (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ (1 - δ) := by
  rw [eLpNorm_value_top_toReal_eq_norm_intervalRepresentativeL]
  have hB_nonneg : 0 ≤ (1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ *
      (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal q)
        (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ (1 - δ) := by
    positivity
  refine (ContinuousMap.norm_le _ hB_nonneg).2 fun y ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_intervalRepresentativeL_le_of_mem_w1pLeftZeroSubmodule_ofReal p hp hq hδ0 hδ1 hδ hv y

/-! ### Weighted $L^2$–$L^{1+r}$ interpolation on $W^{1,2}_{[0]}(0, 1)$ -/

/-- Multiplicative $L^2$–$L^{1+r}$ interpolation on $W^{1,2}_{[0]}(0, 1)$: for `0 < r < 1` and
`v ∈ w1pLeftZeroSubmodule 2`, `‖v‖_{L^2(0, 1)} ^ ((3 + r) / 2)` is bounded by
`((3 + r) / 2) * ‖v_y‖_{L^2(0, 1)} * ‖v‖_{L^{1+r}(0, 1)} ^ ((1 + r) / 2)`. -/
theorem norm_value_rpow_le_mul_gradient_mul_eLpNorm_rpow
    {v : TauCeti.W1p volume unitIntervalOpen 2} (hv : v ∈ w1pLeftZeroSubmodule 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖TauCeti.W1p.value v‖ ^ ((3 + r) / 2) ≤
      (3 + r) / 2 * ‖TauCeti.W1p.gradient v‖ *
        (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal (1 + r))
          (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ ((1 + r) / 2) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  set δ : ℝ := 2 / (3 + r)
  have h3r_pos : 0 < 3 + r := by linarith
  have hδ0 : 0 < δ := div_pos two_pos h3r_pos
  have hδ1 : δ < 1 := (div_lt_one h3r_pos).2 (by linarith)
  have hq : 1 < 1 + r := by linarith
  have hδ_rel : δ * (1 / (1 + r) + 1 - 1 / (2 : ℝ≥0∞).toReal) = 1 / (1 + r) := by
    rw [ENNReal.toReal_ofNat]
    have h1r : 1 + r ≠ 0 := by linarith
    simp only [δ]
    field_simp
    ring
  have hgn := eLpNorm_value_top_toReal_le_of_mem_w1pLeftZeroSubmodule
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    hq hδ0 hδ1 hδ_rel hv
  have hv_le_top : ‖TauCeti.W1p.value v‖ ≤
      (eLpNorm (TauCeti.W1p.value v) ⊤ μ).toReal :=
    norm_value_le_eLpNorm_value_top_toReal v
  have hv_le : ‖TauCeti.W1p.value v‖ ≤
      (1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ *
        (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal (1 + r)) μ).toReal ^ (1 - δ) :=
    hv_le_top.trans hgn
  set A := (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal (1 + r)) μ).toReal
  have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
  have hexp_pos : 0 < (3 + r) / 2 := by positivity
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hv_le hexp_pos.le
  have hrhs : ((1 / δ ^ δ) * ‖TauCeti.W1p.gradient v‖ ^ δ * A ^ (1 - δ)) ^ ((3 + r) / 2) =
      (3 + r) / 2 * ‖TauCeti.W1p.gradient v‖ * A ^ ((1 + r) / 2) := by
    have h1 : 0 ≤ 1 / δ ^ δ := by positivity
    have h2 : 0 ≤ ‖TauCeti.W1p.gradient v‖ ^ δ := Real.rpow_nonneg (norm_nonneg _) _
    have h3 : 0 ≤ A ^ (1 - δ) := Real.rpow_nonneg hA_nonneg _
    rw [Real.mul_rpow (mul_nonneg h1 h2) h3, Real.mul_rpow h1 h2,
      Real.div_rpow zero_le_one (Real.rpow_nonneg hδ0.le _), Real.one_rpow,
      ← Real.rpow_mul hδ0.le, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hA_nonneg]
    have hδ_mul : δ * ((3 + r) / 2) = 1 := by
      simp only [δ]
      field_simp
    have h1_sub_δ : (1 - δ) * ((3 + r) / 2) = (1 + r) / 2 := by
      simp only [δ]
      field_simp
      ring
    rw [hδ_mul, Real.rpow_one, Real.rpow_one, h1_sub_δ]
    simp only [δ]
    field_simp
  rwa [hrhs] at hpow

/-- Weighted $L^2$–$L^{1+r}$ interpolation on $W^{1,2}_{[0]}(0, 1)$ in $L^{1+r}$-norm form: for
`0 < r < 1`, `0 < ε`, and `v ∈ w1pLeftZeroSubmodule 2`, `‖v‖_{L^2(0, 1)} ^ ((3 + r) / 2)` is
bounded by `(3 + r) * ε / 2 * ‖v_y‖_{L^2(0, 1)} ^ 2` plus
`(3 + r) / (8 * ε) * ‖v‖_{L^{1+r}(0, 1)} ^ (1 + r)`. -/
theorem norm_value_rpow_le_gradient_sq_add_eLpNorm_rpow
    {v : TauCeti.W1p volume unitIntervalOpen 2} (hv : v ∈ w1pLeftZeroSubmodule 2)
    {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ‖TauCeti.W1p.value v‖ ^ ((3 + r) / 2) ≤
      (3 + r) * ε / 2 * ‖TauCeti.W1p.gradient v‖ ^ 2 +
        (3 + r) / (8 * ε) *
          (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal (1 + r))
            (volume.restrict (Ioo (0 : ℝ) 1))).toReal ^ (1 + r) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  set A := (eLpNorm (TauCeti.W1p.value v) (ENNReal.ofReal (1 + r)) μ).toReal
  set a := ‖TauCeti.W1p.gradient v‖
  set b := A ^ ((1 + r) / 2)
  have hm := norm_value_rpow_le_mul_gradient_mul_eLpNorm_rpow hv hr0 hr1
  have hyoung : a * b ≤ ε * a ^ 2 + b ^ 2 / (4 * ε) := by
    have h4ε : 0 < 4 * ε := by positivity
    rw [← sub_nonneg]
    have hsq : 0 ≤ (2 * ε * a - b) ^ 2 / (4 * ε) :=
      div_nonneg (sq_nonneg (2 * ε * a - b)) h4ε.le
    convert hsq using 1
    field_simp
    ring
  have hb_sq : b ^ 2 = A ^ (1 + r) := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 1
    norm_num
  have hc_pos : 0 ≤ (3 + r) / 2 := by positivity
  calc ‖TauCeti.W1p.value v‖ ^ ((3 + r) / 2)
      ≤ (3 + r) / 2 * (a * b) := by simpa only [mul_assoc] using hm
    _ ≤ (3 + r) / 2 * (ε * a ^ 2 + b ^ 2 / (4 * ε)) :=
        mul_le_mul_of_nonneg_left hyoung hc_pos
    _ = (3 + r) * ε / 2 * a ^ 2 + (3 + r) / (8 * ε) * b ^ 2 := by
        field_simp
        ring
    _ = (3 + r) * ε / 2 * a ^ 2 + (3 + r) / (8 * ε) * A ^ (1 + r) := by
        rw [hb_sq]

/-- Weighted $L^2$–$L^{1+r}$ interpolation on $W^{1,2}_{[0]}(0, 1)$ in integral form: for
`0 < r < 1`, `0 < ε`, and `v ∈ w1pLeftZeroSubmodule 2`, `‖v‖_{L^2(0, 1)} ^ ((3 + r) / 2)` is
bounded by `(3 + r) * ε / 2 * ‖v_y‖_{L^2(0, 1)} ^ 2` plus
`(3 + r) / (8 * ε) * ∫ y in (0, 1), |v(y)| ^ (1 + r)`. -/
theorem norm_value_rpow_le_gradient_sq_add_setIntegral
    {v : TauCeti.W1p volume unitIntervalOpen 2} (hv : v ∈ w1pLeftZeroSubmodule 2)
    {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ‖TauCeti.W1p.value v‖ ^ ((3 + r) / 2) ≤
      (3 + r) * ε / 2 * ‖TauCeti.W1p.gradient v‖ ^ 2 +
        (3 + r) / (8 * ε) *
          ∫ y in Ioo (0 : ℝ) 1, |TauCeti.W1p.value v y| ^ (1 + r) := by
  rw [← eLpNorm_value_ofReal_toReal_rpow_eq_setIntegral v (by linarith : 0 < 1 + r)]
  exact norm_value_rpow_le_gradient_sq_add_eLpNorm_rpow hv hr0 hr1 hε

/-! ### Non-vacuity and strict separation $W^{1,p}_0(0, 1) \subsetneq W^{1,p}_{[0]}(0, 1)$ -/

/-- The coordinate class `t ↦ t` on `(0, 1)` has left-endpoint trace `0`. -/
@[simp↓]
theorem leftTraceL_intervalCoord {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    leftTraceL (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := p)) = 0 := by
  rw [leftTraceL_def, ContinuousLinearMap.comp_apply,
    TauCeti.W1p.intervalTraceL_intervalCoord zero_lt_one]
  rfl

/-- The coordinate class `t ↦ t` on `(0, 1)` belongs to $W^{1,p}_{[0]}(0, 1)$. -/
theorem intervalCoord_mem_w1pLeftZeroSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := p) ∈ w1pLeftZeroSubmodule p := by
  rw [mem_w1pLeftZeroSubmodule_iff, leftTraceL_intervalCoord]

/-- The coordinate class `t ↦ t` on `(0, 1)` does not belong to the two-sided zero-trace space
$W^{1,p}_0(0, 1)$, since its right-endpoint trace at `1` equals `1 ≠ 0`. -/
theorem intervalCoord_notMem_w1p0Submodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := p) ∉
      TauCeti.w1p0Submodule volume unitIntervalOpen p := by
  intro hmem
  have htr0 : TauCeti.W1p.intervalTraceL zero_lt_one
      (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := p)) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hmem
  rw [TauCeti.W1p.intervalTraceL_intervalCoord zero_lt_one] at htr0
  exact one_ne_zero (congrArg Prod.snd htr0)

/-- The zero-boundary space $W^{1,p}_0(0, 1)$ is strictly contained in $W^{1,p}_{[0]}(0, 1)$ for
every `1 ≤ p ≤ ∞`. -/
theorem w1p0Submodule_lt_w1pLeftZeroSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (TauCeti.w1p0Submodule volume unitIntervalOpen p).toSubmodule < w1pLeftZeroSubmodule p :=
  lt_of_le_not_ge (w1p0Submodule_le_w1pLeftZeroSubmodule p) fun hle ↦
    intervalCoord_notMem_w1p0Submodule p (hle (intervalCoord_mem_w1pLeftZeroSubmodule p))

/-- Concrete non-vacuity verification on `intervalCoord` (`t ↦ t` on `(0, 1)`): its weak gradient
has unit $L^2(0, 1)$ norm, it lies in `w1pLeftZeroSubmodule 2 \ w1p0Submodule`, and it satisfies the
weighted $L^2$–$L^{1+r}$ interpolation inequality for every `0 < r < 1` and `0 < ε`. -/
theorem intervalCoord_norm_value_rpow_le {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    let u : TauCeti.W1p volume unitIntervalOpen 2 :=
      TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)
    u ∈ w1pLeftZeroSubmodule 2 ∧
      u ∉ TauCeti.w1p0Submodule volume unitIntervalOpen 2 ∧
      ‖TauCeti.W1p.gradient u‖ = 1 ∧
      ‖TauCeti.W1p.value u‖ ^ ((3 + r) / 2) ≤
        (3 + r) * ε / 2 +
          (3 + r) / (8 * ε) * ∫ y in Ioo (0 : ℝ) 1, |TauCeti.W1p.value u y| ^ (1 + r) := by
  intro u
  have hu_mem : u ∈ w1pLeftZeroSubmodule 2 := intervalCoord_mem_w1pLeftZeroSubmodule 2
  have hu_notMem : u ∉ TauCeti.w1p0Submodule volume unitIntervalOpen 2 :=
    intervalCoord_notMem_w1p0Submodule 2
  have hgrad_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 = 1 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
    have hae : (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [TauCeti.W1p.gradient_intervalCoord (a := 0) (b := 1) (p := 2)] with x hx
      dsimp only [u]
      rw [hx]
      norm_num
    change ∫ x in Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient u x‖ ^ 2 = 1
    rw [integral_congr_ae hae]
    simp
  have hgrad_norm : ‖TauCeti.W1p.gradient u‖ = 1 := by
    nlinarith [norm_nonneg (TauCeti.W1p.gradient u)]
  have hinterp := norm_value_rpow_le_gradient_sq_add_setIntegral hu_mem hr0 hr1 hε
  rw [hgrad_norm, one_pow, mul_one] at hinterp
  exact ⟨hu_mem, hu_notMem, hgrad_norm, hinterp⟩

end Papers.arxiv_2408_10378
