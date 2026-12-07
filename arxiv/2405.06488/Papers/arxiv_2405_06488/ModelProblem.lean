module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Novo, Eduardo Terrés, "Can Neural
   Networks learn Finite Elements?", arXiv:2405.06488 (v2), https://arxiv.org/abs/2405.06488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Steady One-Dimensional Convection–Diffusion Model Problem and Singular-Perturbation Limit

This module formalizes the continuous analytical theory of the steady one-dimensional
convection–diffusion boundary value problem studied by Novo and Terrés (`arXiv:2405.06488v2`),
under standard Lean axioms:

* **Ambient Sobolev spaces and trace-zero operators on `(0, 1)`**: `unitOpenInterval`, `UnitL2`,
  `H1UnitInterval`, `H10UnitInterval`, and the continuous linear projections `h10ValueL`,
  `h10GradL`, and `h10RepL`, with endpoint vanishing, the fundamental theorem of calculus,
  skew-symmetry `⟪u', v⟫_{L²(0,1)} = -⟪v', u⟫_{L²(0,1)}`, and Poincaré/Sobolev-supremum bounds.
* **Weak formulation and Lax–Milgram well-posedness**: `modelRhsFunctional`,
  `convectionDiffusionBilin ε`, coercivity for `ε > 0`, and existence, uniqueness, and
  non-vanishing of `weakModelSolution hε`.
* **Classical boundary value problem, closed-form solution, and classical-to-weak equivalence**:
  `IsClassicalModelSolution ε u`, smoothness and interior positivity of `exactModelSolution ε`,
  classical uniqueness on `[0, 1]` via integrating factors and Rolle's theorem, lifting to
  `exactModelSolutionH10 hε`, and exact identification with `weakModelSolution hε` and its
  continuous representative on `[0, 1]`.
* **Singular-perturbation limit as `ε → 0⁺`**: the reduced inviscid solution `limitSolution`
  (`G(x) = x`) solving `G'(x) = 1` and `G(0) = 0` while failing `G(1) = 0`, sharp boundary-layer
  bounds `0 ≤ G(x) - u_ε(x) ≤ exp((x - 1) / ε)` on `[0, 1]`, pointwise convergence on `[0, 1)`,
  and the `L²(0, 1)` bound `∫ x in (0 : ℝ)..1, (u_ε(x) - G(x)) ^ 2 < ε / 2` implying `L²(0, 1)`
  convergence as `ε → 0⁺`.

## Main declarations

* `Papers.arxiv_2405_06488.unitOpenInterval`, `Papers.arxiv_2405_06488.UnitL2`,
  `Papers.arxiv_2405_06488.H1UnitInterval`, `Papers.arxiv_2405_06488.H10UnitInterval`
* `Papers.arxiv_2405_06488.h10ValueL`, `Papers.arxiv_2405_06488.h10GradL`,
  `Papers.arxiv_2405_06488.h10RepL`
* `Papers.arxiv_2405_06488.inner_h10GradL_h10ValueL_swap`,
  `Papers.arxiv_2405_06488.inner_h10GradL_h10ValueL_self`,
  `Papers.arxiv_2405_06488.norm_h10ValueL_le_norm_h10GradL`,
  `Papers.arxiv_2405_06488.norm_sq_le_two_mul_norm_h10GradL_sq`
* `Papers.arxiv_2405_06488.unitConstOneL2`, `Papers.arxiv_2405_06488.modelRhsFunctional`,
  `Papers.arxiv_2405_06488.convectionDiffusionBilin`,
  `Papers.arxiv_2405_06488.IsWeakModelSolution`,
  `Papers.arxiv_2405_06488.isCoercive_convectionDiffusionBilin`,
  `Papers.arxiv_2405_06488.weakModelSolution`,
  `Papers.arxiv_2405_06488.existsUnique_isWeakModelSolution`
* `Papers.arxiv_2405_06488.IsClassicalModelSolution`,
  `Papers.arxiv_2405_06488.exactModelSolution`,
  `Papers.arxiv_2405_06488.isClassicalModelSolution_exactModelSolution`,
  `Papers.arxiv_2405_06488.eqOn_exactModelSolution_of_isClassicalModelSolution`,
  `Papers.arxiv_2405_06488.exactModelSolutionH10`,
  `Papers.arxiv_2405_06488.exactModelSolutionH10_eq_weakModelSolution`,
  `Papers.arxiv_2405_06488.h10RepL_weakModelSolution_apply`
* `Papers.arxiv_2405_06488.limitSolution`,
  `Papers.arxiv_2405_06488.limitSolution_sub_exactModelSolution_le_exp`,
  `Papers.arxiv_2405_06488.integral_exactModelSolution_sub_limitSolution_sq_lt`,
  `Papers.arxiv_2405_06488.integral_exactModelSolution_sub_limitSolution_sq_le`,
  `Papers.arxiv_2405_06488.tendsto_integral_exactModelSolution_sub_limitSolution_sq`

## Source correspondence

* `NN_fem_v_final_3.tex` (`arXiv:2405.06488v2`):
  * Section 2, `\eqref{eq_model}` (lines 111–116): `IsClassicalModelSolution`,
    `exactModelSolution`, `isClassicalModelSolution_exactModelSolution`,
    `eqOn_exactModelSolution_of_isClassicalModelSolution`.
  * Section 2, `\eqref{eq_model2}` (lines 116–120): `H10UnitInterval`, `convectionDiffusionBilin`,
    `modelRhsFunctional`, `IsWeakModelSolution`, `weakModelSolution`,
    `existsUnique_isWeakModelSolution`, `exactModelSolutionH10_eq_weakModelSolution`,
    `h10RepL_weakModelSolution_apply`.
  * Section 3.2 (lines 488–491): `limitSolution`, `deriv_limitSolution`, `limitSolution_zero`,
    `limitSolution_one`, `not_isClassicalModelSolution_limitSolution`,
    `limitSolution_sub_exactModelSolution_le_exp`,
    `integral_exactModelSolution_sub_limitSolution_sq_le`,
    `tendsto_integral_exactModelSolution_sub_limitSolution_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06488

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal Gradient InnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

/-! ### Ambient Spaces and Continuous Linear Projections on `(0, 1)` -/

/-- The open unit interval `(0, 1)` as an open subset of `ℝ`. -/
abbrev unitOpenInterval : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Definitional unfolding of `unitOpenInterval`. -/
theorem unitOpenInterval_def : unitOpenInterval = ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := by rfl

/-- Coercion of `unitOpenInterval` to `Set ℝ`. -/
theorem coe_unitOpenInterval : (unitOpenInterval : Set ℝ) = Ioo (0 : ℝ) 1 := by rfl

/-- The open unit interval `(0, 1)` is nonempty. -/
theorem nonempty_unitOpenInterval : (unitOpenInterval : Set ℝ).Nonempty :=
  nonempty_Ioo.mpr zero_lt_one

/-- The open unit interval `(0, 1)` is bounded. -/
theorem isBounded_unitOpenInterval : Bornology.IsBounded (unitOpenInterval : Set ℝ) :=
  Metric.isBounded_Ioo 0 1

local instance instIsFiniteMeasureRestrictUnitOpenInterval :
    IsFiniteMeasure (volume.restrict (unitOpenInterval : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- The Hilbert space `L²(0, 1)` of square-integrable real functions on `(0, 1)`. -/
abbrev UnitL2 : Type := Lp ℝ 2 (volume.restrict (unitOpenInterval : Set ℝ))

/-- The first-order Sobolev space `H¹(0, 1) = W^{1,2}(0, 1)`. -/
abbrev H1UnitInterval : Type := TauCeti.W1p volume unitOpenInterval 2

/-- The homogeneous Dirichlet Sobolev space `H_0^1(0, 1) = W_0^{1,2}(0, 1)`. -/
abbrev H10UnitInterval : Type := TauCeti.W1p0 volume unitOpenInterval 2

/-- Continuous linear embedding `H_0^1(0, 1) →L[ℝ] L²(0, 1)` reading off the `L²` value component.
-/
def h10ValueL : H10UnitInterval →L[ℝ] UnitL2 := TauCeti.W1p0.valueL

/-- Definitional unfolding of `h10ValueL`. -/
theorem h10ValueL_def : h10ValueL = TauCeti.W1p0.valueL := by rfl

@[simp, grind =]
theorem h10ValueL_apply (u : H10UnitInterval) :
    h10ValueL u = TauCeti.W1p.value (u : H1UnitInterval) := by simp [h10ValueL]

/-- Continuous linear weak-derivative operator `H_0^1(0, 1) →L[ℝ] L²(0, 1)`. -/
def h10GradL : H10UnitInterval →L[ℝ] UnitL2 :=
  TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume unitOpenInterval 2).toSubmodule.subtypeL

/-- Definitional unfolding of `h10GradL`. -/
theorem h10GradL_def :
    h10GradL = TauCeti.W1p.gradientL.comp
      (TauCeti.w1p0Submodule volume unitOpenInterval 2).toSubmodule.subtypeL := by rfl

@[simp, grind =]
theorem h10GradL_apply (u : H10UnitInterval) :
    h10GradL u = TauCeti.W1p.gradient (u : H1UnitInterval) := by
  rw [h10GradL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.gradientL_apply]

/-- Continuous linear embedding `H_0^1(0, 1) →L[ℝ] C([0, 1], ℝ)` taking each Sobolev class to its
unique continuous representative on `[0, 1]`. -/
def h10RepL : H10UnitInterval →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp
    (TauCeti.w1p0Submodule volume unitOpenInterval 2).toSubmodule.subtypeL

/-- Definitional unfolding of `h10RepL`. -/
theorem h10RepL_def :
    h10RepL = (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp
      (TauCeti.w1p0Submodule volume unitOpenInterval 2).toSubmodule.subtypeL := by rfl

@[simp, grind =]
theorem h10RepL_apply (u : H10UnitInterval) :
    h10RepL u = TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1UnitInterval) := by
  simp [h10RepL]

/-- The `L²` value map `h10ValueL` on `H_0^1(0, 1)` is injective. -/
theorem h10ValueL_injective : Function.Injective h10ValueL := fun _ _ h ↦
  Subtype.ext (TauCeti.W1p.ext_value (by simpa only [h10ValueL_apply] using h))

/-- The `L²` value map `h10ValueL : H_0^1(0, 1) →L[ℝ] L²(0, 1)` has dense range. -/
theorem denseRange_h10ValueL : DenseRange h10ValueL := TauCeti.W1p0.denseRange_valueL_two

/-- The continuous-representative map `h10RepL` on `H_0^1(0, 1)` is injective. -/
theorem h10RepL_injective : Function.Injective h10RepL :=
  (TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one).comp Subtype.val_injective

/-- Almost everywhere on `(0, 1)`, `h10ValueL u` agrees with `h10RepL u`. -/
theorem h10ValueL_ae_eq_h10RepL (u : H10UnitInterval) :
    (h10ValueL u : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
      fun t ↦ h10RepL u (projIcc 0 1 zero_le_one t) := by
  rw [h10ValueL_apply, h10RepL_apply]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u.1

/-- Every `u ∈ H_0^1(0, 1)` has vanishing continuous representative at `0`. -/
theorem h10RepL_zero (u : H10UnitInterval) :
    h10RepL u ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  have h := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2
  rw [h10RepL_apply]; rw [TauCeti.W1p.intervalTraceL_apply] at h; exact congrArg Prod.fst h

/-- Every `u ∈ H_0^1(0, 1)` has vanishing continuous representative at `1`. -/
theorem h10RepL_one (u : H10UnitInterval) :
    h10RepL u ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
  have h := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2
  rw [h10RepL_apply]; rw [TauCeti.W1p.intervalTraceL_apply] at h; exact congrArg Prod.snd h

/-- Fundamental theorem of calculus on `H_0^1(0, 1)`: `h10RepL u t = ∫ s in (0 : ℝ)..t.1, u'(s)`. -/
theorem integral_h10GradL_eq_h10RepL (u : H10UnitInterval) (t : Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t.1, h10GradL u s = h10RepL u t := by
  have h := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u.1
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ t
  have h0 := h10RepL_zero u; rw [h10RepL_apply] at h0
  rw [h10GradL_apply, h10RepL_apply, h, h0, sub_zero]

/-- The weak derivative of every `u ∈ H_0^1(0, 1)` integrates to `0` over `(0, 1)`. -/
theorem integral_h10GradL_eq_zero (u : H10UnitInterval) : ∫ s in (0 : ℝ)..1, h10GradL u s = 0 := by
  simpa only [h10RepL_one] using integral_h10GradL_eq_h10RepL u ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-! ### One-Dimensional Calculus, Skew-Symmetry, and Poincaré Inequality on `H_0^1(0, 1)` -/

private lemma integral_zero_one_congr_ae {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

/-- The `L²(0, 1)` inner product expressed as an interval integral from `0` to `1`. -/
theorem inner_unitL2_eq_intervalIntegral (f g : UnitL2) :
    ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma inner_h10GradL_h10ValueL_eq_integral_rep (u v : H10UnitInterval) :
    ⟪h10GradL u, h10ValueL v⟫_ℝ =
      ∫ x in (0 : ℝ)..1, h10GradL u x * h10RepL v (projIcc 0 1 zero_le_one x) := by
  rw [inner_unitL2_eq_intervalIntegral]
  refine integral_zero_one_congr_ae ?_
  filter_upwards [h10ValueL_ae_eq_h10RepL v] with x hx
  rw [hx]

/-- Skew-symmetry of the convective pairing on `H_0^1(0, 1)`:
`⟪u', v⟫_{L²(0,1)} = -⟪v', u⟫_{L²(0,1)}`. -/
theorem inner_h10GradL_h10ValueL_swap (u v : H10UnitInterval) :
    ⟪h10GradL u, h10ValueL v⟫_ℝ = -⟪h10GradL v, h10ValueL u⟫_ℝ := by
  rw [inner_h10GradL_h10ValueL_eq_integral_rep, inner_h10GradL_h10ValueL_eq_integral_rep]
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one u.1 v.1
  have htu : TauCeti.W1p.intervalTraceL zero_lt_one u.1 = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2
  rw [htu, Prod.fst_zero, Prod.snd_zero, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hcomm :
      (∫ t in (0 : ℝ)..1, h10GradL v t * h10RepL u (projIcc 0 1 zero_le_one t)) =
        ∫ t in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one u.1 (projIcc 0 1 zero_le_one t) *
            TauCeti.W1p.gradient v.1 t :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp only [h10GradL_apply, h10RepL_apply, mul_comm]
  have hlhs :
      (∫ x in (0 : ℝ)..1, h10GradL u x * h10RepL v (projIcc 0 1 zero_le_one x)) =
        ∫ t in (0 : ℝ)..1,
          TauCeti.W1p.gradient u.1 t *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one v.1 (projIcc 0 1 zero_le_one t) :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp only [h10GradL_apply, h10RepL_apply]
  rw [hcomm, hibp, neg_neg, hlhs]

/-- Orthogonality `⟪u', u⟫_{L²(0,1)} = 0` on `H_0^1(0, 1)`. -/
theorem inner_h10GradL_h10ValueL_self (u : H10UnitInterval) :
    ⟪h10GradL u, h10ValueL u⟫_ℝ = 0 := by linarith [inner_h10GradL_h10ValueL_swap u u]

/-- Pointwise Sobolev bound `‖h10RepL u t‖ ≤ ‖h10GradL u‖` on `[0, 1]` for `u ∈ H_0^1(0, 1)`. -/
theorem norm_h10RepL_apply_le_norm_h10GradL (u : H10UnitInterval) (t : Icc (0 : ℝ) 1) :
    ‖h10RepL u t‖ ≤ ‖h10GradL u‖ := by
  rw [← integral_h10GradL_eq_h10RepL u t, intervalIntegral.integral_of_le t.2.1]
  have hint : IntegrableOn (fun s ↦ ‖h10GradL u s‖) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (h10GradL u)).norm.integrable (by norm_num)
  have h1 : ‖∫ s in Ioc (0 : ℝ) t.1, h10GradL u s‖ ≤ ∫ s in Ioo (0 : ℝ) t.1, ‖h10GradL u s‖ := by
    rw [← integral_Ioc_eq_integral_Ioo]; exact norm_integral_le_integral_norm _
  have h2 : ∫ s in Ioo (0 : ℝ) t.1, ‖h10GradL u s‖ ≤ ∫ s in Ioo (0 : ℝ) 1, ‖h10GradL u s‖ :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right t.2.2))
  have h3 := Lp.integral_norm_le_mul_norm (h10GradL u)
  simp only [Measure.restrict_apply_univ, Opens.coe_mk, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at h3
  exact (h1.trans h2).trans h3

/-- Supremum-norm Sobolev inequality `‖h10RepL u‖ ≤ ‖h10GradL u‖` on `H_0^1(0, 1)`. -/
theorem norm_h10RepL_le_norm_h10GradL (u : H10UnitInterval) : ‖h10RepL u‖ ≤ ‖h10GradL u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (norm_h10RepL_apply_le_norm_h10GradL u)

/-- Poincaré inequality `‖h10ValueL u‖ ≤ ‖h10GradL u‖` on `H_0^1(0, 1)`. -/
theorem norm_h10ValueL_le_norm_h10GradL (u : H10UnitInterval) : ‖h10ValueL u‖ ≤ ‖h10GradL u‖ := by
  have hsq : ‖h10ValueL u‖ ^ 2 ≤ ‖h10GradL u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h10ValueL u)]
    have hconst : ∫ _ in (unitOpenInterval : Set ℝ), ‖h10GradL u‖ ^ 2 = ‖h10GradL u‖ ^ 2 := by simp
    rw [← hconst]
    refine integral_mono_ae (Lp.memLp (h10ValueL u)).norm.integrable_sq (integrable_const _) ?_
    filter_upwards [h10ValueL_ae_eq_h10RepL u] with x hx
    rw [hx]
    exact sq_le_sq.mpr (by
      simpa only [abs_norm] using
        norm_h10RepL_apply_le_norm_h10GradL u (projIcc 0 1 zero_le_one x))
  nlinarith [norm_nonneg (h10ValueL u), norm_nonneg (h10GradL u)]

/-- Hilbert graph-norm decomposition `‖u‖ ^ 2 = ‖h10ValueL u‖ ^ 2 + ‖h10GradL u‖ ^ 2`. -/
theorem norm_sq_eq_norm_h10ValueL_sq_add_norm_h10GradL_sq (u : H10UnitInterval) :
    ‖u‖ ^ 2 = ‖h10ValueL u‖ ^ 2 + ‖h10GradL u‖ ^ 2 := by
  rw [h10ValueL_apply, h10GradL_apply]
  exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.1

/-- Equivalence of the `H¹` graph norm and `H_0^1` seminorm: `‖u‖ ^ 2 ≤ 2 * ‖h10GradL u‖ ^ 2`. -/
theorem norm_sq_le_two_mul_norm_h10GradL_sq (u : H10UnitInterval) :
    ‖u‖ ^ 2 ≤ 2 * ‖h10GradL u‖ ^ 2 := by
  rw [norm_sq_eq_norm_h10ValueL_sq_add_norm_h10GradL_sq]
  nlinarith [norm_h10ValueL_le_norm_h10GradL u, norm_nonneg (h10ValueL u), norm_nonneg (h10GradL u)]

/-- The weak-derivative operator `h10GradL` is injective on `H_0^1(0, 1)`. -/
theorem h10GradL_injective : Function.Injective h10GradL := by
  refine (injective_iff_map_eq_zero h10GradL).mpr fun u hu ↦ ?_
  have hsq := norm_sq_le_two_mul_norm_h10GradL_sq u
  rw [hu, norm_zero, sq (0 : ℝ), mul_zero, mul_zero] at hsq
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])

/-! ### Weak Variational Formulation and Lax–Milgram Well-Posedness -/

/-- The constant function `1` as an element of `L²(0, 1)`. -/
def unitConstOneL2 : UnitL2 := Lp.const 2 (volume.restrict (unitOpenInterval : Set ℝ)) (1 : ℝ)

/-- Definitional unfolding of `unitConstOneL2`. -/
theorem unitConstOneL2_def :
    unitConstOneL2 = Lp.const 2 (volume.restrict (unitOpenInterval : Set ℝ)) (1 : ℝ) := by rfl

/-- Almost everywhere on `(0, 1)`, `unitConstOneL2` evaluates to `1`. -/
theorem unitConstOneL2_ae :
    (unitConstOneL2 : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] fun _ ↦ (1 : ℝ) :=
  Lp.coeFn_const 2 (volume.restrict (unitOpenInterval : Set ℝ)) 1

/-- Pairing `unitConstOneL2` with `f ∈ L²(0, 1)` computes the interval integral `∫_0^1 f`. -/
theorem inner_unitConstOneL2_eq_integral (f : UnitL2) :
    ⟪unitConstOneL2, f⟫_ℝ = ∫ x in (0 : ℝ)..1, f x := by
  rw [inner_unitL2_eq_intervalIntegral]
  refine integral_zero_one_congr_ae ?_
  filter_upwards [unitConstOneL2_ae] with x hx
  rw [hx, one_mul]

/-- The constant function `1` in `L²(0, 1)` is nonzero. -/
theorem unitConstOneL2_ne_zero : unitConstOneL2 ≠ 0 := by
  intro h0
  have hinner := inner_unitConstOneL2_eq_integral unitConstOneL2
  have hint : ∫ x in (0 : ℝ)..1, unitConstOneL2 x = 1 := by
    rw [integral_zero_one_congr_ae unitConstOneL2_ae]; simp
  rw [hint, h0, inner_zero_left] at hinner
  norm_num at hinner

/-- Right-hand-side forcing functional `v ↦ (1, v)_{L²(0,1)}` on `H_0^1(0, 1)`. -/
def modelRhsFunctional : StrongDual ℝ H10UnitInterval := h10ValueL.gelfandDual unitConstOneL2

/-- Definitional unfolding of `modelRhsFunctional`. -/
theorem modelRhsFunctional_def : modelRhsFunctional = h10ValueL.gelfandDual unitConstOneL2 := by rfl

@[simp, grind =]
theorem modelRhsFunctional_apply (v : H10UnitInterval) :
    modelRhsFunctional v = ⟪unitConstOneL2, h10ValueL v⟫_ℝ := by
  simp only [modelRhsFunctional, ContinuousLinearMap.gelfandDual_apply]

/-- Integral representation of `modelRhsFunctional` via `h10ValueL`. -/
theorem modelRhsFunctional_eq_integral_h10ValueL (v : H10UnitInterval) :
    modelRhsFunctional v = ∫ x in (0 : ℝ)..1, h10ValueL v x := by
  rw [modelRhsFunctional_apply, inner_unitConstOneL2_eq_integral]

/-- Integral representation of `modelRhsFunctional` via `h10RepL`. -/
theorem modelRhsFunctional_eq_integral (v : H10UnitInterval) :
    modelRhsFunctional v = ∫ x in (0 : ℝ)..1, h10RepL v (projIcc 0 1 zero_le_one x) := by
  rw [modelRhsFunctional_eq_integral_h10ValueL]
  exact integral_zero_one_congr_ae (h10ValueL_ae_eq_h10RepL v)

/-- The constant-forcing functional `modelRhsFunctional` on `H_0^1(0, 1)` is nonzero. -/
theorem modelRhsFunctional_ne_zero : modelRhsFunctional ≠ 0 := by
  rw [modelRhsFunctional_def]
  exact fun h ↦ unitConstOneL2_ne_zero
    (h10ValueL.gelfandDual_injective denseRange_h10ValueL (h.trans (map_zero _).symm))

/-- Continuous bilinear form `a_ε(u, v) = ε (u', v')_{L²(0,1)} + (u', v)_{L²(0,1)}` on
`H_0^1(0, 1)`. -/
def convectionDiffusionBilin (ε : ℝ) : H10UnitInterval →L[ℝ] H10UnitInterval →L[ℝ] ℝ :=
  ε • (h10GradL.gelfandDual.comp h10GradL) + h10ValueL.gelfandDual.comp h10GradL

/-- Definitional unfolding of `convectionDiffusionBilin`. -/
theorem convectionDiffusionBilin_def (ε : ℝ) :
    convectionDiffusionBilin ε =
      ε • (h10GradL.gelfandDual.comp h10GradL) + h10ValueL.gelfandDual.comp h10GradL := by rfl

@[simp, grind =]
theorem convectionDiffusionBilin_apply (ε : ℝ) (u v : H10UnitInterval) :
    convectionDiffusionBilin ε u v =
      ε * ⟪h10GradL u, h10GradL v⟫_ℝ + ⟪h10GradL u, h10ValueL v⟫_ℝ := by
  simp only [convectionDiffusionBilin, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.gelfandDual_apply, smul_eq_mul]

/-- Weak variational solution predicate on `H_0^1(0, 1)`. -/
def IsWeakModelSolution (ε : ℝ) (u : H10UnitInterval) : Prop :=
  ∀ v : H10UnitInterval, convectionDiffusionBilin ε u v = modelRhsFunctional v

/-- Definitional unfolding of `IsWeakModelSolution`. -/
theorem isWeakModelSolution_def (ε : ℝ) (u : H10UnitInterval) :
    IsWeakModelSolution ε u =
      (∀ v : H10UnitInterval, convectionDiffusionBilin ε u v = modelRhsFunctional v) := by rfl

@[simp, grind =]
theorem isWeakModelSolution_iff (ε : ℝ) (u : H10UnitInterval) :
    IsWeakModelSolution ε u ↔
      ∀ v : H10UnitInterval, convectionDiffusionBilin ε u v = modelRhsFunctional v := by rfl

/-- Diagonal energy identity `convectionDiffusionBilin ε u u = ε * ‖h10GradL u‖ ^ 2`. -/
theorem convectionDiffusionBilin_self (ε : ℝ) (u : H10UnitInterval) :
    convectionDiffusionBilin ε u u = ε * ‖h10GradL u‖ ^ 2 := by
  rw [convectionDiffusionBilin_apply, inner_h10GradL_h10ValueL_self, add_zero,
    real_inner_self_eq_norm_sq]

/-- Quantitative coercivity lower bound `(ε / 2) * ‖u‖ ^ 2 ≤ convectionDiffusionBilin ε u u`. -/
theorem half_mul_norm_sq_le_convectionDiffusionBilin_self {ε : ℝ} (hε : 0 < ε)
    (u : H10UnitInterval) : (ε / 2) * ‖u‖ ^ 2 ≤ convectionDiffusionBilin ε u u := by
  rw [convectionDiffusionBilin_self]
  linarith [mul_le_mul_of_nonneg_left (norm_sq_le_two_mul_norm_h10GradL_sq u) (half_pos hε).le]

/-- Explicit continuity bound `|a_ε(u, v)| ≤ (|ε| + 1) * ‖u‖ * ‖v‖` on `H_0^1(0, 1)`. -/
theorem abs_convectionDiffusionBilin_le (ε : ℝ) (u v : H10UnitInterval) :
    |convectionDiffusionBilin ε u v| ≤ (|ε| + 1) * ‖u‖ * ‖v‖ := by
  rw [convectionDiffusionBilin_apply]
  have hgu : ‖h10GradL u‖ ≤ ‖u‖ := h10GradL_apply u ▸ TauCeti.W1p.norm_gradient_le u.1
  have hgv : ‖h10GradL v‖ ≤ ‖v‖ := h10GradL_apply v ▸ TauCeti.W1p.norm_gradient_le v.1
  have hvv : ‖h10ValueL v‖ ≤ ‖v‖ := h10ValueL_apply v ▸ TauCeti.W1p.norm_value_le v.1
  have h1 : |ε * ⟪h10GradL u, h10GradL v⟫_ℝ| ≤ |ε| * (‖u‖ * ‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hgu hgv (norm_nonneg _) (norm_nonneg _)))
      (abs_nonneg ε)
  have h2 : |⟪h10GradL u, h10ValueL v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hgu hvv (norm_nonneg _) (norm_nonneg _))
  linarith [abs_add_le (ε * ⟪h10GradL u, h10GradL v⟫_ℝ) ⟪h10GradL u, h10ValueL v⟫_ℝ]

/-- For every `ε > 0`, `convectionDiffusionBilin ε` is coercive on `H_0^1(0, 1)`. -/
theorem isCoercive_convectionDiffusionBilin {ε : ℝ} (hε : 0 < ε) :
    IsCoercive (convectionDiffusionBilin ε) :=
  ⟨ε / 2, half_pos hε, fun u ↦ by
    simpa only [sq, mul_assoc] using half_mul_norm_sq_le_convectionDiffusionBilin_self hε u⟩

/-- The unique Lax–Milgram weak solution in `H_0^1(0, 1)` for `ε > 0`. -/
def weakModelSolution {ε : ℝ} (hε : 0 < ε) : H10UnitInterval :=
  (isCoercive_convectionDiffusionBilin hε).solutionOfFunctional modelRhsFunctional

/-- Definitional unfolding of `weakModelSolution`. -/
theorem weakModelSolution_def {ε : ℝ} (hε : 0 < ε) :
    weakModelSolution hε =
      (isCoercive_convectionDiffusionBilin hε).solutionOfFunctional modelRhsFunctional := by rfl

@[grind =]
theorem convectionDiffusionBilin_weakModelSolution {ε : ℝ} (hε : 0 < ε) (v : H10UnitInterval) :
    convectionDiffusionBilin ε (weakModelSolution hε) v = modelRhsFunctional v :=
  (isCoercive_convectionDiffusionBilin hε).apply_solutionOfFunctional_eq modelRhsFunctional v

/-- The Lax–Milgram solution `weakModelSolution hε` satisfies `IsWeakModelSolution ε`. -/
theorem isWeakModelSolution_weakModelSolution {ε : ℝ} (hε : 0 < ε) :
    IsWeakModelSolution ε (weakModelSolution hε) := convectionDiffusionBilin_weakModelSolution hε

/-- Any weak solution `u ∈ H_0^1(0, 1)` for `ε > 0` equals `weakModelSolution hε`. -/
theorem eq_weakModelSolution_of_isWeakModelSolution {ε : ℝ} (hε : 0 < ε) {u : H10UnitInterval}
    (hu : IsWeakModelSolution ε u) : u = weakModelSolution hε :=
  (isCoercive_convectionDiffusionBilin hε).eq_solutionOfFunctional hu

/-- Existence and uniqueness of the weak solution in `H_0^1(0, 1)` for every `ε > 0`. -/
theorem existsUnique_isWeakModelSolution {ε : ℝ} (hε : 0 < ε) :
    ∃! u : H10UnitInterval, IsWeakModelSolution ε u :=
  (isCoercive_convectionDiffusionBilin hε).existsUnique_forall_eq modelRhsFunctional

/-- For every `ε > 0`, `weakModelSolution hε` is nonzero. -/
theorem weakModelSolution_ne_zero {ε : ℝ} (hε : 0 < ε) : weakModelSolution hε ≠ 0 := fun h0 ↦
  modelRhsFunctional_ne_zero <| ContinuousLinearMap.ext fun v ↦ by
    rw [zero_apply, ← convectionDiffusionBilin_weakModelSolution hε v, h0, map_zero, zero_apply]

/-! ### Classical Boundary Value Problem and Closed-Form Exact Solution -/

/-- Classical boundary value problem predicate: `u ∈ C([0, 1]) ∩ C²(0, 1)` solves
`-ε u''(x) + u'(x) = 1` on `(0, 1)` with `u(0) = u(1) = 0`. -/
def IsClassicalModelSolution (ε : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, -ε * iteratedDeriv 2 u x + deriv u x = 1) ∧ u 0 = 0 ∧ u 1 = 0

/-- Definitional unfolding of `IsClassicalModelSolution`. -/
theorem isClassicalModelSolution_def (ε : ℝ) (u : ℝ → ℝ) :
    IsClassicalModelSolution ε u =
      (ContinuousOn u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, -ε * iteratedDeriv 2 u x + deriv u x = 1) ∧ u 0 = 0 ∧ u 1 = 0) := by
  rfl

@[simp, grind =]
theorem isClassicalModelSolution_iff (ε : ℝ) (u : ℝ → ℝ) :
    IsClassicalModelSolution ε u ↔
      ContinuousOn u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, -ε * iteratedDeriv 2 u x + deriv u x = 1) ∧ u 0 = 0 ∧ u 1 = 0 := by
  rfl

/-- Exact closed-form exponential boundary-layer solution
`u_ε(x) = x - (exp(x / ε) - 1) / (exp(1 / ε) - 1)`. -/
def exactModelSolution (ε x : ℝ) : ℝ := x - (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1)

/-- Definitional unfolding of `exactModelSolution`. -/
theorem exactModelSolution_def (ε x : ℝ) :
    exactModelSolution ε x = x - (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) := by rfl

private lemma exp_one_div_sub_one_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.exp (1 / ε) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

private lemma exp_one_div_sub_one_ne_zero {ε : ℝ} (hε : 0 < ε) : Real.exp (1 / ε) - 1 ≠ 0 :=
  (exp_one_div_sub_one_pos hε).ne'

/-- The closed-form solution `exactModelSolution ε` is smooth (`ContDiff ℝ ⊤`) on all of `ℝ`. -/
theorem contDiff_exactModelSolution (ε : ℝ) : ContDiff ℝ ⊤ (exactModelSolution ε) := by
  have heq : exactModelSolution ε =
      fun x ↦ x - (Real.exp (x * ε⁻¹) - 1) * (Real.exp (1 / ε) - 1)⁻¹ :=
    funext fun _ ↦ by simp [exactModelSolution, div_eq_mul_inv]
  rw [heq]; fun_prop

private lemma hasDerivAt_exactModelSolution (ε x : ℝ) :
    HasDerivAt (exactModelSolution ε)
      (1 - Real.exp (x / ε) / (ε * (Real.exp (1 / ε) - 1))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y / ε) (1 / ε) x := (hasDerivAt_id x).div_const ε
  have h3 := (hasDerivAt_id x).sub (((h1.exp).sub_const 1).div_const (Real.exp (1 / ε) - 1))
  exact h3.congr_deriv (by rw [mul_one_div, div_div, mul_comm ε])

/-- First derivative of `exactModelSolution ε` on `ℝ`. -/
theorem deriv_exactModelSolution (ε x : ℝ) :
    deriv (exactModelSolution ε) x = 1 - Real.exp (x / ε) / (ε * (Real.exp (1 / ε) - 1)) :=
  (hasDerivAt_exactModelSolution ε x).deriv

private lemma hasDerivAt_deriv_exactModelSolution (ε x : ℝ) :
    HasDerivAt (deriv (exactModelSolution ε))
      (-Real.exp (x / ε) / (ε ^ 2 * (Real.exp (1 / ε) - 1))) x := by
  rw [funext (deriv_exactModelSolution ε)]
  have h1 : HasDerivAt (fun y : ℝ ↦ y / ε) (1 / ε) x := (hasDerivAt_id x).div_const ε
  have h2 := (hasDerivAt_const x 1).sub (h1.exp.div_const (ε * (Real.exp (1 / ε) - 1)))
  exact h2.congr_deriv (by rw [zero_sub, mul_one_div, div_div, ← mul_assoc, ← sq, neg_div])

/-- Second derivative of `exactModelSolution ε` on `ℝ`. -/
theorem iteratedDeriv_two_exactModelSolution (ε x : ℝ) :
    iteratedDeriv 2 (exactModelSolution ε) x =
      -Real.exp (x / ε) / (ε ^ 2 * (Real.exp (1 / ε) - 1)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_exactModelSolution ε x).deriv

/-- Left boundary value `exactModelSolution ε 0 = 0`. -/
@[simp, grind =]
theorem exactModelSolution_zero (ε : ℝ) : exactModelSolution ε 0 = 0 := by simp [exactModelSolution]

/-- Right boundary value `exactModelSolution ε 1 = 0` for `ε > 0`. -/
theorem exactModelSolution_one {ε : ℝ} (hε : 0 < ε) : exactModelSolution ε 1 = 0 := by
  rw [exactModelSolution, div_self (exp_one_div_sub_one_ne_zero hε), sub_self]

/-- Pointwise differential equation `-ε u_ε''(x) + u_ε'(x) = 1` for `ε > 0` and all `x : ℝ`. -/
theorem ode_exactModelSolution {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    -ε * iteratedDeriv 2 (exactModelSolution ε) x + deriv (exactModelSolution ε) x = 1 := by
  rw [iteratedDeriv_two_exactModelSolution, deriv_exactModelSolution]
  have hne1 : ε ≠ 0 := hε.ne'
  have hne2 : Real.exp (1 / ε) - 1 ≠ 0 := exp_one_div_sub_one_ne_zero hε
  field_simp; ring

/-- Strict interior positivity `0 < exactModelSolution ε x` for `ε > 0` and `x ∈ (0, 1)`. -/
theorem exactModelSolution_pos_on_Ioo {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < exactModelSolution ε x := by
  have hconv := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / ε))
    (by positivity : (0 : ℝ) ≠ 1 / ε) (sub_pos.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_one_div] at hconv
  rw [exactModelSolution]
  linarith [(div_lt_iff₀ (exp_one_div_sub_one_pos hε)).mpr (show Real.exp (x / ε) - 1 <
    x * (Real.exp (1 / ε) - 1) by linarith)]

/-- For every `ε > 0`, `exactModelSolution ε` solves `IsClassicalModelSolution ε`. -/
theorem isClassicalModelSolution_exactModelSolution {ε : ℝ} (hε : 0 < ε) :
    IsClassicalModelSolution ε (exactModelSolution ε) :=
  ⟨(contDiff_exactModelSolution ε).continuous.continuousOn,
    (contDiff_exactModelSolution ε).contDiffOn.of_le le_top,
    fun x _ ↦ ode_exactModelSolution hε x, exactModelSolution_zero ε, exactModelSolution_one hε⟩

private lemma eq_of_hasDerivAt_zero_on_Ioo {g : ℝ → ℝ}
    (hg : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 y) {a b : ℝ} (hab : a < b)
    (ha : 0 < a) (hb : b < 1) : g a = g b := by
  have hIcc : Icc a b ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo ha hb
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hab
    (fun y hy ↦ (hg y (hIcc hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hg y (hIcc (Ioo_subset_Icc_self hy))).differentiableAt.differentiableWithinAt)
  rw [(hg ξ (hIcc (Ioo_subset_Icc_self hξ))).deriv] at hslope
  have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne')
  exact (sub_eq_zero.mp hsub).symm

/-- Classical uniqueness on `[0, 1]`: for `ε > 0`, every solution of `IsClassicalModelSolution ε`
coincides with `exactModelSolution ε` throughout `[0, 1]`. -/
theorem eqOn_exactModelSolution_of_isClassicalModelSolution {ε : ℝ} (hε : 0 < ε) {u : ℝ → ℝ}
    (hu : IsClassicalModelSolution ε u) : EqOn u (exactModelSolution ε) (Icc 0 1) := by
  rcases hu with ⟨hu_cont, hu_c2, hu_ode, hu0, hu1⟩
  let w : ℝ → ℝ := fun x ↦ u x - exactModelSolution ε x
  have hw_cont : ContinuousOn w (Icc 0 1) :=
    hu_cont.sub (contDiff_exactModelSolution ε).continuous.continuousOn
  have hw0 : w 0 = 0 := by simp [w, hu0]
  have hw1 : w 1 = 0 := by simp [w, hu1, exactModelSolution_one hε]
  have hu_c1_deriv : ContDiffOn ℝ 1 (deriv u) (Ioo 0 1) :=
    hu_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hu_diff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ u x := fun x hx ↦
    (hu_c2.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)
  have hdu_diff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) x := fun x hx ↦
    (hu_c1_deriv.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero
  have hw_diff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ w x := fun x hx ↦
    (hu_diff x hx).sub (hasDerivAt_exactModelSolution ε x).differentiableAt
  have hdw_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv w x = deriv u x - deriv (exactModelSolution ε) x := fun x hx ↦
    deriv_sub (hu_diff x hx) (hasDerivAt_exactModelSolution ε x).differentiableAt
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x / ε) * deriv w x
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 x := by
    intro x hx
    have hexp_d : HasDerivAt (fun y : ℝ ↦ Real.exp (-y / ε))
        (Real.exp (-x / ε) * (-1 / ε)) x :=
      (by simpa [neg_div] using ((hasDerivAt_id x).neg).div_const ε :
        HasDerivAt (fun y : ℝ ↦ -y / ε) (-1 / ε) x).exp
    have hdw_d : HasDerivAt (deriv w)
        (iteratedDeriv 2 u x - iteratedDeriv 2 (exactModelSolution ε) x) x := by
      have h1 : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdu_diff x hx).hasDerivAt
      have h2 : HasDerivAt (deriv (exactModelSolution ε))
          (iteratedDeriv 2 (exactModelSolution ε) x) x := by
        rw [iteratedDeriv_two_exactModelSolution]
        exact hasDerivAt_deriv_exactModelSolution ε x
      refine (h1.sub h2).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hdw_eq y hy
    refine (hexp_d.mul hdw_d).congr_deriv ?_
    have hε_ne : ε ≠ 0 := hε.ne'
    have hrel : iteratedDeriv 2 u x - iteratedDeriv 2 (exactModelSolution ε) x =
        deriv w x / ε := by
      rw [hdw_eq x hx, eq_div_iff hε_ne]
      linarith [hu_ode x hx, ode_exactModelSolution hε x]
    rw [hrel]; field_simp; ring
  obtain ⟨c, hc, hwc⟩ := exists_deriv_eq_zero zero_lt_one hw_cont (hw0.trans hw1.symm)
  have hgc : g c = 0 := by simp [g, hwc]
  have hdw_zero : ∀ x ∈ Ioo (0 : ℝ) 1, deriv w x = 0 := by
    intro x hx
    have hgx : g x = 0 := by
      rcases lt_trichotomy x c with hxc | rfl | hcx
      · exact (eq_of_hasDerivAt_zero_on_Ioo hg_deriv hxc hx.1 hc.2).trans hgc
      · exact hgc
      · exact (eq_of_hasDerivAt_zero_on_Ioo hg_deriv hcx hc.1 hx.2).symm.trans hgc
    exact (mul_eq_zero.mp hgx).resolve_left (Real.exp_ne_zero _)
  intro x hx
  suffices hwx : w x = 0 from sub_eq_zero.mp hwx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact hw0
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope w hx0
      (hw_cont.mono (Icc_subset_Icc_right hx.2))
      (fun y hy ↦ (hw_diff y ⟨hy.1, hy.2.trans_le hx.2⟩).differentiableWithinAt)
    rw [hdw_zero ξ ⟨hξ.1, hξ.2.trans_le hx.2⟩, hw0, sub_zero, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right hx0.ne'

/-! ### Classical-to-Weak Identification on `H_0^1(0, 1)` -/

private lemma exists_h1_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∃ U : H1UnitInterval,
      TauCeti.W1p.value U =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] f ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] deriv f ∧
      ∀ t : Icc (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one U t = f t.1 := by
  obtain ⟨U, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitOpenInterval) (p := 2) isOpen_univ (hf.contDiffOn.of_le le_top)
    isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  let fMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf.continuous.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one U = fMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one U fMap).mpr
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; exact ht
  exact ⟨U, hval, hgrad.trans (Eventually.of_forall fun _ ↦ gradient_eq_deriv'),
    fun t ↦ congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep⟩

private lemma exists_exactModelSolution_h1 (ε : ℝ) :
    ∃ U : H1UnitInterval,
      TauCeti.W1p.value U =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] exactModelSolution ε ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
        deriv (exactModelSolution ε) ∧
      ∀ t : Icc (0 : ℝ) 1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one U t = exactModelSolution ε t.1 :=
  exists_h1_of_contDiff (contDiff_exactModelSolution ε)

/-- Lift of the closed-form classical solution `exactModelSolution ε` (`ε > 0`) to `H_0^1(0, 1)`. -/
def exactModelSolutionH10 {ε : ℝ} (hε : 0 < ε) : H10UnitInterval :=
  ⟨(exists_exactModelSolution_h1 ε).choose, by
    have hrep := (exists_exactModelSolution_h1 ε).choose_spec.2.2
    apply (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one
      (exists_exactModelSolution_h1 ε).choose).mpr
    rw [TauCeti.W1p.intervalTraceL_apply, hrep ⟨0, left_mem_Icc.mpr zero_le_one⟩,
      hrep ⟨1, right_mem_Icc.mpr zero_le_one⟩, exactModelSolution_zero, exactModelSolution_one hε]
    rfl⟩

/-- Almost everywhere on `(0, 1)`, `h10ValueL (exactModelSolutionH10 hε)` equals
`exactModelSolution ε`. -/
theorem h10ValueL_exactModelSolutionH10_ae {ε : ℝ} (hε : 0 < ε) :
    (h10ValueL (exactModelSolutionH10 hε) : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
      exactModelSolution ε :=
  h10ValueL_apply (exactModelSolutionH10 hε) ▸ (exists_exactModelSolution_h1 ε).choose_spec.1

/-- Almost everywhere on `(0, 1)`, `h10GradL (exactModelSolutionH10 hε)` equals
`deriv (exactModelSolution ε)`. -/
theorem h10GradL_exactModelSolutionH10_ae {ε : ℝ} (hε : 0 < ε) :
    (h10GradL (exactModelSolutionH10 hε) : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
      deriv (exactModelSolution ε) :=
  h10GradL_apply (exactModelSolutionH10 hε) ▸ (exists_exactModelSolution_h1 ε).choose_spec.2.1

/-- The continuous representative of `exactModelSolutionH10 hε` on `[0, 1]` evaluates everywhere to
`exactModelSolution ε`. -/
@[grind =]
theorem h10RepL_exactModelSolutionH10_apply {ε : ℝ} (hε : 0 < ε) (t : Icc (0 : ℝ) 1) :
    h10RepL (exactModelSolutionH10 hε) t = exactModelSolution ε t.1 := by
  rw [h10RepL_apply]; exact (exists_exactModelSolution_h1 ε).choose_spec.2.2 t

/-- Integration by parts shows that `exactModelSolutionH10 hε` solves `IsWeakModelSolution ε`. -/
theorem isWeakModelSolution_exactModelSolutionH10 {ε : ℝ} (hε : 0 < ε) :
    IsWeakModelSolution ε (exactModelSolutionH10 hε) := by
  intro v
  have hcd_deriv : ContDiff ℝ ⊤ (deriv (exactModelSolution ε)) := by
    have heq : deriv (exactModelSolution ε) =
        fun x ↦ 1 - Real.exp (x * ε⁻¹) * (ε * (Real.exp (1 / ε) - 1))⁻¹ := by
      ext x; rw [deriv_exactModelSolution]; simp [div_eq_mul_inv]
    rw [heq]; fun_prop
  obtain ⟨U_d, _, hU_d_grad, hU_d_rep⟩ := exists_h1_of_contDiff hcd_deriv
  have hU_d_grad2 :
      TauCeti.W1p.gradient U_d =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
        iteratedDeriv 2 (exactModelSolution ε) := by
    rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one U_d v.1
  have htv : TauCeti.W1p.intervalTraceL zero_lt_one v.1 = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one v.2
  rw [htv, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hdiff_term :
      ⟪h10GradL (exactModelSolutionH10 hε), h10GradL v⟫_ℝ =
        -∫ x in (0 : ℝ)..1,
          iteratedDeriv 2 (exactModelSolution ε) x * h10RepL v (projIcc 0 1 zero_le_one x) := by
    have hlhs :
        ⟪h10GradL (exactModelSolutionH10 hε), h10GradL v⟫_ℝ =
          ∫ t in (0 : ℝ)..1,
            TauCeti.W1p.intervalRepresentativeL zero_lt_one U_d (projIcc 0 1 zero_le_one t) *
              TauCeti.W1p.gradient v.1 t := by
      rw [inner_unitL2_eq_intervalIntegral]
      refine integral_zero_one_congr_ae ?_
      filter_upwards [h10GradL_exactModelSolutionH10_ae hε, ae_restrict_mem measurableSet_Ioo]
        with t ht hmem
      rw [ht, hU_d_rep (projIcc 0 1 zero_le_one t),
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem), h10GradL_apply]
    have hrhs :
        (∫ t in (0 : ℝ)..1,
            TauCeti.W1p.gradient U_d t *
              TauCeti.W1p.intervalRepresentativeL zero_lt_one v.1 (projIcc 0 1 zero_le_one t)) =
          ∫ x in (0 : ℝ)..1,
            iteratedDeriv 2 (exactModelSolution ε) x * h10RepL v (projIcc 0 1 zero_le_one x) := by
      refine integral_zero_one_congr_ae ?_
      filter_upwards [hU_d_grad2] with x hx; rw [hx, h10RepL_apply]
    rw [hlhs, hibp, hrhs]
  have hconv_term :
      ⟪h10GradL (exactModelSolutionH10 hε), h10ValueL v⟫_ℝ =
        ∫ x in (0 : ℝ)..1,
          deriv (exactModelSolution ε) x * h10RepL v (projIcc 0 1 zero_le_one x) := by
    rw [inner_h10GradL_h10ValueL_eq_integral_rep]
    refine integral_zero_one_congr_ae ?_
    filter_upwards [h10GradL_exactModelSolutionH10_ae hε] with x hx; rw [hx]
  rw [convectionDiffusionBilin_apply, hdiff_term, hconv_term, modelRhsFunctional_eq_integral]
  have h1 : IntegrableOn
      (fun x ↦ iteratedDeriv 2 (exactModelSolution ε) x * h10RepL v (projIcc 0 1 zero_le_one x))
      (Ioo (0 : ℝ) 1) volume :=
    ((((contDiff_exactModelSolution ε).continuous_iteratedDeriv 2 le_top).mul
      ((h10RepL v).continuous.comp continuous_projIcc)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h2 : IntegrableOn
      (fun x ↦ deriv (exactModelSolution ε) x * h10RepL v (projIcc 0 1 zero_le_one x))
      (Ioo (0 : ℝ) 1) volume :=
    ((hcd_deriv.continuous.mul
      ((h10RepL v).continuous.comp continuous_projIcc)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    mul_neg, neg_add_eq_sub, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_sub h2 (h1.const_mul ε)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  calc
    deriv (exactModelSolution ε) x * h10RepL v (projIcc 0 1 zero_le_one x) -
        ε * (iteratedDeriv 2 (exactModelSolution ε) x * h10RepL v (projIcc 0 1 zero_le_one x))
      = (-ε * iteratedDeriv 2 (exactModelSolution ε) x + deriv (exactModelSolution ε) x) *
          h10RepL v (projIcc 0 1 zero_le_one x) := by ring
    _ = h10RepL v (projIcc 0 1 zero_le_one x) := by rw [ode_exactModelSolution hε x, one_mul]

/-- Exact identification `exactModelSolutionH10 hε = weakModelSolution hε`. -/
theorem exactModelSolutionH10_eq_weakModelSolution {ε : ℝ} (hε : 0 < ε) :
    exactModelSolutionH10 hε = weakModelSolution hε :=
  eq_weakModelSolution_of_isWeakModelSolution hε (isWeakModelSolution_exactModelSolutionH10 hε)

/-- For every `ε > 0` and `t ∈ [0, 1]`, `h10RepL (weakModelSolution hε) t = exactModelSolution ε t`.
-/
@[grind =]
theorem h10RepL_weakModelSolution_apply {ε : ℝ} (hε : 0 < ε) (t : Icc (0 : ℝ) 1) :
    h10RepL (weakModelSolution hε) t = exactModelSolution ε t.1 := by
  rw [← exactModelSolutionH10_eq_weakModelSolution hε, h10RepL_exactModelSolutionH10_apply]

/-- Almost everywhere on `(0, 1)`, `h10ValueL (weakModelSolution hε)` equals
`exactModelSolution ε`. -/
theorem h10ValueL_weakModelSolution_ae {ε : ℝ} (hε : 0 < ε) :
    (h10ValueL (weakModelSolution hε) : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
      exactModelSolution ε :=
  exactModelSolutionH10_eq_weakModelSolution hε ▸ h10ValueL_exactModelSolutionH10_ae hε

/-- Almost everywhere on `(0, 1)`, `h10GradL (weakModelSolution hε)` equals
`deriv (exactModelSolution ε)`. -/
theorem h10GradL_weakModelSolution_ae {ε : ℝ} (hε : 0 < ε) :
    (h10GradL (weakModelSolution hε) : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
      deriv (exactModelSolution ε) :=
  exactModelSolutionH10_eq_weakModelSolution hε ▸ h10GradL_exactModelSolutionH10_ae hε

/-! ### Singular-Perturbation Limit `G(x) = x` as `ε → 0⁺` -/

/-- The reduced inviscid (`ε = 0`) limit solution `G(x) = x` solving `G'(x) = 1` with `G(0) = 0`. -/
def limitSolution (x : ℝ) : ℝ := x

/-- Definitional unfolding of `limitSolution`. -/
theorem limitSolution_def (x : ℝ) : limitSolution x = x := by rfl

@[simp, grind =]
theorem limitSolution_apply (x : ℝ) : limitSolution x = x := by rfl

/-- The reduced limit solution satisfies `G'(x) = 1` everywhere. -/
theorem deriv_limitSolution (x : ℝ) : deriv limitSolution x = 1 := (hasDerivAt_id x).deriv

/-- The reduced limit solution satisfies the left boundary condition `G(0) = 0`. -/
theorem limitSolution_zero : limitSolution 0 = 0 := by rfl

/-- The reduced limit solution takes the value `G(1) = 1` at the right endpoint. -/
theorem limitSolution_one : limitSolution 1 = 1 := by rfl

/-- `G(x) = x` is not a classical solution of the Dirichlet BVP for any `ε : ℝ`. -/
theorem not_isClassicalModelSolution_limitSolution (ε : ℝ) :
    ¬ IsClassicalModelSolution ε limitSolution := fun h ↦
  one_ne_zero (limitSolution_one.symm.trans h.2.2.2.2)

/-- Boundary-layer discrepancy `G(x) - u_ε(x) = (exp(x / ε) - 1) / (exp(1 / ε) - 1)`. -/
theorem limitSolution_sub_exactModelSolution (ε x : ℝ) :
    limitSolution x - exactModelSolution ε x =
      (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) := by simp [exactModelSolution]

/-- For `ε > 0` and `x ∈ [0, 1]`, `0 ≤ limitSolution x - exactModelSolution ε x`. -/
theorem limitSolution_sub_exactModelSolution_nonneg {ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ limitSolution x - exactModelSolution ε x := by
  rw [limitSolution_sub_exactModelSolution]
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (div_nonneg hx.1 hε.le)))
    (exp_one_div_sub_one_pos hε).le

/-- Exponential boundary-layer upper bound `G(x) - u_ε(x) ≤ exp((x - 1) / ε)` on `[0, 1]`. -/
theorem limitSolution_sub_exactModelSolution_le_exp {ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    limitSolution x - exactModelSolution ε x ≤ Real.exp ((x - 1) / ε) := by
  rw [limitSolution_sub_exactModelSolution, div_le_iff₀ (exp_one_div_sub_one_pos hε)]
  have hprod : Real.exp ((x - 1) / ε) * Real.exp (1 / ε) = Real.exp (x / ε) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp ((x - 1) / ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hε.le)
  linarith

/-- Pointwise convergence outside the right boundary layer: for `x ∈ [0, 1)`, `u_ε(x) → G(x)`. -/
theorem tendsto_exactModelSolution_nhdsWithin_zero {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun ε ↦ exactModelSolution ε x) (𝓝[>] 0) (𝓝 (limitSolution x)) := by
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
  have hlim_sub :
      Tendsto (fun ε ↦ limitSolution x - exactModelSolution ε x) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun ε : ℝ ↦ (x - 1) / ε) (𝓝[>] 0) atBot := by
      simpa only [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hx.2) tendsto_inv_nhdsGT_zero
    refine squeeze_zero' ?_ ?_ (Real.tendsto_exp_atBot.comp hinv)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact limitSolution_sub_exactModelSolution_nonneg hε hxIcc
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact limitSolution_sub_exactModelSolution_le_exp hε hxIcc
  simpa only [sub_zero, sub_sub_cancel] using
    (tendsto_const_nhds (x := limitSolution x)).sub hlim_sub

/-- Strict `L²(0, 1)` singular-perturbation bound: for every `ε > 0`,
`∫ x in (0 : ℝ)..1, (exactModelSolution ε x - limitSolution x) ^ 2 < ε / 2`. -/
theorem integral_exactModelSolution_sub_limitSolution_sq_lt {ε : ℝ} (hε : 0 < ε) :
    (∫ x in (0 : ℝ)..1, (exactModelSolution ε x - limitSolution x) ^ 2) < ε / 2 := by
  have hcont_lhs : Continuous (fun x ↦ (exactModelSolution ε x - limitSolution x) ^ 2) :=
    ((contDiff_exactModelSolution ε).continuous.sub continuous_id).pow 2
  have hcont_rhs : Continuous (fun x ↦ Real.exp (2 * (x - 1) / ε)) := by
    have heq : (fun x : ℝ ↦ Real.exp (2 * (x - 1) / ε)) =
        fun x ↦ Real.exp (2 * (x - 1) * ε⁻¹) := funext fun _ ↦ by rw [div_eq_mul_inv]
    rw [heq]; fun_prop
  have hmono :
      (∫ x in (0 : ℝ)..1, (exactModelSolution ε x - limitSolution x) ^ 2) ≤
        ∫ x in (0 : ℝ)..1, Real.exp (2 * (x - 1) / ε) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_lhs.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) fun x hx ↦ ?_
    have hsq := pow_le_pow_left₀ (limitSolution_sub_exactModelSolution_nonneg hε hx)
      (limitSolution_sub_exactModelSolution_le_exp hε hx) 2
    have hexp_sq : (Real.exp ((x - 1) / ε)) ^ 2 = Real.exp (2 * (x - 1) / ε) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith [show (exactModelSolution ε x - limitSolution x) ^ 2 =
      (limitSolution x - exactModelSolution ε x) ^ 2 by ring]
  let F : ℝ → ℝ := fun x ↦ (ε / 2) * Real.exp (2 * (x - 1) / ε)
  have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (2 * (x - 1) / ε)) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1) / ε) (2 / ε) x := by
      simpa using (((hasDerivAt_id x).sub_const 1).const_mul 2).div_const ε
    refine ((hlin.exp).const_mul (ε / 2)).congr_deriv ?_
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont_rhs.intervalIntegrable 0 1)
  have hval : F 1 - F 0 = (ε / 2) * (1 - Real.exp (-2 / ε)) := by
    dsimp [F]
    rw [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one,
      show 2 * ((0 : ℝ) - 1) / ε = -2 / ε by ring]
    ring
  have hpos : 0 < (ε / 2) * Real.exp (-2 / ε) := by positivity
  linarith

/-- Sharp `L²(0, 1)` singular-perturbation bound: for every `ε > 0`,
`∫ x in (0 : ℝ)..1, (exactModelSolution ε x - limitSolution x) ^ 2 ≤ ε / 2`. -/
theorem integral_exactModelSolution_sub_limitSolution_sq_le {ε : ℝ} (hε : 0 < ε) :
    (∫ x in (0 : ℝ)..1, (exactModelSolution ε x - limitSolution x) ^ 2) ≤ ε / 2 :=
  (integral_exactModelSolution_sub_limitSolution_sq_lt hε).le

/-- Singular-perturbation convergence in `L²(0, 1)`:
`∫ x in (0 : ℝ)..1, (exactModelSolution ε x - limitSolution x) ^ 2 → 0` as `ε → 0⁺`. -/
theorem tendsto_integral_exactModelSolution_sub_limitSolution_sq :
    Tendsto (fun ε ↦ ∫ x in (0 : ℝ)..1, (exactModelSolution ε x - limitSolution x) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hrhs : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((continuous_id'.div_const (2 : ℝ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_div] at h0
  refine squeeze_zero' ?_ ?_ hrhs
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_exactModelSolution_sub_limitSolution_sq_le hε

/-- The reduced limit `G(x) = x` viewed in `L²(0, 1)` via `TauCeti.W1p.intervalCoord`. -/
def limitSolutionL2 : UnitL2 :=
  TauCeti.W1p.value (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2))

/-- Definitional unfolding of `limitSolutionL2`. -/
theorem limitSolutionL2_def :
    limitSolutionL2 =
      TauCeti.W1p.value (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)) := by rfl

/-- Almost everywhere on `(0, 1)`, `limitSolutionL2` agrees with `limitSolution`. -/
theorem limitSolutionL2_ae :
    (limitSolutionL2 : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] limitSolution :=
  TauCeti.W1p.value_intervalCoord

/-- The squared `L²(0, 1)` distance between `weakModelSolution hε` and `limitSolutionL2` equals
`∫_0^1 (u_ε(x) - G(x)) ^ 2 dx`. -/
theorem norm_h10ValueL_weakModelSolution_sub_limitSolutionL2_sq {ε : ℝ} (hε : 0 < ε) :
    ‖h10ValueL (weakModelSolution hε) - limitSolutionL2‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, (exactModelSolution ε x - limitSolution x) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (h10ValueL (weakModelSolution hε)) limitSolutionL2,
    h10ValueL_weakModelSolution_ae hε, limitSolutionL2_ae] with x hsub hu hl
  rw [hsub, Pi.sub_apply, hu, hl, Real.norm_eq_abs, sq_abs]

/-- `L²(0, 1)` boundary-layer bound `‖h10ValueL (weakModelSolution hε) - limitSolutionL2‖ < √(ε/2)`.
-/
theorem norm_h10ValueL_weakModelSolution_sub_limitSolutionL2_lt {ε : ℝ} (hε : 0 < ε) :
    ‖h10ValueL (weakModelSolution hε) - limitSolutionL2‖ < Real.sqrt (ε / 2) := by
  have hsq : ‖h10ValueL (weakModelSolution hε) - limitSolutionL2‖ ^ 2 < Real.sqrt (ε / 2) ^ 2 := by
    rw [norm_h10ValueL_weakModelSolution_sub_limitSolutionL2_sq hε, Real.sq_sqrt (by positivity)]
    exact integral_exactModelSolution_sub_limitSolution_sq_lt hε
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq

end Papers.arxiv_2405_06488
