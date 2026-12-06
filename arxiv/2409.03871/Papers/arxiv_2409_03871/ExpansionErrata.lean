module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03871.AuxiliaryBounds
public import Papers.arxiv_2409_03871.FunctionalExpansion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Functional-Expansion and Third-Order Resonance Counterexamples

Provides shared linear-vector-field / Carathéodory trajectory helpers and compiling counterexamples
on genuine `EuclideanSpace ℝ (Fin n)` systems satisfying all standing and local hypotheses of
`arXiv:2409.03871v1` (*Inferring Global Exponential Stability Properties using Lie-bracket
Approximations (Extended Version)*, Marc Weber, Bahman Gharesifard, Christian Ebenbauer), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_03871.errBasisVec`, `Papers.arxiv_2409_03871.errShiftMap`,
  `Papers.arxiv_2409_03871.lieDeriv_clm_field`,
  `Papers.arxiv_2409_03871.assumptionFiWith_of_clm_autonomous`,
  `Papers.arxiv_2409_03871.assumptionFiWith_of_clm_norm_le_one`,
  `Papers.arxiv_2409_03871.isGlobalTrajectory_of_hasDerivAt`,
  `Papers.arxiv_2409_03871.isGlobalTrajectory_const`: shared linear-vector-field and global
  Carathéodory trajectory constructors.
* `Papers.arxiv_2409_03871.counterexample_functional_expansion_verbatim_QV2`: refutes the
  truncated $1 \le i < l$ summation in `\label{eqn:functional-expansion:QV2}` and
  `\label{lemma:functional-expansion}` on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2409_03871.counterexample_thirdOrder_bounds_R`,
  `Papers.arxiv_2409_03871.counterexample_thirdOrder_approximation`,
  `counterexample_thirdOrder_ges`: refute `\label{lemma:bounds:R}`, and
  `\label{lemma:global-exponential-stability-result}` when
  triple power sums reach or exceed $2$ without `ThirdOrderCondition`.

## Source correspondence

* `src/{assumptions/mixed,lemmata/new-functional-expansion}.tex`:
  `\label{eqn:functional-expansion:QV2}`, `\label{eqn:functional-expansion:main}`.
* `src/lemmata/`
  `{auxiliary-bounds-R,trajectory-approximation,exponential-stability}.tex`:
  `\label{lemma:bounds:R}`,
  `\label{lemma:global-exponential-stability-result}`.

## Formalization Notes

* Formalizes counterexamples for `\label{eqn:functional-expansion:QV2}` ($1 \le i < l$ truncation)
  and super-quadratic third-order resonance ($p_i + p_j + p_m \ge 2$); see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-! ### 0. Shared linear-vector-field and calculus helpers -/

/-- Standard $k$-th Euclidean basis vector $e_k \in \mathbb{R}^n$. -/
def errBasisVec {n : ℕ} (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single k (1 : ℝ)

theorem norm_errBasisVec {n : ℕ} (k : Fin n) : ‖errBasisVec k‖ = 1 := by
  simp [errBasisVec, PiLp.norm_single]

theorem errBasisVec_ofLp {n : ℕ} (k j : Fin n) :
    (errBasisVec k).ofLp j = if j = k then 1 else 0 := by
  simp [errBasisVec]

/-- Rank-one coordinate-shift continuous linear map $x \mapsto x_{\mathrm{src}} e_{\mathrm{dst}}$
on `EuclideanSpace ℝ (Fin n)`. -/
def errShiftMap {n : ℕ} (src dst : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.proj src).smulRight (errBasisVec dst)

theorem errShiftMap_apply {n : ℕ} (src dst : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    errShiftMap src dst x = (x.ofLp src) • errBasisVec dst := rfl

theorem errShiftMap_ofLp {n : ℕ} (src dst j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (errShiftMap src dst x).ofLp j = if j = dst then x.ofLp src else 0 := by
  simp [errShiftMap_apply, errBasisVec_ofLp]

theorem norm_errShiftMap_le_one {n : ℕ} (src dst : Fin n) : ‖errShiftMap src dst‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [errShiftMap_apply, norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one, one_mul]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x src

/-- Essential spatial Lie derivative of a time-varying continuous linear vector field `A` along a
time-varying continuous linear vector field `B`. -/
theorem lieDeriv_clm_field {n : ℕ}
    (A B : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (fun s y ↦ B s y) (fun s y ↦ A s y) t x = A t (B t x) := by
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ A t z) y (B t y)) = fun y ↦ A t (B t y) := by
    funext y; rw [(A t).fderiv]
  have hc : ContinuousAt (fun y ↦ fderiv ℝ (fun z ↦ A t z) y (B t y)) x := by
    rw [heq]; exact ((A t).continuous.comp (B t).continuous).continuousAt
  rw [lieDeriv_eq_fderiv_of_continuousAt hc, (A t).fderiv]

private lemma tendsto_lie_clm_field {n : ℕ}
    (A B : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun y ↦ fderiv ℝ (fun z ↦ A t z) y (B t y)) (𝓝 x ⊓ ae volume) (𝓝 (A t (B t x))) := by
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ A t z) y (B t y)) = fun y ↦ A t (B t y) := by
    funext y; rw [(A t).fderiv]
  rw [heq]
  exact (((A t).continuous.comp (B t).continuous).tendsto x).mono_left inf_le_left

private lemma timePartial_smul_clm {n : ℕ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    timePartial (fun s y ↦ φ s • A y) t x = φ' t • A x := by
  rw [timePartial_def]; exact ((hφ t).smul_const (A x)).deriv

/-- Autonomous continuous linear vector fields whose single, double, and triple operator-norm
products are bounded by `L > 0` satisfy `AssumptionFiWith` with constant `L`. -/
theorem assumptionFiWith_of_clm_autonomous {n l : ℕ} {L : ℝ} (hL : 0 < L)
    (A : Fin (l + 1) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA1 : ∀ i, ‖A i‖ ≤ L) (hA2 : ∀ i j, ‖(A i).comp (A j)‖ ≤ L)
    (hA3 : ∀ i j m, ‖((A i).comp (A j)).comp (A m)‖ ≤ L) :
    AssumptionFiWith (fun i _t x ↦ A i x) L := by
  have hlie1 : ∀ i j, lieDeriv (fun _ y ↦ A j y) (fun _ y ↦ A i y) =
      fun _ y ↦ ((A i).comp (A j)) y := fun i j ↦ by
    ext s y k; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp k)
      (lieDeriv_clm_field (fun _ ↦ A i) (fun _ ↦ A j) s y)
  have hlip_clm : ∀ (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ‖T‖ ≤ L → ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖ := fun T hT x y ↦ by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  refine
    { L_pos := hL
      cont_f := fun _ _ ↦ continuous_const
      lip_f := fun i _ x y ↦ hlip_clm (A i) (hA1 i) x y
      zero_f := fun i _ ↦ map_zero (A i)
      diff_time_f := fun _ _ _ ↦ differentiableAt_const _
      cont_df := fun i x ↦ by simp_rw [timePartial_const]; exact continuous_const
      lip_df := fun i _ _ _ ↦ by
        simp_rw [timePartial_const, sub_self, norm_zero]; exact mul_nonneg hL.le (norm_nonneg _)
      zero_df := fun i t ↦ timePartial_const (fun y ↦ A i y) t 0
      tendsto_lie1 := fun i j t x ↦ ⟨_, tendsto_lie_clm_field (fun _ ↦ A i) (fun _ ↦ A j) t x⟩
      cont_lie1 := fun i j _ ↦ by simp_rw [hlie1 i j]; exact continuous_const
      lip_lie1 := fun i j _ x y ↦ by rw [hlie1 i j]; exact hlip_clm _ (hA2 i j) x y
      zero_lie1 := fun i j _ ↦ by rw [hlie1 i j]; exact map_zero _
      diff_time_lie1 := fun i j _ _ ↦ by rw [hlie1 i j]; exact differentiableAt_const _
      cont_dlie1 := fun i j _ ↦ by
        rw [hlie1 i j]; simp_rw [timePartial_const]; exact continuous_const
      lip_dlie1 := fun i j _ _ _ ↦ by
        rw [hlie1 i j]; simp_rw [timePartial_const, sub_self, norm_zero]
        exact mul_nonneg hL.le (norm_nonneg _)
      zero_dlie1 := fun i j t ↦ by rw [hlie1 i j]; exact timePartial_const _ t 0
      tendsto_lie2 := fun i j m t x ↦ by
        rw [hlie1 i j]
        exact ⟨_, tendsto_lie_clm_field (fun _ ↦ (A i).comp (A j)) (fun _ ↦ A m) t x⟩
      cont_lie2 := fun i j m _ ↦ by
        rw [hlie1 i j]; simp_rw [lieDeriv_clm_field (fun _ ↦ (A i).comp (A j)) (fun _ ↦ A m)]
        exact continuous_const
      lip_lie2 := fun i j m _ x y ↦ by
        rw [hlie1 i j, lieDeriv_clm_field (fun _ ↦ (A i).comp (A j)) (fun _ ↦ A m),
          lieDeriv_clm_field (fun _ ↦ (A i).comp (A j)) (fun _ ↦ A m)]
        exact hlip_clm _ (hA3 i j m) x y
      zero_lie2 := fun i j m _ ↦ by
        rw [hlie1 i j, lieDeriv_clm_field (fun _ ↦ (A i).comp (A j)) (fun _ ↦ A m),
          map_zero, map_zero] }

/-- Autonomous continuous linear vector fields of operator norm at most `1` satisfy
`AssumptionFiWith` with constant `1`. -/
theorem assumptionFiWith_of_clm_norm_le_one {n l : ℕ}
    (A : Fin (l + 1) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ i, ‖A i‖ ≤ 1) : AssumptionFiWith (fun i _t x ↦ A i x) 1 := by
  have h2 : ∀ i j, ‖(A i).comp (A j)‖ ≤ 1 := fun i j ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hA i) (hA j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  exact assumptionFiWith_of_clm_autonomous zero_lt_one A hA h2 fun i j m ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (h2 i j) (hA m) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- Any everywhere-differentiable curve `γ` with `γ t₀ = x₀` and continuous derivative
`s ↦ F s (γ s)` satisfies `IsGlobalTrajectory F t₀ x₀ γ`. -/
theorem isGlobalTrajectory_of_hasDerivAt {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hinit : γ t₀ = x₀) (hcont : Continuous (fun s ↦ F s (γ s)))
    (hderiv : ∀ s, HasDerivAt γ (F s (γ s)) s) :
    IsGlobalTrajectory F t₀ x₀ γ := by
  rw [isGlobalTrajectory_def]
  refine ⟨Differentiable.continuous fun s ↦ (hderiv s).differentiableAt,
    fun a b ↦ hcont.intervalIntegrable a b, fun t ↦ ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable t₀ t), hinit]; abel

/-- A constant curve at an equilibrium point `x₀` (`∀ s, F s x₀ = 0`) is a global trajectory. -/
theorem isGlobalTrajectory_const {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hzero : ∀ s, F s x₀ = 0) :
    IsGlobalTrajectory F t₀ x₀ (fun _ ↦ x₀) :=
  isGlobalTrajectory_of_hasDerivAt rfl (by simp_rw [hzero]; exact continuous_const)
    fun s ↦ by rw [hzero s]; exact hasDerivAt_const s x₀

private lemma integral_sin_primitive (ω : ℝ) (hω : ω ≠ 0) (t : ℝ) :
    (∫ θ in (0 : ℝ)..t, Real.sin (ω * θ)) = (1 - Real.cos (ω * t)) / ω := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun s ↦ -Real.cos (ω * s) / ω) (Real.sin (ω * θ)) θ := fun θ ↦ by
    have ha := (((Real.hasDerivAt_cos (ω * θ)).comp θ
      (((hasDerivAt_id' θ).const_mul ω).congr_deriv (by ring))).neg).div_const ω
    refine ha.congr_deriv ?_; field_simp [hω]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.cos_zero]; ring

private lemma integral_cos_primitive (ω : ℝ) (hω : ω ≠ 0) (t : ℝ) :
    (∫ θ in (0 : ℝ)..t, Real.cos (ω * θ)) = Real.sin (ω * t) / ω := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun s ↦ Real.sin (ω * s) / ω) (Real.cos (ω * θ)) θ := fun θ ↦ by
    have ha := ((Real.hasDerivAt_sin (ω * θ)).comp θ
      (((hasDerivAt_id' θ).const_mul ω).congr_deriv (by ring))).div_const ω
    refine ha.congr_deriv ?_; field_simp [hω]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp

private lemma integral_sin_sq_cos_two_mul :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * Real.cos (2 * θ)) = -Real.pi / 2 := by
  have hid : ∀ θ : ℝ,
      HasDerivAt (fun s ↦ -(1 / 4 : ℝ) * s + (1 / 4 : ℝ) * Real.sin (2 * s) -
        (1 / 16 : ℝ) * Real.sin (4 * s)) (Real.sin θ ^ 2 * Real.cos (2 * θ)) θ := fun θ ↦ by
    have h2 : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ (((hasDerivAt_id' θ).const_mul 2).congr_deriv (by ring))
    have h4 : HasDerivAt (fun s ↦ Real.sin (4 * s)) (Real.cos (4 * θ) * 4) θ :=
      (Real.hasDerivAt_sin (4 * θ)).comp θ (((hasDerivAt_id' θ).const_mul 4).congr_deriv (by ring))
    refine ((((hasDerivAt_id' θ).const_mul (-(1 / 4 : ℝ))).add
      (h2.const_mul (1 / 4 : ℝ))).sub (h4.const_mul (1 / 16 : ℝ))).congr_deriv ?_
    have hc2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    rw [hc4, hc2]; ring
  have hc : Continuous (fun θ : ℝ ↦ Real.sin θ ^ 2 * Real.cos (2 * θ)) :=
    (Real.continuous_sin.pow 2).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hid θ) (hc.intervalIntegrable _ _),
    show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring,
    show 4 * (2 * Real.pi) = (8 : ℕ) * Real.pi by ring,
    Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
  simp only [mul_zero, Real.sin_zero]; ring

private lemma sin_three_mul_eq (θ : ℝ) :
    Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
  have hexp : Real.sin (3 * θ) =
      Real.sin θ * (2 * Real.cos θ ^ 2 - 1) + 2 * Real.sin θ * Real.cos θ ^ 2 := by
    rw [show 3 * θ = θ + 2 * θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]; ring
  rw [hexp, Real.cos_sq']; ring

private lemma integral_sin_cos_two_mul_eq_zero :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos (2 * θ)) = 0 := by
  have hid : ∀ θ : ℝ,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.cos s - (1 / 6 : ℝ) * Real.cos (3 * s))
        (Real.sin θ * Real.cos (2 * θ)) θ := fun θ ↦ by
    have h3 : HasDerivAt (fun s ↦ Real.cos (3 * s)) (-Real.sin (3 * θ) * 3) θ :=
      (Real.hasDerivAt_cos (3 * θ)).comp θ (((hasDerivAt_id' θ).const_mul 3).congr_deriv (by ring))
    refine (((Real.hasDerivAt_cos θ).const_mul (1 / 2 : ℝ)).sub
      (h3.const_mul (1 / 6 : ℝ))).congr_deriv ?_
    have hc2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    rw [sin_three_mul_eq, hc2]; ring
  have hc : Continuous (fun θ : ℝ ↦ Real.sin θ * Real.cos (2 * θ)) :=
    Real.continuous_sin.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hid θ) (hc.intervalIntegrable _ _),
    show 3 * (2 * Real.pi) = (6 : ℕ) * Real.pi by ring, Real.cos_nat_mul_pi]
  simp only [mul_zero, Real.cos_zero, Real.cos_two_pi]; norm_num

private lemma integral_cos_sin_two_mul_eq_zero :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin (2 * θ)) = 0 := by
  have hid : ∀ θ : ℝ,
      HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.cos s - (1 / 6 : ℝ) * Real.cos (3 * s))
        (Real.cos θ * Real.sin (2 * θ)) θ := fun θ ↦ by
    have h3 : HasDerivAt (fun s ↦ Real.cos (3 * s)) (-Real.sin (3 * θ) * 3) θ :=
      (Real.hasDerivAt_cos (3 * θ)).comp θ (((hasDerivAt_id' θ).const_mul 3).congr_deriv (by ring))
    refine (((Real.hasDerivAt_cos θ).const_mul (-(1 / 2 : ℝ))).sub
      (h3.const_mul (1 / 6 : ℝ))).congr_deriv ?_
    have hrhs : Real.cos θ * Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ ^ 2 := by
      rw [Real.sin_two_mul]; ring
    rw [sin_three_mul_eq, hrhs, Real.cos_sq']; ring
  have hc : Continuous (fun θ : ℝ ↦ Real.cos θ * Real.sin (2 * θ)) :=
    Real.continuous_cos.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hid θ) (hc.intervalIntegrable _ _),
    show 3 * (2 * Real.pi) = (6 : ℕ) * Real.pi by ring, Real.cos_nat_mul_pi]
  simp only [mul_zero, Real.cos_zero, Real.cos_two_pi]; norm_num

private lemma unitPeriod_zero_of_integral_zero {l : ℕ} {u : Fin l → ℝ → ℝ} {i j : Fin l}
    (h : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..θ, u j θ * u i τ) = 0) :
    ∀ ω : ℝ, 0 < ω →
      (∫ θ in (0 : ℝ)..ditherPeriod ω, ∫ τ in (0 : ℝ)..θ, u j (ω * θ) * u i (ω * τ)) = 0 := by
  intro ω hω
  have hgam := gammaCoeff_eq_rpow_mul_unitPeriod (u := u) (fun _ : Fin l ↦ (1 / 2 : ℝ)) i j hω
  rw [gammaCoeff_def, unitPeriodIteratedIntegral_def, h, mul_zero, mul_zero] at hgam
  have hpos : 0 < ω ^ ((1 / 2 : ℝ) + 1 / 2) / ditherPeriod ω :=
    div_pos (Real.rpow_pos_of_pos hω _) (ditherPeriod_pos hω)
  exact (mul_eq_zero.mp hgam).resolve_left hpos.ne'

/-! ### 1. Truncated `termQV2Verbatim` summation ($1 \le i < l$) -/

private def err1CLM : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)
  | 0 => fun _ ↦ errShiftMap (0 : Fin 3) 1
  | 1 => fun t ↦ Real.cos t • errShiftMap (1 : Fin 3) 2

private def err1F : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun i t x ↦ err1CLM i t x

private def err1U : Fin 1 → ℝ → ℝ := fun _ ↦ Real.sin
private def err1P : Fin 1 → ℝ := fun _ ↦ 1 / 2

private lemma err1F_assumptionUi : AssumptionUi err1U where
  measurable _ := Real.continuous_sin.measurable
  abs_le_one _ t := Real.abs_sin_le_one t
  periodic _ t := by simp [err1U, Real.sin_add]
  integral_zero _ := by simp [err1U, integral_sin]

private lemma err1F_lie1_eq (i j : Fin 2) :
    lieDeriv (err1F j) (err1F i) =
      fun s y ↦ if i = 1 ∧ j = 0 then Real.cos s • errShiftMap (0 : Fin 3) 2 y else 0 := by
  ext s y k
  change (lieDeriv (fun r z ↦ err1CLM j r z) (fun r z ↦ err1CLM i r z) s y).ofLp k = _
  rw [lieDeriv_clm_field (err1CLM i) (err1CLM j)]
  fin_cases i <;> fin_cases j <;> simp [err1CLM, errShiftMap_apply, errBasisVec_ofLp, mul_comm]

private lemma err1F_lie2_eq (i j m : Fin 2) :
    lieDeriv (err1F m) (lieDeriv (err1F j) (err1F i)) = fun _ _ ↦ 0 := by
  ext s y k
  rw [err1F_lie1_eq i j]
  by_cases hij : i = 1 ∧ j = 0
  · simp only [hij, and_self, ↓reduceIte]
    change (lieDeriv (fun r z ↦ err1CLM m r z)
      (fun r z ↦ (Real.cos r • errShiftMap (0 : Fin 3) 2) z) s y).ofLp k = 0
    rw [lieDeriv_clm_field (fun r ↦ Real.cos r • errShiftMap 0 2) (err1CLM m)]
    fin_cases m <;> simp [err1CLM, errShiftMap_apply, errBasisVec_ofLp]
  · simp only [hij, ↓reduceIte]
    change (lieDeriv (fun r z ↦ err1CLM m r z) (fun _ z ↦ (0 : _ →L[ℝ] _) z) s y).ofLp k = 0
    rw [lieDeriv_clm_field (fun _ ↦ 0) (err1CLM m)]; simp

private lemma err1F_assumptionFiWith : AssumptionFiWith err1F 1 := by
  have hlipS : ∀ a b : Fin 3, ∀ x y : EuclideanSpace ℝ (Fin 3),
      ‖errShiftMap a b x - errShiftMap a b y‖ ≤ 1 * ‖x - y‖ := fun a b x y ↦ by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_errShiftMap_le_one a b) (norm_nonneg _))
  have hdt : ∀ (i : Fin 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      timePartial (err1F i) t x =
        if i = 1 then (-Real.sin t) • errShiftMap (1 : Fin 3) 2 x else 0 := fun i t x ↦ by
    fin_cases i
    · exact timePartial_const (fun y ↦ errShiftMap (0 : Fin 3) 1 y) t x
    · exact timePartial_smul_clm Real.hasDerivAt_cos (errShiftMap 1 2) t x
  have hdt1 : ∀ (i j : Fin 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      timePartial (lieDeriv (err1F j) (err1F i)) t x =
        if i = 1 ∧ j = 0 then (-Real.sin t) • errShiftMap (0 : Fin 3) 2 x else 0 := fun i j t x ↦ by
    rw [err1F_lie1_eq i j]; split_ifs
    · exact timePartial_smul_clm Real.hasDerivAt_cos (errShiftMap 0 2) t x
    · exact timePartial_const (fun _ ↦ 0) t x
  have hscale_lip : ∀ {c : ℝ} (_ : |c| ≤ 1) (a b : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)),
      ‖c • errShiftMap a b x - c • errShiftMap a b y‖ ≤ 1 * ‖x - y‖ := fun {c} hc a b x y ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hc (hlipS a b x y) (norm_nonneg _) zero_le_one).trans_eq (by ring)
  refine
    { L_pos := zero_lt_one
      cont_f := fun i _ ↦ by
        fin_cases i
        · exact continuous_const
        · exact Real.continuous_cos.smul continuous_const
      lip_f := fun i t x y ↦ by
        fin_cases i
        · exact hlipS 0 1 x y
        · exact hscale_lip (Real.abs_cos_le_one t) 1 2 x y
      zero_f := fun i _ ↦ by fin_cases i <;> simp [err1F, err1CLM]
      diff_time_f := fun i t _ ↦ by
        fin_cases i
        · exact differentiableAt_const _
        · exact ((Real.hasDerivAt_cos t).smul_const _).differentiableAt
      cont_df := fun i _ ↦ by
        simp_rw [hdt]; split_ifs
        · exact Real.continuous_sin.neg.smul continuous_const
        · exact continuous_const
      lip_df := fun i t x y ↦ by
        rw [hdt, hdt]; split_ifs
        · exact hscale_lip (by rw [abs_neg]; exact Real.abs_sin_le_one t) 1 2 x y
        · simp
      zero_df := fun i t ↦ by rw [hdt]; split_ifs <;> simp
      tendsto_lie1 := fun i j t x ↦ ⟨_, tendsto_lie_clm_field (err1CLM i) (err1CLM j) t x⟩
      cont_lie1 := fun i j _ ↦ by
        rw [err1F_lie1_eq]; split_ifs
        · exact Real.continuous_cos.smul continuous_const
        · exact continuous_const
      lip_lie1 := fun i j t x y ↦ by
        rw [err1F_lie1_eq]; split_ifs
        · exact hscale_lip (Real.abs_cos_le_one t) 0 2 x y
        · simp
      zero_lie1 := fun i j _ ↦ by rw [err1F_lie1_eq]; split_ifs <;> simp
      diff_time_lie1 := fun i j t _ ↦ by
        rw [err1F_lie1_eq]; split_ifs
        · exact ((Real.hasDerivAt_cos t).smul_const _).differentiableAt
        · exact differentiableAt_const _
      cont_dlie1 := fun i j _ ↦ by
        simp_rw [hdt1]; split_ifs
        · exact Real.continuous_sin.neg.smul continuous_const
        · exact continuous_const
      lip_dlie1 := fun i j t x y ↦ by
        rw [hdt1, hdt1]; split_ifs
        · exact hscale_lip (by rw [abs_neg]; exact Real.abs_sin_le_one t) 0 2 x y
        · simp
      zero_dlie1 := fun i j t ↦ by rw [hdt1]; split_ifs <;> simp
      tendsto_lie2 := fun i j m t x ↦ by
        rw [err1F_lie1_eq]
        by_cases hij : i = 1 ∧ j = 0
        · simp only [hij, and_self, ↓reduceIte]
          exact ⟨_, tendsto_lie_clm_field (fun s ↦ Real.cos s • errShiftMap 0 2) (err1CLM m) t x⟩
        · simp only [hij, ↓reduceIte]
          exact ⟨_, tendsto_lie_clm_field (fun _ ↦ 0) (err1CLM m) t x⟩
      cont_lie2 := fun i j m _ ↦ by rw [err1F_lie2_eq]; exact continuous_const
      lip_lie2 := fun i j m _ _ _ ↦ by rw [err1F_lie2_eq]; simp
      zero_lie2 := fun i j m _ ↦ by rw [err1F_lie2_eq] }

private lemma err1F_esTrajectory (t : ℝ) :
    esTrajectory err1F err1U err1P 1 0 (errBasisVec (0 : Fin 3)) t =
      errBasisVec (0 : Fin 3) + t • errBasisVec 1 +
        ((1 / 8 : ℝ) * Real.sin (2 * t) - (1 / 4 : ℝ) * t * Real.cos (2 * t)) • errBasisVec 2 := by
  let c2 : ℝ → ℝ := fun s ↦ (1 / 8 : ℝ) * Real.sin (2 * s) - (1 / 4 : ℝ) * s * Real.cos (2 * s)
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ errBasisVec (0 : Fin 3) + s • errBasisVec 1 + c2 s • errBasisVec 2
  have hc2' : ∀ s : ℝ, HasDerivAt c2 (s * (Real.sin s * Real.cos s)) s := fun s ↦ by
    have hs2 : HasDerivAt (fun τ ↦ Real.sin (2 * τ)) (Real.cos (2 * s) * 2) s :=
      (Real.hasDerivAt_sin (2 * s)).comp s (((hasDerivAt_id' s).const_mul 2).congr_deriv (by ring))
    have hc2 : HasDerivAt (fun τ ↦ Real.cos (2 * τ)) (-Real.sin (2 * s) * 2) s :=
      (Real.hasDerivAt_cos (2 * s)).comp s (((hasDerivAt_id' s).const_mul 2).congr_deriv (by ring))
    refine ((hs2.const_mul (1 / 8 : ℝ)).sub
      (((hasDerivAt_id' s).const_mul (1 / 4 : ℝ)).mul hc2)).congr_deriv ?_
    rw [Real.sin_two_mul]; ring
  have hF : ∀ s : ℝ, esVectorField err1F err1U err1P 1 s (γ s) =
      errBasisVec (1 : Fin 3) + (s * (Real.sin s * Real.cos s)) • errBasisVec 2 := fun s ↦ by
    rw [esVectorField_def, Fin.sum_univ_one]
    have h0 : (γ s).ofLp 0 = 1 := by simp [γ, errBasisVec_ofLp]
    have h1 : (γ s).ofLp 1 = s := by simp [γ, errBasisVec_ofLp]
    change errShiftMap (0 : Fin 3) 1 (γ s) +
        ((1 : ℝ) ^ (1 / 2 : ℝ) * Real.sin (1 * s)) • (Real.cos s • errShiftMap 1 2 (γ s)) = _
    rw [Real.one_rpow, one_mul, one_mul, errShiftMap_apply, errShiftMap_apply, h0, h1, one_smul,
      smul_smul, smul_smul]
    congr 2; ring
  have htraj : IsGlobalTrajectory (esVectorField err1F err1U err1P 1) 0
      (errBasisVec (0 : Fin 3)) γ := by
    refine isGlobalTrajectory_of_hasDerivAt (by simp [γ, c2]) ?_ fun s ↦ ?_
    · simp_rw [hF]
      exact continuous_const.add
        ((continuous_id.mul (Real.continuous_sin.mul Real.continuous_cos)).smul continuous_const)
    · rw [hF s]
      have hd1 : HasDerivAt (fun τ ↦ errBasisVec (0 : Fin 3) + τ • errBasisVec 1)
          (errBasisVec 1) s := by
        simpa using ((hasDerivAt_id' s).smul_const (errBasisVec (1 : Fin 3))).const_add
          (errBasisVec 0)
      exact hd1.add ((hc2' s).smul_const (errBasisVec 2))
  exact congrFun (eq_esTrajectory_of_isGlobalTrajectory err1P err1F_assumptionUi
    ⟨1, err1F_assumptionFiWith⟩ zero_lt_one htraj).symm t

/-- Refutation of the truncated $1 \le i < l$ summation in `termQV2Verbatim` / `termRT1Verbatim`:
on `EuclideanSpace ℝ (Fin 3)` with $l = 1$, $p_1 = 1/2$, $u_1 = \sin$, $f_0(x) = (0, x_0, 0)$, and
$f_1(t, x) = (0, 0, \cos(t) x_1)$, all standing and functional-expansion hypotheses hold with
$L = 1$ and $\Lambda_1 = 10$, yet the functional-expansion identity fails when `termRT1` is
replaced by `termRT1Verbatim`. -/
theorem counterexample_functional_expansion_verbatim_QV2 :
    ∃ (f : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (u : Fin 1 → ℝ → ℝ) (p : Fin 1 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)),
      AssumptionUi u ∧ AssumptionFiWith f 1 ∧ AssumptionPi f u p ∧
      HasSubQuadraticTriplePowers p ∧
      AssumptionFunctionalExpansion f u p 0 (2 * Real.pi) 1 10 x₀ ∧
      esTrajectory f u p 1 0 x₀ (2 * Real.pi) ≠
        x₀ +
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (f 0 θ (esTrajectory f u p 1 0 x₀ θ) +
              ∑ ij ∈ upperPairs 1,
                gammaCoeff u p ij.1 ij.2 1 •
                  lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p 1 0 x₀ θ))) +
          (∑ q ∈ Finset.range (periodCount 0 (2 * Real.pi) 1),
            termR f u p 1 0 x₀ (gridTime 0 1 q) (gridTime 0 1 (q + 1))) +
          termR f u p 1 0 x₀ (gridTime 0 1 (periodCount 0 (2 * Real.pi) 1)) (2 * Real.pi) +
          termRT1Verbatim f u p 1 0 x₀ (2 * Real.pi) := by
  have hfe : AssumptionFunctionalExpansion err1F err1U err1P 0 (2 * Real.pi) 1 10
      (errBasisVec (0 : Fin 3)) := by
    refine ⟨Real.two_pi_pos, le_rfl, by norm_num, fun t ht ↦ ?_⟩
    rw [err1F_esTrajectory t, norm_errBasisVec, mul_one]
    set c : ℝ := (1 / 8 : ℝ) * Real.sin (2 * t) - (1 / 4 : ℝ) * t * Real.cos (2 * t)
    have htri : ‖errBasisVec (0 : Fin 3) + t • errBasisVec 1 + c • errBasisVec 2‖ ≤
        1 + t + |c| := by
      have h1 := norm_add_le (errBasisVec (0 : Fin 3) + t • errBasisVec 1) (c • errBasisVec 2)
      have h2 := norm_add_le (errBasisVec (0 : Fin 3)) (t • errBasisVec 1)
      simp only [norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one,
        abs_of_nonneg ht.1] at h1 h2
      linarith
    have h1 : |(1 / 8 : ℝ) * Real.sin (2 * t)| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      linarith [Real.abs_sin_le_one (2 * t)]
    have h2 : |(1 / 4 : ℝ) * t * Real.cos (2 * t)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_nonneg ht.1]
      have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * t))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) ht.1)
      linarith [ht.2]
    have h3 : |c| ≤ 1 / 8 + Real.pi / 2 := (abs_sub _ _).trans (add_le_add h1 h2)
    linarith [Real.pi_lt_d2, ht.2]
  refine ⟨err1F, err1U, err1P, errBasisVec (0 : Fin 3), err1F_assumptionUi, err1F_assumptionFiWith,
    ?_, ?_, hfe, ?_⟩
  · rw [assumptionPi_def]; intro i j hij; dsimp [err1P] at hij; norm_num at hij
  · exact hasSubQuadraticTriplePowers_of_lt_two_thirds fun _ ↦ by dsimp [err1P]; norm_num
  · intro heq
    have hexp := functional_expansion err1F_assumptionUi ⟨1, err1F_assumptionFiWith⟩ hfe
    have hrt : termRT1 err1F err1U err1P 1 0 (errBasisVec (0 : Fin 3)) (2 * Real.pi) =
        termRT1Verbatim err1F err1U err1P 1 0 (errBasisVec (0 : Fin 3)) (2 * Real.pi) := by
      rw [heq] at hexp; exact add_left_cancel hexp.symm
    have hr : periodCount 0 (2 * Real.pi) 1 = 1 := by
      rw [periodCount_def, ditherPeriod_def, sub_zero, div_one, div_self Real.two_pi_pos.ne']
      norm_num
    have hqv2v : ∀ ts te : ℝ,
        termQV2Verbatim err1F err1U err1P 1 0 (errBasisVec (0 : Fin 3)) ts te = 0 := fun ts te ↦ by
      rw [termQV2Verbatim_def]
      have hemp : (Finset.univ.filter fun i : Fin 1 ↦ i.val + 1 < 1) = ∅ := by
        ext i; fin_cases i; simp
      rw [hemp, Finset.sum_empty]
    have hqv2_tail : termQV2 err1F err1U err1P 1 0 (errBasisVec (0 : Fin 3))
        (2 * Real.pi) (2 * Real.pi) = 0 := by
      rw [termQV2_def]; simp
    rw [termRT1_def, termRT1Verbatim_def, hr] at hrt
    simp only [Finset.sum_range_one, gridTime_def, ditherPeriod_def, div_one, Nat.cast_zero,
      Nat.cast_one, zero_mul, zero_add, one_mul, hqv2v, hqv2_tail, add_zero] at hrt
    have hqv2_zero : termQV2 err1F err1U err1P 1 0 (errBasisVec (0 : Fin 3)) 0 (2 * Real.pi) =
        0 := by
      have hcancel : ∀ a b c d e f g h i : EuclideanSpace ℝ (Fin 3),
          a + b + c + d - e + f + g + h + i = a + c + d - e + f + g + h + i → b = 0 :=
        fun a b c d e f g h i he ↦
          (by abel : (a + b + c + d - e + f + g + h + i) -
            (a + c + d - e + f + g + h + i) = b).symm.trans (sub_eq_zero.mpr he)
      exact hcancel _ _ _ _ _ _ _ _ _ hrt
    have hqv2_val : termQV2 err1F err1U err1P 1 0 (errBasisVec (0 : Fin 3)) 0 (2 * Real.pi) =
        (3 * Real.pi) • errBasisVec (2 : Fin 3) := by
      rw [termQV2_def, Fin.sum_univ_one, Fin.sum_univ_two]
      have hdt0 : ∀ σ : ℝ,
          timePartial (lieDeriv (err1F 0) (err1F 1)) σ
            (esTrajectory err1F err1U err1P 1 0 (errBasisVec (0 : Fin 3)) σ) =
          (-Real.sin σ) • errBasisVec (2 : Fin 3) := fun σ ↦ by
        rw [err1F_lie1_eq 1 0]
        simp only [and_self, ↓reduceIte]
        rw [timePartial_smul_clm Real.hasDerivAt_cos (errShiftMap 0 2), errShiftMap_apply,
          err1F_esTrajectory σ]
        have h0 : (errBasisVec (0 : Fin 3) + σ • errBasisVec 1 +
            ((1 / 8 : ℝ) * Real.sin (2 * σ) -
              (1 / 4 : ℝ) * σ * Real.cos (2 * σ)) • errBasisVec 2).ofLp 0 = 1 := by
          simp [errBasisVec_ofLp]
        rw [h0, one_smul]
      have hdt1 : ∀ σ : ℝ,
          timePartial (lieDeriv (err1F 1) (err1F 1)) σ
            (esTrajectory err1F err1U err1P 1 0 (errBasisVec (0 : Fin 3)) σ) = 0 := fun σ ↦ by
        rw [err1F_lie1_eq 1 1]; simp [timePartial_const]
      simp only [Fin.succ_zero_eq_one, hdt0, hdt1, smul_zero, intervalIntegral.integral_zero,
        add_zero, Real.one_rpow, one_smul, extInput_zero, err1U, one_mul]
      have h1 : ∀ τ : ℝ, (∫ σ in (0 : ℝ)..τ, (-Real.sin σ) • errBasisVec (2 : Fin 3)) =
          (Real.cos τ - 1) • errBasisVec (2 : Fin 3) := fun τ ↦ by
        rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_neg, integral_sin,
          Real.cos_zero]; congr 1; ring
      have h2 : ∀ θ : ℝ, (∫ τ in (0 : ℝ)..θ, (Real.cos τ - 1) • errBasisVec (2 : Fin 3)) =
          (Real.sin θ - θ) • errBasisVec (2 : Fin 3) := fun θ ↦ by
        rw [intervalIntegral.integral_smul_const,
          intervalIntegral.integral_sub (Real.continuous_cos.intervalIntegrable _ _)
            intervalIntegrable_const, integral_cos, Real.sin_zero, sub_zero,
          intervalIntegral.integral_const, smul_eq_mul]; congr 1; ring
      simp_rw [h1, h2, smul_smul]
      rw [intervalIntegral.integral_smul_const]
      congr 1
      have hprim : ∀ θ : ℝ,
          HasDerivAt (fun s ↦ (1 / 2 : ℝ) * s - (1 / 4 : ℝ) * Real.sin (2 * s) +
            s * Real.cos s - Real.sin s) (Real.sin θ * (Real.sin θ - θ)) θ := fun θ ↦ by
        have h2s : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * θ) * 2) θ :=
          (Real.hasDerivAt_sin (2 * θ)).comp θ
            (((hasDerivAt_id' θ).const_mul 2).congr_deriv (by ring))
        refine (((((hasDerivAt_id' θ).const_mul (1 / 2 : ℝ)).sub
          (h2s.const_mul (1 / 4 : ℝ))).add
          ((hasDerivAt_id' θ).mul (Real.hasDerivAt_cos θ))).sub
          (Real.hasDerivAt_sin θ)).congr_deriv ?_
        rw [Real.cos_two_mul, Real.cos_sq']; ring
      have hc : Continuous (fun θ : ℝ ↦ Real.sin θ * (Real.sin θ - θ)) :=
        Real.continuous_sin.mul (Real.continuous_sin.sub continuous_id)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hprim θ)
        (hc.intervalIntegrable _ _), show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring,
        Real.sin_nat_mul_pi]
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi]; ring
    have hnorm := congrArg norm (hqv2_val.symm.trans hqv2_zero)
    rw [norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one, norm_zero, abs_eq_zero] at hnorm
    linarith [Real.pi_pos]

/-! ### 2. Super-quadratic third-order power sums ($p_i + p_j + p_m \ge 2$) -/

private def err2R_CLM : Fin 3 → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)
  | 0 => 0
  | 1 => ContinuousLinearMap.id ℝ _
  | 2 => 0

private def err2R_F : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i _t x ↦ err2R_CLM i x

private def err2R_U : Fin 2 → ℝ → ℝ := fun _ ↦ Real.sin
private def err2R_P : Fin 2 → ℝ := ![3 / 4, 1 / 4]

private lemma err2R_assumptionUi : AssumptionUi err2R_U where
  measurable _ := Real.continuous_sin.measurable
  abs_le_one _ t := Real.abs_sin_le_one t
  periodic _ t := by simp [err2R_U, Real.sin_add]
  integral_zero _ := by simp [err2R_U, integral_sin]

private lemma err2R_assumptionFiWith : AssumptionFiWith err2R_F 1 :=
  assumptionFiWith_of_clm_norm_le_one err2R_CLM fun i ↦ by
    fin_cases i <;> simp [err2R_CLM]

private lemma err2R_esTrajectory {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    esTrajectory err2R_F err2R_U err2R_P ω 0 (errBasisVec (0 : Fin 1)) t =
      Real.exp (ω ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω * t))) • errBasisVec (0 : Fin 1) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun s ↦ Real.exp (ω ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω * s))) • errBasisVec (0 : Fin 1)
  have hrp : ω ^ (-(1 / 4 : ℝ)) * ω = ω ^ (3 / 4 : ℝ) := by
    calc ω ^ (-(1 / 4 : ℝ)) * ω
      _ = ω ^ (-(1 / 4 : ℝ)) * ω ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ω ^ (-(1 / 4 : ℝ) + 1) := (Real.rpow_add hω _ _).symm
      _ = ω ^ (3 / 4 : ℝ) := by norm_num
  have hF : ∀ s : ℝ, esVectorField err2R_F err2R_U err2R_P ω s (γ s) =
      (ω ^ (3 / 4 : ℝ) * Real.sin (ω * s) *
        Real.exp (ω ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω * s)))) • errBasisVec (0 : Fin 1) :=
    fun s ↦ by
      rw [esVectorField_def, Fin.sum_univ_two]
      change (0 : EuclideanSpace ℝ (Fin 1)) +
        ((ω ^ (3 / 4 : ℝ) * Real.sin (ω * s)) • γ s + (ω ^ (1 / 4 : ℝ) * Real.sin (ω * s)) • 0) = _
      simp [γ, smul_smul]
  have htraj : IsGlobalTrajectory (esVectorField err2R_F err2R_U err2R_P ω) 0
      (errBasisVec (0 : Fin 1)) γ := by
    refine isGlobalTrajectory_of_hasDerivAt (by simp [γ]) ?_ fun s ↦ ?_
    · simp_rw [hF]
      exact ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))))).smul continuous_const
    · rw [hF s]
      have harg : HasDerivAt (fun τ ↦ ω ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω * τ)))
          (ω ^ (3 / 4 : ℝ) * Real.sin (ω * s)) s := by
        have hc := ((Real.hasDerivAt_cos (ω * s)).comp s
          (((hasDerivAt_id' s).const_mul ω).congr_deriv (by ring))).const_sub 1
        refine (hc.const_mul (ω ^ (-(1 / 4 : ℝ)))).congr_deriv ?_
        calc ω ^ (-(1 / 4 : ℝ)) * -(-Real.sin (ω * s) * ω)
          _ = (ω ^ (-(1 / 4 : ℝ)) * ω) * Real.sin (ω * s) := by ring
          _ = ω ^ (3 / 4 : ℝ) * Real.sin (ω * s) := by rw [hrp]
      exact (harg.exp.congr_deriv (by ring)).smul_const (errBasisVec (0 : Fin 1))
  exact congrFun (eq_esTrajectory_of_isGlobalTrajectory err2R_P err2R_assumptionUi
    ⟨1, err2R_assumptionFiWith⟩ hω htraj).symm t

/-- Refutation of the verbatim third-order remainder bound without `ThirdOrderCondition`:
on `EuclideanSpace ℝ (Fin 1)` with $l = 2$, $p = (3/4, 1/4)$ (so $\mathcal{P}_2$ is nonempty with
$p''' = 7/4$), $u_1 = u_2 = \sin$, $f_0 = f_2 = 0$, and $f_1(x) = x$, all standing and
functional-expansion hypotheses hold with $L = 1$ and $\Lambda_1 = 8$ for $\omega_1 = 10^{16}$,
yet $\|R(0, \pi/\omega_1)\| > \frac{2}{3}\pi^2 (l+1)^3 L \Lambda_1 \|x_0\|
\omega_1^{p''' - 2} T_1$. -/
theorem counterexample_thirdOrder_bounds_R :
    ∃ (f : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : Fin 2 → ℝ → ℝ) (p : Fin 2 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))
      (t₁ ω₁ : ℝ),
      AssumptionUi u ∧ AssumptionFiWith f 1 ∧ AssumptionPi f u p ∧
      (∀ i, p i ∈ Ioo (0 : ℝ) 1) ∧ (powerTriplesSubTwo p).Nonempty ∧
      pTriplePrime p = 7 / 4 ∧
      AssumptionFunctionalExpansion f u p 0 t₁ ω₁ 8 x₀ ∧
      t₁ - 0 ≤ ditherPeriod ω₁ ∧
      (2 / 3 : ℝ) * Real.pi ^ 2 * ((2 : ℝ) + 1) ^ 3 * 1 * 8 * ‖x₀‖ *
          ω₁ ^ (pTriplePrime p - 2) * ditherPeriod ω₁ <
        ‖termR f u p ω₁ 0 x₀ 0 t₁‖ := by
  let ω₁ : ℝ := (10 : ℝ) ^ 16
  let t₁ : ℝ := Real.pi / ω₁
  have hω_pos : 0 < ω₁ := by positivity
  have hω_ge : 1 ≤ ω₁ := by dsimp [ω₁]; norm_num
  have hpi : AssumptionPi err2R_F err2R_U err2R_P := by
    rw [assumptionPi_def]; intro i j _; right; intro t x
    rw [lieBracketField_def]
    change lieDeriv (fun _ y ↦ err2R_CLM i.succ y) (fun _ y ↦ err2R_CLM j.succ y) t x -
      lieDeriv (fun _ y ↦ err2R_CLM j.succ y) (fun _ y ↦ err2R_CLM i.succ y) t x = 0
    rw [lieDeriv_clm_field (fun _ ↦ err2R_CLM j.succ) (fun _ ↦ err2R_CLM i.succ),
      lieDeriv_clm_field (fun _ ↦ err2R_CLM i.succ) (fun _ ↦ err2R_CLM j.succ)]
    fin_cases i <;> fin_cases j <;> simp [err2R_CLM]
  have hp3_val : pTriplePrime err2R_P = 7 / 4 := by
    refine le_antisymm ?_ ((le_pTriplePrime_of_lt_two (p := err2R_P) (i := 0) (j := 0) (m := 1)
      (by simp only [err2R_P, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)).trans_eq'
      (by simp only [err2R_P, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num))
    rw [pTriplePrime_def, Finset.fold_max_le]
    refine ⟨by norm_num, fun ⟨i, j, m⟩ hijm ↦ ?_⟩
    rw [mem_powerTriplesSubTwo] at hijm
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp only [err2R_P, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hijm ⊢ <;> norm_num at *
  have hfe : AssumptionFunctionalExpansion err2R_F err2R_U err2R_P 0 t₁ ω₁ 8
      (errBasisVec (0 : Fin 1)) := by
    refine ⟨div_pos Real.pi_pos hω_pos, hω_ge, by norm_num, fun t _ ↦ ?_⟩
    rw [err2R_esTrajectory hω_pos t, norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one,
      mul_one, abs_of_pos (Real.exp_pos _)]
    have hpow_le : ω₁ ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hω_ge (by norm_num : -(1 / 4 : ℝ) ≤ 0)).trans_eq
        (Real.rpow_zero ω₁)
    have harg : ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * t)) ≤ 2 := by
      have hc : 1 - Real.cos (ω₁ * t) ≤ 2 := by linarith [Real.neg_one_le_cos (ω₁ * t)]
      have hc0 : 0 ≤ 1 - Real.cos (ω₁ * t) := by linarith [Real.cos_le_one (ω₁ * t)]
      exact (mul_le_mul hpow_le hc hc0 zero_le_one).trans_eq (one_mul 2)
    calc Real.exp (ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * t)))
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr harg
      _ = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hnonempty : (powerTriplesSubTwo err2R_P).Nonempty :=
    ⟨((0 : Fin 2), (0 : Fin 2), (1 : Fin 2)),
      mem_powerTriplesSubTwo.mpr
        (by simp only [err2R_P, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)⟩
  refine ⟨err2R_F, err2R_U, err2R_P, errBasisVec (0 : Fin 1), t₁, ω₁, err2R_assumptionUi,
    err2R_assumptionFiWith, hpi,
    fun i ↦ by
      fin_cases i <;>
        simp only [err2R_P, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, mem_Ioo] <;> norm_num,
    hnonempty, hp3_val, hfe,
    (by
      rw [sub_zero, ditherPeriod_def]
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hω_pos.le), ?_⟩
  have hlie2 : ∀ (i : Fin 2) (j m : Fin 3) (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      lieDeriv (err2R_F m) (lieDeriv (err2R_F j) (err2R_F i.succ)) s x =
        if i = 0 ∧ j = 1 ∧ m = 1 then x else 0 := fun i j m s x ↦ by
    have h1 : lieDeriv (err2R_F j) (err2R_F i.succ) =
        fun _ y ↦ ((err2R_CLM i.succ).comp (err2R_CLM j)) y := by
      ext r y k; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp k)
        (lieDeriv_clm_field (fun _ ↦ err2R_CLM i.succ) (fun _ ↦ err2R_CLM j) r y)
    rw [h1]
    change lieDeriv (fun _ y ↦ err2R_CLM m y)
      (fun _ y ↦ ((err2R_CLM i.succ).comp (err2R_CLM j)) y) s x = _
    rw [lieDeriv_clm_field (fun _ ↦ (err2R_CLM i.succ).comp (err2R_CLM j))
      (fun _ ↦ err2R_CLM m)]
    fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [err2R_CLM]
  have hep1 : extPower err2R_P (1 : Fin 3) = 3 / 4 := extPower_succ err2R_P 0
  have hei1 : ∀ s, extInput err2R_U (1 : Fin 3) s = Real.sin s := extInput_succ err2R_U 0
  have htermR_eq : termR err2R_F err2R_U err2R_P ω₁ 0 (errBasisVec (0 : Fin 1)) 0 t₁ =
      (ω₁ ^ (9 / 4 : ℝ) *
        ∫ θ in (0 : ℝ)..t₁, Real.sin (ω₁ * θ) *
          ∫ τ in (0 : ℝ)..θ, Real.sin (ω₁ * τ) *
            ∫ σ in (0 : ℝ)..τ, Real.sin (ω₁ * σ) *
              Real.exp (ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * σ)))) •
        errBasisVec (0 : Fin 1) := by
    rw [termR_def]
    simp_rw [hlie2]
    rw [Finset.sum_eq_single (0 : Fin 2) (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun m _ ↦ by simp [hi]) (by simp),
      Finset.sum_eq_single (1 : Fin 3) (fun j _ hj ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hj])
        (by simp),
      Finset.sum_eq_single (1 : Fin 3) (fun m _ hm ↦ by simp [hm]) (by simp)]
    rw [hep1]
    simp_rw [and_self, ite_true, hei1, err2R_U, err2R_esTrajectory hω_pos, smul_smul,
      intervalIntegral.integral_smul_const, smul_smul, intervalIntegral.integral_smul_const,
      smul_smul, intervalIntegral.integral_smul_const]
    rw [smul_smul]; congr 1
    simp only [err2R_P, Matrix.cons_val_zero]; norm_num
  have hsin_nn : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) t₁ → 0 ≤ Real.sin (ω₁ * s) := fun {s} hs ↦
    Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg hω_pos.le hs.1, by
      have := mul_le_mul_of_nonneg_left hs.2 hω_pos.le; rwa [mul_div_cancel₀ _ hω_pos.ne'] at this⟩
  have hc_sin : Continuous (fun s : ℝ ↦ Real.sin (ω₁ * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hc_exp : Continuous (fun s : ℝ ↦
      Real.exp (ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * s)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  have hlb_inner : ∀ τ ∈ Icc (0 : ℝ) t₁, (1 - Real.cos (ω₁ * τ)) / ω₁ ≤
      ∫ σ in (0 : ℝ)..τ, Real.sin (ω₁ * σ) *
        Real.exp (ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * σ))) := fun τ hτ ↦ by
    rw [← integral_sin_primitive ω₁ hω_pos.ne' τ]
    exact intervalIntegral.integral_mono_on hτ.1 (hc_sin.intervalIntegrable _ _)
      ((hc_sin.mul hc_exp).intervalIntegrable _ _) fun σ hσ ↦
        le_mul_of_one_le_right (hsin_nn ⟨hσ.1, hσ.2.trans hτ.2⟩)
          (Real.one_le_exp (mul_nonneg (Real.rpow_pos_of_pos hω_pos _).le
            (by linarith [Real.cos_le_one (ω₁ * σ)])))
  have hmid_prim : ∀ θ : ℝ,
      (∫ τ in (0 : ℝ)..θ, Real.sin (ω₁ * τ) * ((1 - Real.cos (ω₁ * τ)) / ω₁)) =
        (1 - Real.cos (ω₁ * θ)) ^ 2 / (2 * ω₁ ^ 2) := fun θ ↦ by
    have hd : ∀ τ : ℝ, HasDerivAt (fun s ↦ (1 - Real.cos (ω₁ * s)) ^ 2 / (2 * ω₁ ^ 2))
        (Real.sin (ω₁ * τ) * ((1 - Real.cos (ω₁ * τ)) / ω₁)) τ := fun τ ↦ by
      refine (((((Real.hasDerivAt_cos (ω₁ * τ)).comp τ
        ((hasDerivAt_id' τ).const_mul ω₁)).const_sub 1).pow 2).div_const
        (2 * ω₁ ^ 2)).congr_deriv ?_
      dsimp only [Function.comp_def]; field_simp [hω_pos.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      ((hc_sin.mul ((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).div_const ω₁)).intervalIntegrable _ _)]
    simp
  have hcont_in : Continuous (fun τ ↦ ∫ σ in (0 : ℝ)..τ, Real.sin (ω₁ * σ) *
      Real.exp (ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * σ)))) :=
    intervalIntegral.continuous_primitive (fun a b ↦ (hc_sin.mul hc_exp).intervalIntegrable a b) 0
  have hlb_mid : ∀ θ ∈ Icc (0 : ℝ) t₁, (1 - Real.cos (ω₁ * θ)) ^ 2 / (2 * ω₁ ^ 2) ≤
      ∫ τ in (0 : ℝ)..θ, Real.sin (ω₁ * τ) *
        ∫ σ in (0 : ℝ)..τ, Real.sin (ω₁ * σ) *
          Real.exp (ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * σ))) := fun θ hθ ↦ by
    rw [← hmid_prim θ]
    exact intervalIntegral.integral_mono_on hθ.1
      ((hc_sin.mul ((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).div_const ω₁)).intervalIntegrable _ _)
      ((hc_sin.mul hcont_in).intervalIntegrable _ _) fun τ hτ ↦
        mul_le_mul_of_nonneg_left (hlb_inner τ ⟨hτ.1, hτ.2.trans hθ.2⟩)
          (hsin_nn ⟨hτ.1, hτ.2.trans hθ.2⟩)
  have hout_prim :
      (∫ θ in (0 : ℝ)..t₁, Real.sin (ω₁ * θ) * ((1 - Real.cos (ω₁ * θ)) ^ 2 / (2 * ω₁ ^ 2))) =
        4 / (3 * ω₁ ^ 3) := by
    have hd : ∀ θ : ℝ, HasDerivAt (fun s ↦ (1 - Real.cos (ω₁ * s)) ^ 3 / (6 * ω₁ ^ 3))
        (Real.sin (ω₁ * θ) * ((1 - Real.cos (ω₁ * θ)) ^ 2 / (2 * ω₁ ^ 2))) θ := fun θ ↦ by
      refine (((((Real.hasDerivAt_cos (ω₁ * θ)).comp θ
        ((hasDerivAt_id' θ).const_mul ω₁)).const_sub 1).pow 3).div_const
        (6 * ω₁ ^ 3)).congr_deriv ?_
      dsimp only [Function.comp_def]; field_simp [hω_pos.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      ((hc_sin.mul (((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).pow 2).div_const (2 * ω₁ ^ 2))).intervalIntegrable
        _ _)]
    dsimp [t₁]; rw [mul_div_cancel₀ _ hω_pos.ne', Real.cos_pi, mul_zero, Real.cos_zero]; ring
  have hlb_out : 4 / (3 * ω₁ ^ 3) ≤
      ∫ θ in (0 : ℝ)..t₁, Real.sin (ω₁ * θ) *
        ∫ τ in (0 : ℝ)..θ, Real.sin (ω₁ * τ) *
          ∫ σ in (0 : ℝ)..τ, Real.sin (ω₁ * σ) *
            Real.exp (ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * σ))) := by
    rw [← hout_prim]
    have hcont_mid : Continuous (fun θ ↦ ∫ τ in (0 : ℝ)..θ, Real.sin (ω₁ * τ) *
        ∫ σ in (0 : ℝ)..τ, Real.sin (ω₁ * σ) *
          Real.exp (ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * σ)))) :=
      intervalIntegral.continuous_primitive (fun a b ↦ (hc_sin.mul hcont_in).intervalIntegrable a b)
        0
    exact intervalIntegral.integral_mono_on (div_nonneg Real.pi_pos.le hω_pos.le)
      ((hc_sin.mul (((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).pow 2).div_const (2 * ω₁ ^ 2))).intervalIntegrable
        _ _)
      ((hc_sin.mul hcont_mid).intervalIntegrable _ _) fun θ hθ ↦
        mul_le_mul_of_nonneg_left (hlb_mid θ hθ) (hsin_nn hθ)
  rw [htermR_eq, norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one, mul_one, mul_one,
    hp3_val, ditherPeriod_def]
  have habs : ω₁ ^ (9 / 4 : ℝ) * (4 / (3 * ω₁ ^ 3)) ≤
      |ω₁ ^ (9 / 4 : ℝ) * ∫ θ in (0 : ℝ)..t₁, Real.sin (ω₁ * θ) *
        ∫ τ in (0 : ℝ)..θ, Real.sin (ω₁ * τ) *
          ∫ σ in (0 : ℝ)..τ, Real.sin (ω₁ * σ) *
            Real.exp (ω₁ ^ (-(1 / 4 : ℝ)) * (1 - Real.cos (ω₁ * σ)))| := by
    rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hω_pos _)
      (lt_of_lt_of_le (by positivity) hlb_out))]
    exact mul_le_mul_of_nonneg_left hlb_out (Real.rpow_pos_of_pos hω_pos _).le
  refine lt_of_lt_of_le ?_ habs
  have h10_4 : ω₁ ^ (1 / 4 : ℝ) = 10 ^ 4 := by
    dsimp [ω₁]
    rw [← Real.rpow_natCast (10 : ℝ) 16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  have hpow_l : ω₁ ^ ((7 / 4 : ℝ) - 2) * (2 * Real.pi / ω₁) =
      2 * Real.pi / (ω₁ * ω₁ ^ (1 / 4 : ℝ)) := by
    rw [show (7 / 4 : ℝ) - 2 = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hω_pos.le]
    field_simp [hω_pos.ne', (Real.rpow_pos_of_pos hω_pos (1 / 4 : ℝ)).ne']
  have hpow_r : ω₁ ^ (9 / 4 : ℝ) * (4 / (3 * ω₁ ^ 3)) = 4 * ω₁ ^ (1 / 4 : ℝ) / (3 * ω₁) := by
    have h9 : ω₁ ^ (9 / 4 : ℝ) = ω₁ ^ 2 * ω₁ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ω₁ 2, ← Real.rpow_add hω_pos]; norm_num
    rw [h9]; field_simp [hω_pos.ne']
  have hmul_eq : (2 / 3 : ℝ) * Real.pi ^ 2 * ((2 : ℝ) + 1) ^ 3 * 8 *
      ω₁ ^ ((7 / 4 : ℝ) - 2) * (2 * Real.pi / ω₁) =
      288 * Real.pi ^ 3 / (ω₁ * ω₁ ^ (1 / 4 : ℝ)) := by
    rw [mul_assoc _ (ω₁ ^ _), hpow_l]; ring
  rw [hmul_eq, hpow_r, h10_4, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpi3 : Real.pi ^ 3 < 3.15 ^ 3 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  nlinarith [hω_pos]

private def err2U : Fin 2 → ℝ → ℝ := ![Real.cos, fun s ↦ Real.cos (2 * s)]
private def err2P : Fin 2 → ℝ := ![3 / 4, 3 / 4]

private def err2CLM (μ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)
  | 0 => μ • ContinuousLinearMap.id ℝ _
  | 1 => errShiftMap (0 : Fin 4) 1 + errShiftMap (1 : Fin 4) 2
  | 2 => errShiftMap (2 : Fin 4) 3

private def err2F (μ : ℝ) : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  fun i _t x ↦ err2CLM μ i x

private lemma err2U_assumptionUi : AssumptionUi err2U where
  measurable i := by
    fin_cases i
    · exact Real.continuous_cos.measurable
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  abs_le_one i _ := by fin_cases i <;> exact Real.abs_cos_le_one _
  periodic i t := by
    fin_cases i
    · simp [err2U, Real.cos_add]
    · change Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t)
      rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi]
  integral_zero i := by
    fin_cases i
    · simp [err2U, integral_cos]
    · change (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * t)) = 0
      rw [integral_cos_primitive 2 two_ne_zero (2 * Real.pi),
        show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring, Real.sin_nat_mul_pi, zero_div]

private lemma err2F_assumptionFiWith {μ : ℝ} (hμ : |μ| ≤ 1) : AssumptionFiWith (err2F μ) 1 := by
  refine assumptionFiWith_of_clm_norm_le_one (err2CLM μ) fun i ↦ ?_
  fin_cases i
  · simp only [err2CLM, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg μ)).trans
      (by linarith)
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [err2CLM, add_apply, PiLp.add_apply, errShiftMap_ofLp,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, Real.norm_eq_abs, sq_abs,
      abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    nlinarith [sq_nonneg (x.ofLp 2), sq_nonneg (x.ofLp 3)]
  · exact norm_errShiftMap_le_one 2 3

private lemma err2F_assumptionPi (μ : ℝ) : AssumptionPi (err2F μ) err2U err2P := by
  rw [assumptionPi_def]; intro i j _
  fin_cases i <;> fin_cases j
  · right; intro t x; exact lieBracketField_self _ t x
  · left
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    refine unitPeriod_zero_of_integral_zero (u := err2U) ?_
    have hin : ∀ θ : ℝ, (∫ τ in (0 : ℝ)..θ, err2U 1 θ * err2U 0 τ) =
        Real.sin θ * Real.cos (2 * θ) := fun θ ↦ by
      change (∫ τ in (0 : ℝ)..θ, Real.cos (2 * θ) * Real.cos τ) = _
      rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero, sub_zero]; ring
    simp_rw [hin]; exact integral_sin_cos_two_mul_eq_zero
  · left
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    refine unitPeriod_zero_of_integral_zero (u := err2U) ?_
    have hin : ∀ θ : ℝ, (∫ τ in (0 : ℝ)..θ, err2U 0 θ * err2U 1 τ) =
        (1 / 2 : ℝ) * (Real.cos θ * Real.sin (2 * θ)) := fun θ ↦ by
      change (∫ τ in (0 : ℝ)..θ, Real.cos θ * Real.cos (2 * τ)) = _
      rw [intervalIntegral.integral_const_mul, integral_cos_primitive 2 two_ne_zero θ]; ring
    simp_rw [hin]; rw [intervalIntegral.integral_const_mul, integral_cos_sin_two_mul_eq_zero,
      mul_zero]
  · right; intro t x; exact lieBracketField_self _ t x

private lemma err2F_lbsTrajectory {μ : ℝ} (hμ : |μ| ≤ 1) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    lbsTrajectory (err2F μ) err2U err2P t₀ x₀ t = Real.exp (μ * (t - t₀)) • x₀ := by
  have hpi := err2F_assumptionPi μ
  have hF : ∀ s x, lbsVectorField (err2F μ) err2U err2P s x = μ • x := fun s x ↦ by
    rw [lbsVectorField_def]
    have hzero : ∀ ij ∈ upperPairs 2, lbsBracketTerm (err2F μ) err2U err2P ij.1 ij.2 s x = 0 := by
      rintro ⟨i, j⟩ _
      refine (hpi.lbsBracketTerm_of_gt_one ?_ s x).2.2
      fin_cases i <;> fin_cases j <;>
        simp only [err2P, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> norm_num
    rw [Finset.sum_eq_zero hzero, add_zero]; rfl
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ Real.exp (μ * (s - t₀)) • x₀
  have htraj : IsGlobalTrajectory (lbsVectorField (err2F μ) err2U err2P) t₀ x₀ γ := by
    refine isGlobalTrajectory_of_hasDerivAt (by simp [γ]) ?_ fun s ↦ ?_
    · simp_rw [hF, γ, smul_smul]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).smul continuous_const
    · rw [hF, smul_smul]
      have hlin : HasDerivAt (fun τ ↦ μ * (τ - t₀)) μ s :=
        (((hasDerivAt_id' s).sub_const t₀).const_mul μ).congr_deriv (by ring)
      exact (hlin.exp.congr_deriv (by ring)).smul_const x₀
  exact congrFun (eq_lbsTrajectory_of_isGlobalTrajectory err2U_assumptionUi
    ⟨1, err2F_assumptionFiWith hμ⟩ hpi htraj).symm t

private lemma err2F_esTrajectory_ofLp3 {μ : ℝ} (hμ : |μ| ≤ 1) {m : ℕ} (hm : 0 < m) :
    (esTrajectory (err2F μ) err2U err2P (m : ℝ) 0 (errBasisVec (0 : Fin 4)) (2 * Real.pi)).ofLp 3 =
      Real.exp (μ * (2 * Real.pi)) * (-(Real.pi / 4) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
  let ω : ℝ := m
  have hω : 0 < ω := Nat.cast_pos.mpr hm
  have hω0 : ω ≠ 0 := hω.ne'
  let a1 : ℝ → ℝ := fun s ↦ ω ^ (-(1 / 4 : ℝ)) * Real.sin (ω * s)
  let a2 : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ω ^ (-(1 / 2 : ℝ)) * Real.sin (ω * s) ^ 2
  let a3 : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * ω ^ (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..s, Real.sin (ω * θ) ^ 2 * Real.cos (2 * ω * θ)
  let y : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦
    errBasisVec (0 : Fin 4) + a1 s • errBasisVec 1 + a2 s • errBasisVec 2 + a3 s • errBasisVec 3
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ Real.exp (μ * s) • y s
  have ha1' : ∀ s : ℝ, HasDerivAt a1 (ω ^ (3 / 4 : ℝ) * Real.cos (ω * s)) s := fun s ↦ by
    refine (((Real.hasDerivAt_sin (ω * s)).comp s
      (((hasDerivAt_id' s).const_mul ω).congr_deriv (by ring))).const_mul
      (ω ^ (-(1 / 4 : ℝ)))).congr_deriv ?_
    have hrp : ω ^ (-(1 / 4 : ℝ)) * ω = ω ^ (3 / 4 : ℝ) := by
      calc ω ^ (-(1 / 4 : ℝ)) * ω
        _ = ω ^ (-(1 / 4 : ℝ)) * ω ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ω ^ (-(1 / 4 : ℝ) + 1) := (Real.rpow_add hω _ _).symm
        _ = ω ^ (3 / 4 : ℝ) := by norm_num
    calc ω ^ (-(1 / 4 : ℝ)) * (Real.cos (ω * s) * ω)
      _ = (ω ^ (-(1 / 4 : ℝ)) * ω) * Real.cos (ω * s) := by ring
      _ = ω ^ (3 / 4 : ℝ) * Real.cos (ω * s) := by rw [hrp]
  have ha2' : ∀ s : ℝ, HasDerivAt a2 (ω ^ (3 / 4 : ℝ) * Real.cos (ω * s) * a1 s) s := fun s ↦ by
    refine ((((Real.hasDerivAt_sin (ω * s)).comp s
      (((hasDerivAt_id' s).const_mul ω).congr_deriv (by ring))).pow 2).const_mul
      ((1 / 2 : ℝ) * ω ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
    have hrp : ω ^ (-(1 / 2 : ℝ)) * ω = ω ^ (3 / 4 : ℝ) * ω ^ (-(1 / 4 : ℝ)) := by
      calc ω ^ (-(1 / 2 : ℝ)) * ω
        _ = ω ^ (-(1 / 2 : ℝ)) * ω ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ω ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hω _ _).symm
        _ = ω ^ ((3 / 4 : ℝ) + -(1 / 4 : ℝ)) := by norm_num
        _ = ω ^ (3 / 4 : ℝ) * ω ^ (-(1 / 4 : ℝ)) := Real.rpow_add hω _ _
    dsimp [a1]
    calc (1 / 2 : ℝ) * ω ^ (-(1 / 2 : ℝ)) * (2 * Real.sin (ω * s) ^ (2 - 1) *
            (Real.cos (ω * s) * ω))
      _ = (ω ^ (-(1 / 2 : ℝ)) * ω) * Real.cos (ω * s) * Real.sin (ω * s) := by ring
      _ = ω ^ (3 / 4 : ℝ) * Real.cos (ω * s) * (ω ^ (-(1 / 4 : ℝ)) * Real.sin (ω * s)) := by
          rw [hrp]; ring
  have hc3_int : Continuous (fun θ : ℝ ↦ Real.sin (ω * θ) ^ 2 * Real.cos (2 * ω * θ)) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have ha3' : ∀ s : ℝ, HasDerivAt a3 (ω ^ (3 / 4 : ℝ) * Real.cos (2 * ω * s) * a2 s) s :=
    fun s ↦ by
      refine ((intervalIntegral.integral_hasDerivAt_right (hc3_int.intervalIntegrable 0 s)
        (hc3_int.stronglyMeasurableAtFilter _ _) hc3_int.continuousAt).const_mul
        ((1 / 2 : ℝ) * ω ^ (1 / 4 : ℝ))).congr_deriv ?_
      have hrp : ω ^ (1 / 4 : ℝ) = ω ^ (3 / 4 : ℝ) * ω ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hω]; norm_num
      dsimp [a2]; rw [hrp]; ring
  have hy' : ∀ s : ℝ, HasDerivAt y
      ((ω ^ (3 / 4 : ℝ) * Real.cos (ω * s)) • (errBasisVec 1 + a1 s • errBasisVec 2) +
        (ω ^ (3 / 4 : ℝ) * Real.cos (2 * ω * s) * a2 s) • errBasisVec 3) s := fun s ↦ by
    refine ((((hasDerivAt_const s (errBasisVec (0 : Fin 4))).add
      ((ha1' s).smul_const (errBasisVec 1))).add ((ha2' s).smul_const (errBasisVec 2))).add
      ((ha3' s).smul_const (errBasisVec 3))).congr_deriv ?_
    rw [zero_add, smul_add, smul_smul]
  have hF : ∀ s : ℝ, esVectorField (err2F μ) err2U err2P ω s (γ s) =
      (μ * Real.exp (μ * s)) • y s + Real.exp (μ * s) •
        ((ω ^ (3 / 4 : ℝ) * Real.cos (ω * s)) • (errBasisVec 1 + a1 s • errBasisVec 2) +
          (ω ^ (3 / 4 : ℝ) * Real.cos (2 * ω * s) * a2 s) • errBasisVec 3) := fun s ↦ by
    rw [esVectorField_def, Fin.sum_univ_two]
    have hy0 : (y s).ofLp 0 = 1 := by simp [y, errBasisVec_ofLp]
    have hy1 : (y s).ofLp 1 = a1 s := by simp [y, errBasisVec_ofLp]
    have hy2 : (y s).ofLp 2 = a2 s := by simp [y, errBasisVec_ofLp]
    change μ • (Real.exp (μ * s) • y s) +
      ((ω ^ (3 / 4 : ℝ) * Real.cos (ω * s)) •
          (errShiftMap (0 : Fin 4) 1 (Real.exp (μ * s) • y s) +
            errShiftMap (1 : Fin 4) 2 (Real.exp (μ * s) • y s)) +
        (ω ^ (3 / 4 : ℝ) * Real.cos (2 * (ω * s))) •
          errShiftMap (2 : Fin 4) 3 (Real.exp (μ * s) • y s)) = _
    simp only [errShiftMap_apply, PiLp.smul_apply, smul_eq_mul, hy0, hy1, hy2, mul_one]
    rw [show 2 * (ω * s) = 2 * ω * s by ring]
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, errBasisVec_ofLp]
    ring
  have htraj : IsGlobalTrajectory (esVectorField (err2F μ) err2U err2P ω) 0
      (errBasisVec (0 : Fin 4)) γ := by
    refine isGlobalTrajectory_of_hasDerivAt (by simp [γ, y, a1, a2, a3]) ?_ fun s ↦ ?_
    · simp_rw [hF]
      have hy_cont : Continuous y := Differentiable.continuous fun s ↦ (hy' s).differentiableAt
      have hexp_c : Continuous (fun s ↦ Real.exp (μ * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have ha1_c : Continuous a1 :=
        continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      have ha2_c : Continuous a2 :=
        continuous_const.mul
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
      exact ((continuous_const.mul hexp_c).smul hy_cont).add
        (hexp_c.smul (((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).smul
          (continuous_const.add (ha1_c.smul continuous_const))).add
          (((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).mul ha2_c).smul continuous_const)))
    · rw [hF s]
      have hexp' : HasDerivAt (fun τ ↦ Real.exp (μ * τ)) (μ * Real.exp (μ * s)) s :=
        (((hasDerivAt_id' s).const_mul μ).congr_deriv (by ring)).exp.congr_deriv (by ring)
      exact (hexp'.smul (hy' s)).congr_deriv (by abel)
  have heq := eq_esTrajectory_of_isGlobalTrajectory err2P err2U_assumptionUi
    ⟨1, err2F_assumptionFiWith hμ⟩ hω htraj
  rw [← congrFun heq (2 * Real.pi)]
  simp only [γ, y, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, errBasisVec_ofLp, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
  congr 1; dsimp [a3]
  have heq_f : (fun θ : ℝ ↦ Real.sin (ω * θ) ^ 2 * Real.cos (2 * ω * θ)) =
      fun θ ↦ Real.sin (ω * θ) ^ 2 * Real.cos (2 * (ω * θ)) := by funext θ; congr 2; ring
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ Real.sin θ ^ 2 * Real.cos (2 * θ)) hω0 (a := 0) (b := 2 * Real.pi)
  rw [heq_f, hsub, mul_zero, smul_eq_mul]
  have hper : Function.Periodic (fun θ : ℝ ↦ Real.sin θ ^ 2 * Real.cos (2 * θ)) (2 * Real.pi) :=
    fun θ ↦ by
      dsimp; rw [Real.sin_add_two_pi,
        show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hsplit : ∀ k : ℕ,
      (∫ θ in (0 : ℝ)..((k : ℝ) * (2 * Real.pi)), Real.sin θ ^ 2 * Real.cos (2 * θ)) =
        (k : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * Real.cos (2 * θ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        have hcont : Continuous (fun θ : ℝ ↦ Real.sin θ ^ 2 * Real.cos (2 * θ)) :=
          (Real.continuous_sin.pow 2).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        rw [Nat.cast_succ, add_mul, one_mul,
          ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
            (hcont.intervalIntegrable _ _), ih]
        have hshift := hper.intervalIntegral_add_eq ((k : ℝ) * (2 * Real.pi)) 0
        rw [zero_add] at hshift; rw [hshift]; ring
  rw [hsplit m, integral_sin_sq_cos_two_mul]
  change (1 / 2 : ℝ) * ω ^ (1 / 4 : ℝ) * (ω⁻¹ * (ω * (-Real.pi / 2))) = _
  field_simp [hω0]; ring

/-- Refutation of qualitative finite-horizon trajectory approximation without
`ThirdOrderCondition`: on `EuclideanSpace ℝ (Fin 4)` with $l = 2$, $p = (3/4, 3/4)$,
$u = (\cos, \cos(2\cdot))$, $f_0 = 0$, $f_1(x) = (0, x_0, x_1, 0)$, and
$f_2(x) = (0, 0, 0, x_2)$, all standing hypotheses and the `(LBS)` trajectory bound
($\bar{\Lambda} = 1$) hold, yet for $t_f = 2\pi$ and $D = 1$ there is no threshold
$\omega^\star > 0$ making $\|x_\omega(t) - \bar{x}(t)\| < D \|x_0\|$ for all
$\omega > \omega^\star$. -/
theorem counterexample_thirdOrder_approximation :
    ∃ (f : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (u : Fin 2 → ℝ → ℝ) (p : Fin 2 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)),
      AssumptionUi u ∧ AssumptionFiWith f 1 ∧ AssumptionPi f u p ∧
      (∀ i, p i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ (t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin 4)) (t : ℝ), lbsTrajectory f u p t₀ y₀ t = y₀) ∧
      ¬ ∃ ωStar : ℝ, 0 < ωStar ∧ ∀ ω : ℝ, ωStar < ω →
        ‖esTrajectory f u p ω 0 x₀ (2 * Real.pi) - lbsTrajectory f u p 0 x₀ (2 * Real.pi)‖ <
          1 * ‖x₀‖ := by
  have hμ : |(0 : ℝ)| ≤ 1 := by norm_num
  refine ⟨err2F 0, err2U, err2P, errBasisVec (0 : Fin 4), err2U_assumptionUi,
    err2F_assumptionFiWith hμ, err2F_assumptionPi 0,
    fun i ↦ by
      fin_cases i <;>
        simp only [err2P, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, mem_Ioo] <;> norm_num,
    fun t₀ y₀ t ↦ by rw [err2F_lbsTrajectory hμ t₀ y₀ t]; simp, ?_⟩
  rintro ⟨ωStar, _, hbound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max ωStar 16)
  have hm_gt_16 : (16 : ℝ) < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hm_pos : 0 < m := Nat.cast_pos.mp ((by norm_num : (0 : ℝ) < 16).trans hm_gt_16)
  have hlt := hbound (m : ℝ) ((le_max_left _ _).trans_lt hm)
  rw [err2F_lbsTrajectory hμ 0 (errBasisVec 0) (2 * Real.pi), zero_mul, Real.exp_zero, one_smul,
    norm_errBasisVec, mul_one] at hlt
  have hcoord := PiLp.norm_apply_le
    (esTrajectory (err2F 0) err2U err2P (m : ℝ) 0 (errBasisVec (0 : Fin 4)) (2 * Real.pi) -
      errBasisVec (0 : Fin 4)) (3 : Fin 4)
  rw [PiLp.sub_apply, err2F_esTrajectory_ofLp3 hμ hm_pos, errBasisVec_ofLp] at hcoord
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, zero_mul, Real.exp_zero, one_mul,
    Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)),
    abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) _)] at hcoord
  have hm14 : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [h16]; exact Real.rpow_le_rpow (by norm_num) hm_gt_16.le (by norm_num)
  nlinarith [Real.pi_gt_three]

/-- Refutation of global uniform exponential stability transfer without `ThirdOrderCondition`:
on `EuclideanSpace ℝ (Fin 4)` with $f_0(x) = -x$ and the same $f_1, f_2, u, p = (3/4, 3/4)$,
all standing hypotheses hold and `(LBS)` is globally uniformly exponentially stable with
$\bar{\alpha} = 1, \bar{\beta} = 1$, yet `(S)` fails to be globally uniformly exponentially
stable for large $\omega$. -/
theorem counterexample_thirdOrder_ges :
    ∃ (f : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (u : Fin 2 → ℝ → ℝ) (p : Fin 2 → ℝ),
      AssumptionUi u ∧ AssumptionFiWith f 1 ∧ AssumptionPi f u p ∧
      (∀ i, p i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (t : ℝ), t₀ ≤ t →
        ‖lbsTrajectory f u p t₀ x₀ t‖ ≤ 1 * ‖x₀‖ * Real.exp (-(1 : ℝ) * (t - t₀))) ∧
      ¬ ∃ ωStar : ℝ, 0 < ωStar ∧ ∃ α : ℝ, 1 ≤ α ∧ ∃ β : ℝ, 0 < β ∧
        ∀ ω : ℝ, ωStar < ω → ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (t : ℝ), t₀ ≤ t →
          ‖esTrajectory f u p ω t₀ x₀ t‖ ≤ α * ‖x₀‖ * Real.exp (-β * (t - t₀)) := by
  have hμ : |(-1 : ℝ)| ≤ 1 := by norm_num
  refine ⟨err2F (-1), err2U, err2P, err2U_assumptionUi, err2F_assumptionFiWith hμ,
    err2F_assumptionPi (-1),
    fun i ↦ by
      fin_cases i <;>
        simp only [err2P, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, mem_Ioo] <;> norm_num,
    ?_, ?_⟩
  · intro t₀ x₀ t _
    rw [err2F_lbsTrajectory hμ t₀ x₀ t, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]; linarith
  · rintro ⟨ωStar, _, α, hα, β, hβ, hges⟩
    let C : ℝ := α * Real.exp (2 * Real.pi)
    have hC_pos : 0 < C := mul_pos (by linarith) (Real.exp_pos _)
    obtain ⟨m, hm⟩ := exists_nat_gt (max ωStar ((2 * C) ^ 4))
    have hm_gt_C : (2 * C) ^ 4 < (m : ℝ) := (le_max_right _ _).trans_lt hm
    have hm_pos : 0 < m := Nat.cast_pos.mp ((pow_pos (by positivity) 4).trans hm_gt_C)
    have hle := hges (m : ℝ) ((le_max_left _ _).trans_lt hm) 0 (errBasisVec (0 : Fin 4))
      (2 * Real.pi) Real.two_pi_pos.le
    rw [norm_errBasisVec, mul_one, sub_zero] at hle
    have hnorm_le : ‖esTrajectory (err2F (-1)) err2U err2P (m : ℝ) 0 (errBasisVec (0 : Fin 4))
        (2 * Real.pi)‖ ≤ α :=
      hle.trans (mul_le_of_le_one_right (by linarith)
        (Real.exp_le_one_iff.mpr (by nlinarith [Real.two_pi_pos])))
    have hcoord := PiLp.norm_apply_le
      (esTrajectory (err2F (-1)) err2U err2P (m : ℝ) 0 (errBasisVec (0 : Fin 4)) (2 * Real.pi))
      (3 : Fin 4)
    rw [err2F_esTrajectory_ofLp3 hμ hm_pos, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)),
      abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) _)] at hcoord
    have hm14 : 2 * C ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : 2 * C = ((2 * C) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (2 * C) 4, ← Real.rpow_mul (by positivity : 0 ≤ 2 * C)]; norm_num
      rw [hpow]; exact Real.rpow_le_rpow (by positivity) hm_gt_C.le (by norm_num)
    have heinv : Real.exp ((-1 : ℝ) * (2 * Real.pi)) * Real.exp (2 * Real.pi) = 1 := by
      rw [← Real.exp_add]; simp
    have hprod := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm14 (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)).le)
      (Real.exp_pos _).le).trans (hcoord.trans hnorm_le)
    have hsimp : Real.exp ((-1 : ℝ) * (2 * Real.pi)) * ((Real.pi / 4) * (2 * C)) =
        (Real.pi / 2) * α := by
      dsimp [C]
      calc Real.exp ((-1 : ℝ) * (2 * Real.pi)) *
            ((Real.pi / 4) * (2 * (α * Real.exp (2 * Real.pi))))
        _ = (Real.exp ((-1 : ℝ) * (2 * Real.pi)) * Real.exp (2 * Real.pi)) *
              ((Real.pi / 2) * α) := by ring
        _ = (Real.pi / 2) * α := by rw [heinv, one_mul]
    rw [hsimp] at hprod; nlinarith [Real.pi_gt_three]

end

end Papers.arxiv_2409_03871
