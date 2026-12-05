module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_08912.BrokenSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Singularly Perturbed One-Dimensional Convection-Diffusion Boundary Value Problem

This module formalizes the continuous one-dimensional singularly perturbed convection-diffusion
two-point boundary value problem on `[0, 1]` for `arXiv:2402.08912v1`: the differential operator
`convDiffOp`, smooth coercive coefficient data `IsCoerciveConvDiffData`, classical Dirichlet
solutions `IsClassicalBVPSolution`, the singular-perturbation regime `SingularPerturbationRegime`,
weak energy identities and $H^1_0$ a priori estimates, classical uniqueness, global $C^\infty$
solvability of the second-order linear IVP and BVP, the small-`ε` comparison principle, and the
concrete benchmark coefficients from the numerical experiment section.

## Main declarations

- `Papers.arxiv_2402_08912.convDiffOp`: differential operator
  `L w(x) = -ε w''(x) + a(x) w'(x) + b(x) w(x)`.
- `Papers.arxiv_2402_08912.IsCoerciveConvDiffData`: smooth coercive convection-diffusion
  coefficient hypotheses `a(x) ≥ α > 0` and `b(x) - (1/2) a'(x) ≥ γ > 0` on `[0, 1]`.
- `Papers.arxiv_2402_08912.IsClassicalBVPSolution`: classical `C²` homogeneous Dirichlet BVP
  solution on `[0, 1]`, with broken Sobolev, jump, and energy-identity bridges.
- `Papers.arxiv_2402_08912.SingularPerturbationRegime`: singular-perturbation parameter regime
  `ε ≤ C₀ N⁻¹` together with the `ε ≤ C₀ N⁻²` specialization.
- `Papers.arxiv_2402_08912.exists_contDiff_convDiff_ivp`,
  `Papers.arxiv_2402_08912.exists_smooth_classicalBVPSolution`: global $C^\infty$ solvability of
  the second-order linear IVP and classical homogeneous Dirichlet BVP.
- `Papers.arxiv_2402_08912.exists_comparison_threshold`: small-`ε` comparison principle on
  `[0, 1]` valid without assuming pointwise positivity of `b`.
- `Papers.arxiv_2402_08912.benchmarkConvection`,
  `Papers.arxiv_2402_08912.benchmarkReaction`,
  `Papers.arxiv_2402_08912.isCoerciveConvDiffData_benchmark`: concrete coercive benchmark data
  `a(x) = 3 - x`, `b(x) = 1` with non-degenerate classical solution check.

## Source correspondence

- Section 1 (`\label{eq:SPP-1d}`, `lines 158–170`): singularly
  perturbed BVP `-ε w'' + a w' + b w = f` on `(0, 1)` with `w(0) = w(1) = 0`, `a ≥ α > 0`, and
  `b - (1/2) a' ≥ γ > 0`.
- Section 2.2 (`\label{assumption}`, `lines 260–262`): singular-perturbation regime `ε ≤ C N⁻¹`
  (and Section 5 `line 1318` regime `ε ≤ C N⁻²`).
- Section 6 (`\label{eq:KK-2}`, `lines 1323–1335`): benchmark convection-diffusion coefficients
  `a(x) = 3 - x` and `b(x) = 1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter
open scoped Topology ContDiff

/-! ### 1. Differential Operator, Coercive Coefficients, Classical BVP, and Parameter Regime -/

/-- One-dimensional singularly perturbed convection-diffusion differential operator
`(L w)(x) = -ε w''(x) + a(x) w'(x) + b(x) w(x)`. -/
noncomputable def convDiffOp (ε : ℝ) (a b w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -ε * deriv (deriv w) x + a x * deriv w x + b x * w x

/-- Function-level unfolded definition of `convDiffOp`. -/
theorem convDiffOp_def (ε : ℝ) (a b w : ℝ → ℝ) :
    convDiffOp ε a b w = fun x ↦ -ε * deriv (deriv w) x + a x * deriv w x + b x * w x := by rfl

@[simp, grind =]
theorem convDiffOp_apply (ε : ℝ) (a b w : ℝ → ℝ) (x : ℝ) :
    convDiffOp ε a b w x = -ε * deriv (deriv w) x + a x * deriv w x + b x * w x := by rfl

/-- Evaluation of `convDiffOp` on the zero function vanishes identically. -/
theorem convDiffOp_zero (ε : ℝ) (a b : ℝ → ℝ) (x : ℝ) : convDiffOp ε a b 0 x = 0 := by
  change convDiffOp ε a b (fun _ ↦ 0) x = 0; simp

/-- Additivity of `convDiffOp` on twice differentiable functions. -/
theorem convDiffOp_add (ε : ℝ) (a b : ℝ → ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : ℝ) :
    convDiffOp ε a b (u + v) x = convDiffOp ε a b u x + convDiffOp ε a b v x := by
  have hu2 := ((contDiff_succ_iff_deriv.mp hu).2.2).differentiable one_ne_zero
  have hv2 := ((contDiff_succ_iff_deriv.mp hv).2.2).differentiable one_ne_zero
  have hd1 : deriv (u + v) = deriv u + deriv v :=
    funext fun y ↦ deriv_add (hu.differentiable (by decide) y) (hv.differentiable (by decide) y)
  have hd2 : deriv (deriv (u + v)) x = deriv (deriv u) x + deriv (deriv v) x := by
    rw [hd1]; exact deriv_add (hu2 x) (hv2 x)
  rw [convDiffOp_apply, hd2, congrFun hd1 x]; simp only [Pi.add_apply, convDiffOp_apply]; ring

/-- Scalar linearity of `convDiffOp`. -/
theorem convDiffOp_smul (ε : ℝ) (a b : ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    convDiffOp ε a b (c • w) x = c * convDiffOp ε a b w x := by
  have hsmul : c • w = fun y ↦ c * w y := rfl
  have hd1 : deriv (c • w) = fun y ↦ c * deriv w y := by rw [hsmul, deriv_const_mul_field']
  have hd2 : deriv (deriv (c • w)) x = c * deriv (deriv w) x := by
    rw [hd1, deriv_const_mul_field]
  rw [convDiffOp_apply, hd2, congrFun hd1 x]; simp only [Pi.smul_apply, smul_eq_mul,
    convDiffOp_apply]; ring

/-- Negation linearity of `convDiffOp`. -/
theorem convDiffOp_neg (ε : ℝ) (a b w : ℝ → ℝ) (x : ℝ) :
    convDiffOp ε a b (-w) x = -convDiffOp ε a b w x := by
  simpa using convDiffOp_smul ε a b (-1 : ℝ) w x

/-- Subtraction linearity of `convDiffOp` on `C²` functions. -/
theorem convDiffOp_sub (ε : ℝ) (a b : ℝ → ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : ℝ) :
    convDiffOp ε a b (u - v) x = convDiffOp ε a b u x - convDiffOp ε a b v x := by
  have hnv : ContDiff ℝ 2 (-v) := hv.neg
  rw [sub_eq_add_neg, convDiffOp_add ε a b hu hnv x, convDiffOp_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `convDiffOp` on families of `C²` functions. -/
theorem convDiffOp_finset_sum {ι : Type*} (s : Finset ι) (ε : ℝ) (a b : ℝ → ℝ)
    (u : ι → ℝ → ℝ) (hu : ∀ i ∈ s, ContDiff ℝ 2 (u i)) (x : ℝ) :
    convDiffOp ε a b (∑ i ∈ s, u i) x = ∑ i ∈ s, convDiffOp ε a b (u i) x := by
  classical
  induction s using Finset.induction with
  | empty => exact convDiffOp_zero ε a b x
  | insert i t hit ih =>
    have hi : ContDiff ℝ 2 (u i) := hu i (Finset.mem_insert_self i t)
    have ht : ∀ j ∈ t, ContDiff ℝ 2 (u j) := fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    have hsum_t : ContDiff ℝ 2 (∑ j ∈ t, u j) := by
      rw [show (∑ j ∈ t, u j) = fun y ↦ ∑ j ∈ t, u j y by ext y; simp]
      exact ContDiff.sum ht
    rw [Finset.sum_insert hit, convDiffOp_add ε a b hi hsum_t x, ih ht, Finset.sum_insert hit]

/-- Local congruence of `convDiffOp` under germ equality of solutions and pointwise equality of
coefficients. -/
theorem convDiffOp_congr_eventuallyEq {ε : ℝ} {a₁ a₂ b₁ b₂ u₁ u₂ : ℝ → ℝ} {x : ℝ}
    (ha : a₁ x = a₂ x) (hb : b₁ x = b₂ x) (hu : u₁ =ᶠ[𝓝 x] u₂) :
    convDiffOp ε a₁ b₁ u₁ x = convDiffOp ε a₂ b₂ u₂ x := by
  have hd1 : deriv u₁ =ᶠ[𝓝 x] deriv u₂ := hu.deriv
  simp only [convDiffOp_apply, ha, hb, hu.eq_of_nhds, hd1.eq_of_nhds, hd1.deriv_eq]

/-- Standing smooth coercive coefficient hypotheses on `[0, 1]`:
`0 < α`, `0 < γ`, `a, b ∈ C^∞(ℝ)`, `a(x) ≥ α`, and `b(x) - (1/2) a'(x) ≥ γ` on `[0, 1]`. -/
def IsCoerciveConvDiffData (α γ : ℝ) (a b : ℝ → ℝ) : Prop :=
  0 < α ∧ 0 < γ ∧ ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, α ≤ a x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ b x - (1 / 2 : ℝ) * deriv a x)

/-- Unfolded definition of `IsCoerciveConvDiffData`. -/
theorem isCoerciveConvDiffData_def (α γ : ℝ) (a b : ℝ → ℝ) :
    IsCoerciveConvDiffData α γ a b ↔
      0 < α ∧ 0 < γ ∧ ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, α ≤ a x) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ b x - (1 / 2 : ℝ) * deriv a x) := by rfl

@[simp, grind =]
theorem isCoerciveConvDiffData_iff {α γ : ℝ} {a b : ℝ → ℝ} :
    IsCoerciveConvDiffData α γ a b ↔
      0 < α ∧ 0 < γ ∧ ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, α ≤ a x) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ b x - (1 / 2 : ℝ) * deriv a x) := by rfl

/-- Strict positivity `0 < α` from `IsCoerciveConvDiffData`. -/
theorem IsCoerciveConvDiffData.alpha_pos {α γ : ℝ} {a b : ℝ → ℝ}
    (h : IsCoerciveConvDiffData α γ a b) : 0 < α := h.1

/-- Strict positivity `0 < γ` from `IsCoerciveConvDiffData`. -/
theorem IsCoerciveConvDiffData.gamma_pos {α γ : ℝ} {a b : ℝ → ℝ}
    (h : IsCoerciveConvDiffData α γ a b) : 0 < γ := h.2.1

/-- Smoothness `ContDiff ℝ ∞ a` from `IsCoerciveConvDiffData`. -/
theorem IsCoerciveConvDiffData.contDiff_a {α γ : ℝ} {a b : ℝ → ℝ}
    (h : IsCoerciveConvDiffData α γ a b) : ContDiff ℝ ∞ a := h.2.2.1

/-- Smoothness `ContDiff ℝ ∞ b` from `IsCoerciveConvDiffData`. -/
theorem IsCoerciveConvDiffData.contDiff_b {α γ : ℝ} {a b : ℝ → ℝ}
    (h : IsCoerciveConvDiffData α γ a b) : ContDiff ℝ ∞ b := h.2.2.2.1

/-- Lower convection bound `α ≤ a x` on `[0, 1]` from `IsCoerciveConvDiffData`. -/
theorem IsCoerciveConvDiffData.le_convection {α γ : ℝ} {a b : ℝ → ℝ}
    (h : IsCoerciveConvDiffData α γ a b) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : α ≤ a x :=
  h.2.2.2.2.1 x hx

/-- Lower coercivity bound `γ ≤ b x - (1/2) a'(x)` on `[0, 1]` from `IsCoerciveConvDiffData`. -/
theorem IsCoerciveConvDiffData.le_coercive {α γ : ℝ} {a b : ℝ → ℝ}
    (h : IsCoerciveConvDiffData α γ a b) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    γ ≤ b x - (1 / 2 : ℝ) * deriv a x :=
  h.2.2.2.2.2 x hx

/-- Classical `C²` solution of the homogeneous Dirichlet boundary value problem
`-ε w'' + a w' + b w = f` on `[0, 1]` with `w(0) = w(1) = 0`. -/
def IsClassicalBVPSolution (ε : ℝ) (a b f w : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 w ∧ w 0 = 0 ∧ w 1 = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b w x = f x

/-- Unfolded definition of `IsClassicalBVPSolution`. -/
theorem isClassicalBVPSolution_def (ε : ℝ) (a b f w : ℝ → ℝ) :
    IsClassicalBVPSolution ε a b f w ↔
      ContDiff ℝ 2 w ∧ w 0 = 0 ∧ w 1 = 0 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b w x = f x := by rfl

@[simp, grind =]
theorem isClassicalBVPSolution_iff {ε : ℝ} {a b f w : ℝ → ℝ} :
    IsClassicalBVPSolution ε a b f w ↔
      ContDiff ℝ 2 w ∧ w 0 = 0 ∧ w 1 = 0 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffOp ε a b w x = f x := by rfl

/-- `C²` smoothness of a classical BVP solution. -/
theorem IsClassicalBVPSolution.contDiff {ε : ℝ} {a b f w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution ε a b f w) : ContDiff ℝ 2 w := hw.1

/-- Left homogeneous Dirichlet condition `w 0 = 0`. -/
theorem IsClassicalBVPSolution.eval_zero {ε : ℝ} {a b f w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution ε a b f w) : w 0 = 0 := hw.2.1

/-- Right homogeneous Dirichlet condition `w 1 = 0`. -/
theorem IsClassicalBVPSolution.eval_one {ε : ℝ} {a b f w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution ε a b f w) : w 1 = 0 := hw.2.2.1

/-- Pointwise differential equation on `[0, 1]`. -/
theorem IsClassicalBVPSolution.eq_on_Icc {ε : ℝ} {a b f w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution ε a b f w) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    convDiffOp ε a b w x = f x := hw.2.2.2 x hx

/-- Pointwise differential equation on the open unit interval `(0, 1)`. -/
theorem IsClassicalBVPSolution.eq_on_Ioo {ε : ℝ} {a b f w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution ε a b f w) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    convDiffOp ε a b w x = f x := hw.eq_on_Icc (Set.Ioo_subset_Icc_self hx)

/-- Every classical BVP solution belongs to `MemBrokenH P 2` on any unit-interval partition `P`. -/
theorem IsClassicalBVPSolution.memBrokenH_two {ε : ℝ} {a b f w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution ε a b f w) {N : ℕ} (P : UnitPartition1D N) :
    MemBrokenH P 2 w :=
  memBrokenH_of_contDiff P 2 hw.contDiff

/-- Every classical BVP solution belongs to `MemBrokenH P m` for all orders `m ≤ 2`. -/
theorem IsClassicalBVPSolution.memBrokenH_of_le {ε : ℝ} {a b f w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution ε a b f w) {N : ℕ} (P : UnitPartition1D N) {m : ℕ}
    (hm : m ≤ 2) : MemBrokenH P m w :=
  (hw.memBrokenH_two P).mono hm

/-- Every classical BVP solution has vanishing mesh jumps `[w]_j = 0` at all nodes. -/
theorem IsClassicalBVPSolution.nodeJump_eq_zero {ε : ℝ} {a b f w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution ε a b f w) {N : ℕ} (P : UnitPartition1D N) (j : Fin (N + 1)) :
    nodeJump P w j = 0 := by
  have hcont : ContinuousOn w (Set.Icc 0 1) := hw.contDiff.continuous.continuousOn
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), nodeJump_zero_of_continuousOn_Icc P hcont, hw.eval_zero]
  · by_cases hjN : j.val = N
    · rw [(Fin.ext hjN : j = Fin.last N), nodeJump_last_of_continuousOn_Icc P hcont,
        hw.eval_one, neg_zero]
    · exact nodeJump_of_continuousOn_Icc_interior P hcont (by omega) (by omega)

/-- Subtraction of two classical BVP solutions solves the BVP for `f₁ - f₂`. -/
theorem IsClassicalBVPSolution.sub {ε : ℝ} {a b f₁ f₂ w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsClassicalBVPSolution ε a b f₁ w₁) (hw₂ : IsClassicalBVPSolution ε a b f₂ w₂) :
    IsClassicalBVPSolution ε a b (f₁ - f₂) (w₁ - w₂) :=
  ⟨hw₁.contDiff.sub hw₂.contDiff, by simp [hw₁.eval_zero, hw₂.eval_zero],
    by simp [hw₁.eval_one, hw₂.eval_one], fun x hx ↦ by
      change convDiffOp ε a b (w₁ - w₂) x = f₁ x - f₂ x
      rw [convDiffOp_sub ε a b hw₁.contDiff hw₂.contDiff x, hw₁.eq_on_Icc hx, hw₂.eq_on_Icc hx]⟩

/-- Singular-perturbation parameter regime `ε ≤ C₀ N⁻¹`. -/
def SingularPerturbationRegime (ε C₀ : ℝ) (N : ℕ) : Prop :=
  ε ≤ C₀ * (N : ℝ)⁻¹

/-- Unfolded definition of `SingularPerturbationRegime`. -/
theorem singularPerturbationRegime_def (ε C₀ : ℝ) (N : ℕ) :
    SingularPerturbationRegime ε C₀ N ↔ ε ≤ C₀ * (N : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem singularPerturbationRegime_iff {ε C₀ : ℝ} {N : ℕ} :
    SingularPerturbationRegime ε C₀ N ↔ ε ≤ C₀ * (N : ℝ)⁻¹ := by rfl

/-- The supercloseness parameter regime `ε ≤ C₀ N⁻²` (`0 ≤ C₀`) implies
`SingularPerturbationRegime ε C₀ N`. -/
theorem singularPerturbationRegime_of_le_mul_rpow_neg_two {ε C₀ : ℝ} {N : ℕ}
    (hC₀ : 0 ≤ C₀) (hε : ε ≤ C₀ * (N : ℝ) ^ (-2 : ℝ)) :
    SingularPerturbationRegime ε C₀ N := by
  rw [singularPerturbationRegime_iff]
  rcases eq_or_ne N 0 with rfl | hN
  · have hz : (0 : ℝ) ^ (-2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simpa [hz] using hε
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    have hrpow : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact hε.trans (mul_le_mul_of_nonneg_left hrpow hC₀)

/-! ### 2. Weak Energy Identity, A Priori Estimates, and Classical Uniqueness -/

/-- Exact integration-by-parts energy identity for any `IsClassicalBVPSolution`:
`ε ∫₀¹ (w')² + ∫₀¹ (b - (1/2) a') w² = ∫₀¹ f w`. -/
theorem IsClassicalBVPSolution.energy_identity {ε : ℝ} {a b f w : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContinuousOn b (Set.Icc 0 1))
    (hw : IsClassicalBVPSolution ε a b f w) :
    ε * (∫ x in (0 : ℝ)..1, (deriv w x) ^ 2) +
        (∫ x in (0 : ℝ)..1, (b x - (1 / 2 : ℝ) * deriv a x) * (w x) ^ 2) =
      ∫ x in (0 : ℝ)..1, f x * w x := by
  have hw_d : Differentiable ℝ w := hw.contDiff.differentiable (by decide)
  have hdw_c1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw.contDiff).2.2
  have hdw_d : Differentiable ℝ (deriv w) := hdw_c1.differentiable one_ne_zero
  have hddw_c : Continuous (deriv (deriv w)) := (contDiff_one_iff_deriv.mp hdw_c1).2
  have ha_d : Differentiable ℝ a := ha.differentiable one_ne_zero
  have hda_c : Continuous (deriv a) := (contDiff_one_iff_deriv.mp ha).2
  have hint_w2 : IntervalIntegrable (fun x ↦ deriv (deriv w) x * w x) volume 0 1 :=
    (hddw_c.mul hw_d.continuous).intervalIntegrable 0 1
  have hint_dw2 : IntervalIntegrable (fun x ↦ (deriv w x) ^ 2) volume 0 1 :=
    (hdw_d.continuous.pow 2).intervalIntegrable 0 1
  have hint_daw2 : IntervalIntegrable (fun x ↦ deriv a x * (w x) ^ 2) volume 0 1 :=
    (hda_c.mul (hw_d.continuous.pow 2)).intervalIntegrable 0 1
  have hint_aww : IntervalIntegrable (fun x ↦ a x * deriv w x * w x) volume 0 1 :=
    ((ha.continuous.mul hdw_d.continuous).mul hw_d.continuous).intervalIntegrable 0 1
  have hint_bw2 : IntervalIntegrable (fun x ↦ b x * (w x) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((hb.mul (hw_d.continuous.pow 2).continuousOn).integrableOn_compact isCompact_Icc)
  have hibp_diff : (∫ x in (0 : ℝ)..1, (deriv (deriv w) x * w x + (deriv w x) ^ 2)) = 0 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y ↦ deriv w y * w y)
        (deriv (deriv w) x * w x + (deriv w x) ^ 2) x := fun x _ ↦ by
      convert (hdw_d x).hasDerivAt.mul (hw_d x).hasDerivAt using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_w2.add hint_dw2),
      hw.eval_one, hw.eval_zero]; ring
  have hibp_conv :
      (∫ x in (0 : ℝ)..1, (deriv a x * (w x) ^ 2 + 2 * (a x * deriv w x * w x))) = 0 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y ↦ a y * (w y * w y))
        (deriv a x * (w x) ^ 2 + 2 * (a x * deriv w x * w x)) x := fun x _ ↦ by
      convert (ha_d x).hasDerivAt.mul ((hw_d x).hasDerivAt.mul (hw_d x).hasDerivAt) using 1
      simp only [Pi.mul_apply]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_daw2.add (hint_aww.const_mul 2)),
      hw.eval_one, hw.eval_zero]; ring
  have h1 : (∫ x in (0 : ℝ)..1, deriv (deriv w) x * w x) =
      -(∫ x in (0 : ℝ)..1, (deriv w x) ^ 2) := by
    rw [intervalIntegral.integral_add hint_w2 hint_dw2] at hibp_diff; linarith
  have h2 : (∫ x in (0 : ℝ)..1, a x * deriv w x * w x) =
      -(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, deriv a x * (w x) ^ 2 := by
    rw [intervalIntegral.integral_add hint_daw2 (hint_aww.const_mul 2),
      intervalIntegral.integral_const_mul] at hibp_conv; linarith
  have hf_congr : (∫ x in (0 : ℝ)..1, f x * w x) =
      ∫ x in (0 : ℝ)..1, convDiffOp ε a b w x * w x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [hw.eq_on_Icc (by rwa [Set.uIcc_of_le zero_le_one] at hx)]
  have hrhs : (∫ x in (0 : ℝ)..1, convDiffOp ε a b w x * w x) =
      -ε * (∫ x in (0 : ℝ)..1, deriv (deriv w) x * w x) +
        (∫ x in (0 : ℝ)..1, a x * deriv w x * w x) + (∫ x in (0 : ℝ)..1, b x * (w x) ^ 2) := by
    rw [show (fun x ↦ convDiffOp ε a b w x * w x) =
        fun x ↦ ((-ε * (deriv (deriv w) x * w x)) + a x * deriv w x * w x) + b x * (w x) ^ 2 by
      ext x; simp only [convDiffOp_apply]; ring,
      intervalIntegral.integral_add ((hint_w2.const_mul (-ε)).add hint_aww) hint_bw2,
      intervalIntegral.integral_add (hint_w2.const_mul (-ε)) hint_aww,
      intervalIntegral.integral_const_mul]
  have hlhs : (∫ x in (0 : ℝ)..1, (b x - (1 / 2 : ℝ) * deriv a x) * (w x) ^ 2) =
      (∫ x in (0 : ℝ)..1, b x * (w x) ^ 2) -
        (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, deriv a x * (w x) ^ 2 := by
    rw [show (fun x ↦ (b x - (1 / 2 : ℝ) * deriv a x) * (w x) ^ 2) =
        fun x ↦ b x * (w x) ^ 2 - (1 / 2 : ℝ) * (deriv a x * (w x) ^ 2) by ext x; ring,
      intervalIntegral.integral_sub hint_bw2 (hint_daw2.const_mul _),
      intervalIntegral.integral_const_mul]
  rw [hf_congr, hrhs, h1, h2, hlhs]; ring

/-- Coercive energy estimates for a classical BVP solution:
`ε ∫₀¹ (w')² ≤ (1 / (4 γ)) ∫₀¹ f²` and `ε ∫₀¹ (w')² + (γ / 2) ∫₀¹ w² ≤ (1 / (2 γ)) ∫₀¹ f²`. -/
theorem IsClassicalBVPSolution.energy_estimates {ε γ : ℝ} {a b f w : ℝ → ℝ}
    (hγ : 0 < γ) (ha : ContDiff ℝ 1 a) (hb : ContinuousOn b (Set.Icc 0 1))
    (hcoerc : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ b x - (1 / 2 : ℝ) * deriv a x)
    (hw : IsClassicalBVPSolution ε a b f w) :
    ε * (∫ x in (0 : ℝ)..1, (deriv w x) ^ 2) ≤
        (1 / (4 * γ)) * (∫ x in (0 : ℝ)..1, (f x) ^ 2) ∧
      ε * (∫ x in (0 : ℝ)..1, (deriv w x) ^ 2) +
          (γ / 2) * (∫ x in (0 : ℝ)..1, (w x) ^ 2) ≤
        (1 / (2 * γ)) * (∫ x in (0 : ℝ)..1, (f x) ^ 2) := by
  have hw_c : Continuous w := hw.contDiff.continuous
  have hdw_c1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw.contDiff).2.2
  have hddw_c : Continuous (deriv (deriv w)) := (contDiff_one_iff_deriv.mp hdw_c1).2
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (((continuous_const.mul hddw_c).continuousOn.add
      (ha.continuous.continuousOn.mul hdw_c1.continuous.continuousOn)).add
      (hb.mul hw_c.continuousOn)).congr fun x hx ↦ (hw.eq_on_Icc hx).symm
  have hint_f2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((hf_cont.pow 2).integrableOn_compact isCompact_Icc)
  have hint_w2 : IntervalIntegrable (fun x ↦ (w x) ^ 2) volume 0 1 :=
    (hw_c.pow 2).intervalIntegrable 0 1
  have hint_fw : IntervalIntegrable (fun x ↦ f x * w x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((hf_cont.mul hw_c.continuousOn).integrableOn_compact isCompact_Icc)
  have hint_coerc :
      IntervalIntegrable (fun x ↦ (b x - (1 / 2 : ℝ) * deriv a x) * (w x) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (((hb.sub (continuous_const.mul (contDiff_one_iff_deriv.mp ha).2).continuousOn).mul
        (hw_c.pow 2).continuousOn).integrableOn_compact isCompact_Icc)
  have hlow : γ * (∫ x in (0 : ℝ)..1, (w x) ^ 2) ≤
      ∫ x in (0 : ℝ)..1, (b x - (1 / 2 : ℝ) * deriv a x) * (w x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hint_w2.const_mul γ) hint_coerc
      fun x hx ↦ mul_le_mul_of_nonneg_right (hcoerc x hx) (sq_nonneg _)
  have hid := hw.energy_identity ha hb
  have hyoung : ∀ δ : ℝ, 0 < δ → (∫ x in (0 : ℝ)..1, f x * w x) ≤
      (1 / (4 * δ)) * (∫ x in (0 : ℝ)..1, (f x) ^ 2) + δ * (∫ x in (0 : ℝ)..1, (w x) ^ 2) :=
    fun δ hδ ↦ by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint_f2.const_mul _) (hint_w2.const_mul _)]
      refine intervalIntegral.integral_mono_on zero_le_one hint_fw
        ((hint_f2.const_mul _).add (hint_w2.const_mul _)) fun x _ ↦ ?_
      have hsq : 0 ≤ (f x - 2 * δ * w x) ^ 2 / (4 * δ) := div_nonneg (sq_nonneg _) (by positivity)
      have hident : (1 / (4 * δ)) * (f x) ^ 2 + δ * (w x) ^ 2 - f x * w x =
          (f x - 2 * δ * w x) ^ 2 / (4 * δ) := by field_simp [hδ.ne']; ring
      linarith
  have hy1 := hyoung γ hγ
  have hy2 := hyoung (γ / 2) (half_pos hγ)
  rw [show 1 / (4 * (γ / 2)) = 1 / (2 * γ) by ring] at hy2
  exact ⟨by linarith, by linarith⟩

/-- Uniqueness of classical homogeneous Dirichlet BVP solutions on `[0, 1]`. -/
theorem IsClassicalBVPSolution.eqOn_Icc {ε γ : ℝ} {a b f w₁ w₂ : ℝ → ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (ha : ContDiff ℝ 1 a) (hb : ContinuousOn b (Set.Icc 0 1))
    (hcoerc : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ b x - (1 / 2 : ℝ) * deriv a x)
    (hw₁ : IsClassicalBVPSolution ε a b f w₁) (hw₂ : IsClassicalBVPSolution ε a b f w₂) :
    Set.EqOn w₁ w₂ (Set.Icc 0 1) := by
  let z : ℝ → ℝ := w₁ - w₂
  have hz : IsClassicalBVPSolution ε a b 0 z := by simpa [z, sub_self] using hw₁.sub hw₂
  have hest := (hz.energy_estimates hγ ha hb hcoerc).2
  rw [show (∫ x in (0 : ℝ)..1, ((0 : ℝ → ℝ) x) ^ 2) = 0 by simp, mul_zero] at hest
  have hdw_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (deriv z x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hz_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (z x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hint_zero : (∫ x in (0 : ℝ)..1, (z x) ^ 2) = 0 := by
    have h1 : 0 ≤ ε * ∫ x in (0 : ℝ)..1, (deriv z x) ^ 2 := mul_nonneg hε.le hdw_nn
    have h2 : (∫ x in (0 : ℝ)..1, (z x) ^ 2) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith : (γ / 2) * ∫ x in (0 : ℝ)..1, (z x) ^ 2 ≤ 0)
        (half_pos hγ)
    linarith
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hint_zero
  have hz_cont : Continuous fun x ↦ (z x) ^ 2 := hz.contDiff.continuous.pow 2
  have hae : (fun x ↦ (z x) ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hz_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self)).mp hint_zero
  have heq_ioo : Set.EqOn (fun x ↦ (z x) ^ 2) 0 (Set.Ioo 0 1) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hz_cont.continuousOn continuousOn_const
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have h := hz.eval_zero; simp only [z, Pi.sub_apply] at h; linarith
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have h := hz.eval_one; simp only [z, Pi.sub_apply] at h; linarith
    · have hzx : z x = 0 := sq_eq_zero_iff.mp (heq_ioo ⟨hx0, hx1⟩)
      simp only [z, Pi.sub_apply] at hzx; linarith

/-! ### 3. Global Linear 2nd-Order ODE IVP and Smooth Classical BVP Existence -/

private def linearODE2Vec (p q : ℝ → ℝ) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, p t * y.2 + q t * y.1)

private lemma linearODE2Vec_sub (p q : ℝ → ℝ) (t : ℝ) (y₁ y₂ : ℝ × ℝ) :
    linearODE2Vec p q t y₁ - linearODE2Vec p q t y₂ = linearODE2Vec p q t (y₁ - y₂) := by
  ext <;> simp [linearODE2Vec]; ring

private lemma norm_linearODE2Vec_le {p q : ℝ → ℝ} {Mp Mq t : ℝ}
    (hp : |p t| ≤ Mp) (hq : |q t| ≤ Mq) (y : ℝ × ℝ) :
    ‖linearODE2Vec p q t y‖ ≤ (1 + max Mp 0 + max Mq 0) * ‖y‖ := by
  have hy1 : |y.1| ≤ ‖y‖ := le_max_left |y.1| |y.2|
  have hy2 : |y.2| ≤ ‖y‖ := le_max_right |y.1| |y.2|
  have hp' : |p t| ≤ max Mp 0 := hp.trans (le_max_left _ _)
  have hq' : |q t| ≤ max Mq 0 := hq.trans (le_max_left _ _)
  rw [Prod.norm_def, linearODE2Vec, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le (by nlinarith [norm_nonneg y, le_max_right Mp 0, le_max_right Mq 0]) ?_
  calc
    |p t * y.2 + q t * y.1| ≤ |p t| * |y.2| + |q t| * |y.1| := by
      simpa only [abs_mul] using abs_add_le (p t * y.2) (q t * y.1)
    _ ≤ max Mp 0 * ‖y‖ + max Mq 0 * ‖y‖ :=
      add_le_add (mul_le_mul hp' hy2 (abs_nonneg _) (le_max_right _ _))
        (mul_le_mul hq' hy1 (abs_nonneg _) (le_max_right _ _))
    _ ≤ (1 + max Mp 0 + max Mq 0) * ‖y‖ := by nlinarith [norm_nonneg y]

private lemma norm_integral_zero_to_le_abs_pow {F : ℝ → ℝ × ℝ} {C : ℝ} (n : ℕ)
    (x : ℝ) (hpt : ∀ τ ∈ Set.uIcc 0 x, ‖F τ‖ ≤ C * |τ| ^ n) :
    ‖∫ τ in (0 : ℝ)..x, F τ‖ ≤ C * |x| ^ (n + 1) / ((n : ℝ) + 1) := by
  rcases le_total 0 x with hx | hx
  · have h1 : ‖∫ τ in (0 : ℝ)..x, F τ‖ ≤ ∫ τ in (0 : ℝ)..x, C * τ ^ n := by
      refine intervalIntegral.norm_integral_le_of_norm_le hx ?_
        ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 x)
      filter_upwards with τ hτ
      simpa [abs_of_nonneg hτ.1.le] using
        hpt τ (by rw [Set.uIcc_of_le hx]; exact ⟨hτ.1.le, hτ.2⟩)
    have hd : ∀ τ ∈ Set.uIcc 0 x,
        HasDerivAt (fun s : ℝ ↦ C * s ^ (n + 1) / ((n : ℝ) + 1)) (C * τ ^ n) τ := fun τ _ ↦ by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (n + 1)) (((n : ℝ) + 1) * τ ^ n) τ := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (n + 1) τ
      convert (hpow.const_mul C).div_const ((n : ℝ) + 1) using 1
      field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 x)] at h1
    simpa [abs_of_nonneg hx] using h1
  · rw [intervalIntegral.integral_symm x 0, norm_neg]
    have h1 : ‖∫ τ in x..0, F τ‖ ≤ ∫ τ in x..0, C * (-τ) ^ n := by
      refine intervalIntegral.norm_integral_le_of_norm_le hx ?_
        ((continuous_const.mul (continuous_neg.pow n)).intervalIntegrable x 0)
      filter_upwards with τ hτ
      simpa [abs_of_nonpos hτ.2] using
        hpt τ (by rw [Set.uIcc_comm, Set.uIcc_of_le hx]; exact ⟨hτ.1.le, hτ.2⟩)
    have hd : ∀ τ ∈ Set.uIcc x 0,
        HasDerivAt (fun s : ℝ ↦ -(C * (-s) ^ (n + 1) / ((n : ℝ) + 1))) (C * (-τ) ^ n) τ :=
      fun τ _ ↦ by
        have hpow : HasDerivAt (fun s : ℝ ↦ (-s) ^ (n + 1))
            (((n : ℝ) + 1) * (-τ) ^ n * (-1)) τ := by
          simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
            (hasDerivAt_pow (n + 1) (-τ)).comp τ (hasDerivAt_neg τ)
        convert ((hpow.const_mul C).div_const ((n : ℝ) + 1)).neg using 1
        field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_neg.pow n)).intervalIntegrable x 0)] at h1
    simpa [abs_of_nonpos hx] using h1

private noncomputable def picardIntegrand (p q r : ℝ → ℝ) {R : ℝ} (hle : -R ≤ R)
    (z : C(Set.Icc (-R) R, ℝ × ℝ)) (τ : ℝ) : ℝ × ℝ :=
  linearODE2Vec p q τ (z (Set.projIcc (-R) R hle τ)) + (0, r τ)

private lemma continuous_picardIntegrand {p q r : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) {R : ℝ} (hle : -R ≤ R) (z : C(Set.Icc (-R) R, ℝ × ℝ)) :
    Continuous (picardIntegrand p q r hle z) := by
  have hz : Continuous (fun τ ↦ z (Set.projIcc (-R) R hle τ)) :=
    z.continuous.comp continuous_projIcc
  unfold picardIntegrand linearODE2Vec
  exact (hz.snd.prodMk ((hp.mul hz.snd).add (hq.mul hz.fst))).add (continuous_const.prodMk hr)

private noncomputable def picardStep {p q r : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) (y₀ : ℝ × ℝ) {R : ℝ} (hle : -R ≤ R)
    (z : C(Set.Icc (-R) R, ℝ × ℝ)) : C(Set.Icc (-R) R, ℝ × ℝ) :=
  ⟨fun t ↦ y₀ + ∫ τ in (0 : ℝ)..t.1, picardIntegrand p q r hle z τ, by
    have hc := continuous_picardIntegrand hp hq hr hle z
    have hF : Continuous (fun x : ℝ ↦ y₀ + ∫ τ in (0 : ℝ)..x, picardIntegrand p q r hle z τ) :=
      continuous_const.add (continuous_iff_continuousAt.mpr fun x ↦
        (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
          (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt).continuousAt)
    exact hF.comp continuous_subtype_val⟩

private lemma exists_linearODE2_Ioo {p q r : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) (y₀ : ℝ × ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ Y : ℝ → ℝ × ℝ, Y 0 = y₀ ∧
      ∀ x ∈ Set.Ioo (-R) R, HasDerivAt Y (linearODE2Vec p q x (Y x) + (0, r x)) x := by
  have hle : -R ≤ R := by linarith
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R)
    hp.continuousOn
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R)
    hq.continuousOn
  let M₀ : ℝ := 1 + max Mp 0 + max Mq 0
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hvec_bd : ∀ τ ∈ Set.Icc (-R) R, ∀ y : ℝ × ℝ, ‖linearODE2Vec p q τ y‖ ≤ M₀ * ‖y‖ :=
    fun τ hτ y ↦ norm_linearODE2Vec_le (Real.norm_eq_abs _ ▸ hMp τ hτ)
      (Real.norm_eq_abs _ ▸ hMq τ hτ) y
  let step := picardStep hp hq hr y₀ hle
  let seq : ℕ → C(Set.Icc (-R) R, ℝ × ℝ) := fun n ↦ step^[n] (ContinuousMap.const _ y₀)
  let B : ℝ := ‖seq 1 - seq 0‖
  have hB_nn : 0 ≤ B := norm_nonneg _
  have hstep_sub : ∀ (u v : C(Set.Icc (-R) R, ℝ × ℝ)) (t : Set.Icc (-R) R),
      step u t - step v t = ∫ τ in (0 : ℝ)..t.1,
        linearODE2Vec p q τ ((u - v) (Set.projIcc (-R) R hle τ)) := fun u v t ↦ by
    change (y₀ + ∫ τ in (0 : ℝ)..t.1, picardIntegrand p q r hle u τ) -
      (y₀ + ∫ τ in (0 : ℝ)..t.1, picardIntegrand p q r hle v τ) = _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      ((continuous_picardIntegrand hp hq hr hle u).intervalIntegrable 0 t.1)
      ((continuous_picardIntegrand hp hq hr hle v).intervalIntegrable 0 t.1)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [picardIntegrand, add_sub_add_right_eq_sub, linearODE2Vec_sub,
      ContinuousMap.sub_apply]
  have hdiff_pt : ∀ (n : ℕ) (t : Set.Icc (-R) R),
      ‖seq (n + 1) t - seq n t‖ ≤ B * (M₀ * |t.1|) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero => intro t; simpa [B] using ContinuousMap.norm_coe_le_norm (seq 1 - seq 0) t
    | succ n ih =>
      intro t
      have hsucc_eq : seq (n + 2) t - seq (n + 1) t = step (seq (n + 1)) t - step (seq n) t := by
        simp only [seq, Function.iterate_succ_apply']
      rw [hsucc_eq, hstep_sub]
      have hb := norm_integral_zero_to_le_abs_pow (C := B * M₀ ^ (n + 1) / n.factorial)
        n t.1 fun τ hτ ↦ by
          have hτ_Icc : τ ∈ Set.Icc (-R) R := Set.uIcc_subset_Icc ⟨by linarith, hR.le⟩ t.2 hτ
          have hih := ih (Set.projIcc (-R) R hle τ)
          rw [congrArg Subtype.val (Set.projIcc_of_mem hle hτ_Icc)] at hih
          calc
            ‖linearODE2Vec p q τ ((seq (n + 1) - seq n) (Set.projIcc (-R) R hle τ))‖
                ≤ M₀ * ‖seq (n + 1) (Set.projIcc (-R) R hle τ) -
                    seq n (Set.projIcc (-R) R hle τ)‖ := hvec_bd τ hτ_Icc _
            _ ≤ M₀ * (B * (M₀ * |τ|) ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hih hM₀_nn
            _ = B * M₀ ^ (n + 1) / (n.factorial : ℝ) * |τ| ^ n := by rw [mul_pow, pow_succ]; ring
      refine hb.trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hfac, hn1]
  have hsum : Summable (fun n : ℕ ↦ dist (seq n) (seq (n + 1))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (M₀ * R)).mul_left B)
    rw [dist_comm, dist_eq_norm, ← mul_div_assoc]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ (hdiff_pt n t).trans ?_
    have habs : |t.1| ≤ R := abs_le.mpr t.2
    gcongr
  have hstep_lip : ∀ u v, ‖step u - step v‖ ≤ (M₀ * R) * ‖u - v‖ := fun u v ↦ by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    change ‖step u t - step v t‖ ≤ _
    rw [hstep_sub]
    have hb : ‖∫ τ in (0 : ℝ)..t.1,
        linearODE2Vec p q τ ((u - v) (Set.projIcc (-R) R hle τ))‖ ≤
        (M₀ * ‖u - v‖) * |t.1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Set.Icc (-R) R :=
          Set.uIcc_subset_Icc ⟨by linarith, hR.le⟩ t.2 (Set.uIoc_subset_uIcc hτ)
        exact (hvec_bd τ hτ_Icc _).trans (mul_le_mul_of_nonneg_left
          (ContinuousMap.norm_coe_le_norm (u - v) _) hM₀_nn)
    calc
      ‖∫ τ in (0 : ℝ)..t.1, linearODE2Vec p q τ ((u - v) (Set.projIcc (-R) R hle τ))‖
          ≤ M₀ * |t.1| * ‖u - v‖ := by simpa [sub_zero, mul_assoc, mul_comm] using hb
      _ ≤ (M₀ * R) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mpr t.2) hM₀_nn)
          (norm_nonneg _)
  have hstep_cont : Continuous step :=
    continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦
      ⟨δ / (M₀ * R + 1), div_pos hδ (by positivity), fun {v} huv ↦ by
        rw [dist_eq_norm] at huv ⊢
        calc
          ‖step v - step u‖ ≤ (M₀ * R + 1) * ‖v - u‖ :=
            (hstep_lip v u).trans (by nlinarith [norm_nonneg (v - u)])
          _ < (M₀ * R + 1) * (δ / (M₀ * R + 1)) := mul_lt_mul_of_pos_left huv (by positivity)
          _ = δ := mul_div_cancel₀ δ (by positivity)⟩
  obtain ⟨z_lim, hz_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  have ht1 : Tendsto (step ∘ seq) atTop (𝓝 z_lim) := by
    have heq : (step ∘ seq) = fun n ↦ seq (n + 1) :=
      funext fun n ↦ (Function.iterate_succ_apply' _ n _).symm
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hz_lim
  have hfix : step z_lim = z_lim :=
    tendsto_nhds_unique ((hstep_cont.tendsto z_lim).comp hz_lim) ht1
  let Y : ℝ → ℝ × ℝ := fun x ↦ y₀ + ∫ τ in (0 : ℝ)..x, picardIntegrand p q r hle z_lim τ
  refine ⟨Y, by simp [Y], fun x hx ↦ ?_⟩
  have hc := continuous_picardIntegrand hp hq hr hle z_lim
  have hd : HasDerivAt Y (picardIntegrand p q r hle z_lim x) x := by
    simpa [Y] using (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt).const_add y₀
  have hYx : Y x = z_lim ⟨x, Set.Ioo_subset_Icc_self hx⟩ :=
    congrArg (fun f : C(Set.Icc (-R) R, ℝ × ℝ) ↦ f ⟨x, Set.Ioo_subset_Icc_self hx⟩) hfix
  simpa [picardIntegrand, Set.projIcc_of_mem hle (Set.Ioo_subset_Icc_self hx), hYx] using hd

private lemma linearODE2_unique_Ioo {p q r : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {R : ℝ} (hR : 0 < R) {Y₁ Y₂ : ℝ → ℝ × ℝ} (h0 : Y₁ 0 = Y₂ 0)
    (hY₁ : ∀ x ∈ Set.Ioo (-R) R, HasDerivAt Y₁ (linearODE2Vec p q x (Y₁ x) + (0, r x)) x)
    (hY₂ : ∀ x ∈ Set.Ioo (-R) R, HasDerivAt Y₂ (linearODE2Vec p q x (Y₂ x) + (0, r x)) x) :
    Set.EqOn Y₁ Y₂ (Set.Ioo (-R) R) := by
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R)
    hp.continuousOn
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R)
    hq.continuousOn
  let K : NNReal := ⟨1 + max Mp 0 + max Mq 0, by positivity⟩
  have hlip : ∀ t ∈ Set.Ioo (-R) R,
      LipschitzOnWith K (fun y ↦ linearODE2Vec p q t y + (0, r t)) Set.univ := fun t ht ↦ by
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, linearODE2Vec_sub]
    exact norm_linearODE2Vec_le (Real.norm_eq_abs _ ▸ hMp t (Set.Ioo_subset_Icc_self ht))
      (Real.norm_eq_abs _ ▸ hMq t (Set.Ioo_subset_Icc_self ht)) (y₁ - y₂)
  exact ODE_solution_unique_of_mem_Ioo hlip ⟨by linarith, hR⟩
    (fun t ht ↦ ⟨hY₁ t ht, Set.mem_univ _⟩) (fun t ht ↦ ⟨hY₂ t ht, Set.mem_univ _⟩) h0

/-- Global $C^\infty$ existence for any non-degenerate second-order linear initial value problem
`-ε u'' + a u' + b u = g` on `ℝ` with prescribed `(u(0), u'(0)) = (y₀, y₁)`. -/
theorem exists_contDiff_convDiff_ivp {ε : ℝ} {a b g : ℝ → ℝ} (hε : 0 < ε)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g) (y₀ y₁ : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = y₀ ∧ deriv u 0 = y₁ ∧
      ∀ x : ℝ, convDiffOp ε a b u x = g x := by
  let p : ℝ → ℝ := fun x ↦ a x / ε
  let q : ℝ → ℝ := fun x ↦ b x / ε
  let r : ℝ → ℝ := fun x ↦ -g x / ε
  have hp_cd : ContDiff ℝ ∞ p := ha.div_const ε
  have hq_cd : ContDiff ℝ ∞ q := hb.div_const ε
  have hr_cd : ContDiff ℝ ∞ r := hg.neg.div_const ε
  choose Yseq hY0 hYderiv using fun n : ℕ ↦
    exists_linearODE2_Ioo hp_cd.continuous hq_cd.continuous hr_cd.continuous (y₀, y₁)
      (R := (n : ℝ) + 1) (by positivity)
  let idx : ℝ → ℕ := fun x ↦ Nat.floor |x| + 1
  have hmem_idx : ∀ x : ℝ, x ∈ Set.Ioo (-((idx x : ℝ) + 1)) ((idx x : ℝ) + 1) := fun x ↦ by
    have hlt : |x| < (Nat.floor |x| : ℝ) + 1 := Nat.lt_floor_add_one |x|
    have hcast : (idx x : ℝ) + 1 = (Nat.floor |x| : ℝ) + 2 := by
      simp only [idx, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast]
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  let Y : ℝ → ℝ × ℝ := fun x ↦ Yseq (idx x) x
  have hY_agree : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) →
      Y x = Yseq n x := fun n {x} hx ↦ by
    let m : ℕ := max n (idx x)
    have hnm : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (le_max_left n (idx x)) 1
    have hidxm : (idx x : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (le_max_right n (idx x)) 1
    have heq_n := linearODE2_unique_Ioo hp_cd.continuous hq_cd.continuous (R := (n : ℝ) + 1)
      (by positivity) ((hY0 n).trans (hY0 m).symm) (hYderiv n)
      (fun z hz ↦ hYderiv m z (Set.Ioo_subset_Ioo (by linarith) hnm hz)) hx
    have heq_i := linearODE2_unique_Ioo hp_cd.continuous hq_cd.continuous (R := (idx x : ℝ) + 1)
      (by positivity) ((hY0 (idx x)).trans (hY0 m).symm) (hYderiv (idx x))
      (fun z hz ↦ hYderiv m z (Set.Ioo_subset_Ioo (by linarith) hidxm hz)) (hmem_idx x)
    exact heq_i.trans heq_n.symm
  have hY_all : ∀ x : ℝ, HasDerivAt Y (linearODE2Vec p q x (Y x) + (0, r x)) x := fun x ↦ by
    have hev : Y =ᶠ[𝓝 x] Yseq (idx x) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (hmem_idx x)) fun _ hz ↦ hY_agree (idx x) hz
    rw [hev.eq_of_nhds]
    exact (hYderiv (idx x) x (hmem_idx x)).congr_of_eventuallyEq hev
  let u : ℝ → ℝ := fun x ↦ (Y x).1
  let v : ℝ → ℝ := fun x ↦ (Y x).2
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (v x) x := fun x ↦
    hasDerivAt_iff_tendsto_slope_zero.mpr (by
      simpa [Function.comp_def, u, v, linearODE2Vec] using
        (continuous_fst.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.mp (hY_all x)))
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (p x * v x + q x * u x + r x) x := fun x ↦
    hasDerivAt_iff_tendsto_slope_zero.mpr (by
      simpa [Function.comp_def, u, v, linearODE2Vec, add_assoc] using
        (continuous_snd.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.mp (hY_all x)))
  have hdu_eq : deriv u = v := funext fun x ↦ (hu_deriv x).deriv
  have hdv_eq : deriv v = fun x ↦ p x * v x + q x * u x + r x :=
    funext fun x ↦ (hv_deriv x).deriv
  have hdiff_u : Differentiable ℝ u := fun x ↦ (hu_deriv x).differentiableAt
  have hdiff_v : Differentiable ℝ v := fun x ↦ (hv_deriv x).differentiableAt
  have hsmooth : ∀ m : ℕ, ContDiff ℝ m u ∧ ContDiff ℝ m v := fun m ↦ by
    induction m with
    | zero => exact ⟨contDiff_zero.mpr hdiff_u.continuous, contDiff_zero.mpr hdiff_v.continuous⟩
    | succ m ih =>
      refine ⟨(contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr ⟨hdiff_u, by simp, hdu_eq ▸ ih.2⟩,
        (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr ⟨hdiff_v, by simp, ?_⟩⟩
      rw [hdv_eq]
      exact (((hp_cd.of_le (by simp)).mul ih.2).add
        ((hq_cd.of_le (by simp)).mul ih.1)).add (hr_cd.of_le (by simp))
  have hY0_eq : Y 0 = (y₀, y₁) := (hY_agree 0 (by simp)).trans (hY0 0)
  refine ⟨u, contDiff_infty.mpr fun m ↦ (hsmooth m).1, congrArg Prod.fst hY0_eq,
    by rw [hdu_eq]; exact congrArg Prod.snd hY0_eq, fun x ↦ ?_⟩
  have hdd : deriv (deriv u) x = (a x * v x + b x * u x - g x) / ε := by
    rw [hdu_eq, congrFun hdv_eq x]; simp only [p, q, r]; field_simp [hε.ne']; ring
  rw [convDiffOp_apply, hdd, hdu_eq]; field_simp [hε.ne']; ring

/-- Existence of a globally $C^\infty$ classical solution `u : ℝ → ℝ` to the homogeneous Dirichlet
BVP `-ε u'' + a u' + b u = f` on `[0, 1]` under coercive smooth coefficients. -/
theorem exists_smooth_classicalBVPSolution {ε γ : ℝ} {a b f : ℝ → ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (hcoerc : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ b x - (1 / 2 : ℝ) * deriv a x) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ IsClassicalBVPSolution ε a b f u ∧
      ∀ x : ℝ, convDiffOp ε a b u x = f x := by
  obtain ⟨up, hup_cd, hup0, _, hup_ode⟩ := exists_contDiff_convDiff_ivp hε ha hb hf 0 0
  obtain ⟨uh, huh_cd, huh0, hduh0, huh_ode⟩ := exists_contDiff_convDiff_ivp hε ha hb contDiff_const
    0 1
  have huh1_ne : uh 1 ≠ 0 := fun huh1 ↦ by
    have hsol_h : IsClassicalBVPSolution ε a b 0 uh :=
      ⟨huh_cd.of_le (by simp), huh0, huh1, fun x _ ↦ huh_ode x⟩
    have hsol_0 : IsClassicalBVPSolution ε a b 0 0 :=
      ⟨contDiff_const, rfl, rfl, fun x _ ↦ convDiffOp_zero ε a b x⟩
    have heq := hsol_h.eqOn_Icc hε hγ (ha.of_le (by simp)) hb.continuous.continuousOn hcoerc hsol_0
    have hderiv_ioo := eqOn_deriv_of_eqOn_Ioo (heq.mono Set.Ioo_subset_Icc_self)
    have htend : Tendsto (deriv uh) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (deriv uh 0)) :=
      ((huh_cd.of_le (m := 1) (by simp)).continuous_deriv le_rfl).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have htend0 : Tendsto (deriv uh) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have h0 : deriv (0 : ℝ → ℝ) x = 0 := by change deriv (fun _ : ℝ ↦ (0 : ℝ)) x = 0; simp
        exact ((hderiv_ioo hx).trans h0).symm)
    have _ : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; infer_instance
    linarith [tendsto_nhds_unique htend htend0, hduh0]
  let c : ℝ := up 1 / uh 1
  let u : ℝ → ℝ := up - c • uh
  have hu_cd : ContDiff ℝ ∞ u := hup_cd.sub (huh_cd.const_smul c)
  have hu_ode : ∀ x : ℝ, convDiffOp ε a b u x = f x := fun x ↦ by
    have hup2 : ContDiff ℝ 2 up := hup_cd.of_le (by simp)
    have hcu2 : ContDiff ℝ 2 (c • uh) := (huh_cd.const_smul c).of_le (by simp)
    dsimp only [u]
    rw [convDiffOp_sub ε a b hup2 hcu2 x, convDiffOp_smul, hup_ode x, huh_ode x]
    change f x - c * 0 = f x; ring
  refine ⟨u, hu_cd, ⟨hu_cd.of_le (by simp), by simp [u, hup0, huh0], ?_, fun x _ ↦ hu_ode x⟩,
    hu_ode⟩
  simp only [u, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ huh1_ne, sub_self]

/-! ### 4. Small-`ε` Comparison Principle on `[0, 1]` -/

private lemma second_deriv_nonneg_of_isLocalMin {v : ℝ → ℝ} {x₀ : ℝ}
    (hv : ContDiff ℝ 2 v) (hmin : IsLocalMin v x₀) :
    0 ≤ deriv (deriv v) x₀ := by
  by_contra! hneg
  have hv_d : Differentiable ℝ v := hv.differentiable (by decide)
  have hdw_c1 : ContDiff ℝ 1 (deriv v) := (contDiff_succ_iff_deriv.mp hv).2.2
  have hdv0 : deriv v x₀ = 0 := hmin.deriv_eq_zero
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmin
  have hev : ∀ᶠ t in nhdsWithin 0 ({0}ᶜ), t⁻¹ * (deriv v (x₀ + t) - deriv v x₀) < 0 :=
    (hasDerivAt_iff_tendsto_slope_zero.mp
      (hdw_c1.differentiable one_ne_zero x₀).hasDerivAt).eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
  let h : ℝ := min (δ / 2) (δ₁ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (half_pos hδ₁_pos)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope v (by linarith : x₀ < x₀ + h)
    hv_d.continuous.continuousOn hv_d.differentiableOn
  have hx_dist : dist (x₀ + h) x₀ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hslope_nn : 0 ≤ deriv v c := by
    rw [hc_eq, add_sub_cancel_left]; exact div_nonneg (sub_nonneg.mpr (hδ hx_dist)) hh_pos.le
  let t : ℝ := c - x₀
  have ht_pos : 0 < t := sub_pos.mpr hc_mem.1
  have ht_lt : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (show t < h by dsimp [t]; linarith [hc_mem.2]).trans
      ((min_le_right _ _).trans_lt (half_lt_self hδ₁_pos))
  have hslope_neg := hδ₁ ht_lt ht_pos.ne'
  rw [hdv0, sub_zero, show x₀ + t = c by dsimp [t]; ring] at hslope_neg
  exact not_le.mpr hslope_neg (mul_nonneg (inv_nonneg.mpr ht_pos.le) hslope_nn)

/-- Small-`ε` comparison / minimum principle on `[0, 1]` valid without assuming `b ≥ 0`:
given `a(x) ≥ α > 0` and `b` continuous on `[0, 1]`, there exists `ε₀ > 0` such that for all
`0 < ε ≤ ε₀` and `u ∈ C²(ℝ)` satisfying `u(0) ≥ 0`, `u(1) ≥ 0`, and `L_ε u ≥ 0` on `(0, 1)`,
one has `u(x) ≥ 0` for all `x ∈ [0, 1]`. -/
theorem exists_comparison_threshold {α : ℝ} {a b : ℝ → ℝ} (hα : 0 < α)
    (hb : ContinuousOn b (Set.Icc 0 1)) (ha_low : ∀ x ∈ Set.Icc (0 : ℝ) 1, α ≤ a x) :
    ∃ ε₀ > 0, ∀ {ε : ℝ} {u : ℝ → ℝ}, 0 < ε → ε ≤ ε₀ → ContDiff ℝ 2 u →
      0 ≤ u 0 → 0 ≤ u 1 → (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ convDiffOp ε a b u x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u x := by
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  let μ : ℝ := (max Mb 0 + 1) / α
  have hμ_pos : 0 < μ := div_pos (by positivity) hα
  let ε₀ : ℝ := 1 / (2 * μ ^ 2)
  refine ⟨ε₀, by positivity, fun {ε u} hε hε_le hu hu0 hu1 hLu x hx ↦ ?_⟩
  let v : ℝ → ℝ := fun y ↦ Real.exp (-μ * y) * u y
  have hv_cd : ContDiff ℝ 2 v :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hu
  by_contra! hux_neg
  have hvx_neg : v x < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hux_neg
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr
    zero_le_one⟩ hv_cd.continuous.continuousOn
  have hvx₀_neg : v x₀ < 0 := (hx₀_min hx).trans_lt hvx_neg
  have hv0_nn : 0 ≤ v 0 := by simp [v, hu0]
  have hv1_nn : 0 ≤ v 1 := mul_nonneg (Real.exp_pos _).le hu1
  have hx₀_ne0 : x₀ ≠ 0 := fun h0 ↦ by rw [h0] at hvx₀_neg; linarith
  have hx₀_ne1 : x₀ ≠ 1 := fun h1 ↦ by rw [h1] at hvx₀_neg; linarith
  have hx₀_ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne0.symm, lt_of_le_of_ne hx₀_mem.2 hx₀_ne1⟩
  have hloc_min : IsLocalMin v x₀ := hx₀_min.isLocalMin (Icc_mem_nhds hx₀_ioo.1 hx₀_ioo.2)
  have hdv0 : deriv v x₀ = 0 := hloc_min.deriv_eq_zero
  have hddv_nn : 0 ≤ deriv (deriv v) x₀ := second_deriv_nonneg_of_isLocalMin hv_cd hloc_min
  have hu_eq : u = fun y ↦ Real.exp (μ * y) * v y := by
    ext y; simp only [v, ← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hv_d : Differentiable ℝ v := hv_cd.differentiable (by decide)
  have hdv_d := ((contDiff_succ_iff_deriv.mp hv_cd).2.2).differentiable one_ne_zero
  have hexp_d : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.exp (μ * z)) (μ * Real.exp (μ * y)) y :=
    fun y ↦ by simpa [mul_comm] using ((hasDerivAt_id y).const_mul μ).exp
  have hdu_eq : deriv u = fun y ↦ Real.exp (μ * y) * (deriv v y + μ * v y) := by
    ext y
    have hd : HasDerivAt (fun z ↦ Real.exp (μ * z) * v z)
        (μ * Real.exp (μ * y) * v y + Real.exp (μ * y) * deriv v y) y :=
      (hexp_d y).mul (hv_d y).hasDerivAt
    rw [hu_eq, hd.deriv]; ring
  have hddu_x₀ : deriv (deriv u) x₀ =
      Real.exp (μ * x₀) * (deriv (deriv v) x₀ + 2 * μ * deriv v x₀ + μ ^ 2 * v x₀) := by
    have hd : HasDerivAt (fun y ↦ Real.exp (μ * y) * (deriv v y + μ * v y))
        (μ * Real.exp (μ * x₀) * (deriv v x₀ + μ * v x₀) +
          Real.exp (μ * x₀) * (deriv (deriv v) x₀ + μ * deriv v x₀)) x₀ :=
      (hexp_d x₀).mul ((hdv_d x₀).hasDerivAt.add ((hv_d x₀).hasDerivAt.const_mul μ))
    rw [hdu_eq, hd.deriv]; ring
  have hb_low : -max Mb 0 ≤ b x₀ :=
    neg_le_of_abs_le ((Real.norm_eq_abs (b x₀) ▸ hMb x₀ hx₀_mem).trans (le_max_left Mb 0))
  have hμa : max Mb 0 + 1 ≤ μ * a x₀ :=
    (div_mul_cancel₀ (max Mb 0 + 1) hα.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (ha_low x₀ hx₀_mem) hμ_pos.le)
  have hεμ2 : ε * μ ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hε_le (sq_nonneg _)).trans_eq
      (by dsimp [ε₀]; field_simp [hμ_pos.ne'])
  have hLu_neg : convDiffOp ε a b u x₀ < 0 := by
    rw [convDiffOp_apply, hddu_x₀, congrFun hdu_eq x₀, congrFun hu_eq x₀, hdv0,
      show -ε * (Real.exp (μ * x₀) * (deriv (deriv v) x₀ + 2 * μ * 0 + μ ^ 2 * v x₀)) +
          a x₀ * (Real.exp (μ * x₀) * (0 + μ * v x₀)) + b x₀ * (Real.exp (μ * x₀) * v x₀) =
        Real.exp (μ * x₀) * (-ε * deriv (deriv v) x₀ + (b x₀ + μ * a x₀ - ε * μ ^ 2) * v x₀) by
        ring]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _)
      (add_neg_of_nonpos_of_neg (by nlinarith) (mul_neg_of_pos_of_neg (by linarith) hvx₀_neg))
  linarith [hLu x₀ hx₀_ioo]

/-- Two-sided barrier comparison bound for small `ε`: if `±u` is dominated by a `C²` barrier `B`
at `0` and `1` and `|L_ε u| ≤ L_ε B` on `(0, 1)`, then `|u(x)| ≤ B(x)` on `[0, 1]`. -/
theorem abs_le_of_comparison {ε : ℝ} {a b u B : ℝ → ℝ}
    (hcmp : ∀ {v : ℝ → ℝ}, ContDiff ℝ 2 v → 0 ≤ v 0 → 0 ≤ v 1 →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ convDiffOp ε a b v x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v x)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B)
    (h0 : |u 0| ≤ B 0) (h1 : |u 1| ≤ B 1)
    (hL : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |convDiffOp ε a b u x| ≤ convDiffOp ε a b B x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ B x := fun x hx ↦ by
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have hBsub : ContDiff ℝ 2 (B - u) := hB.sub hu
  have hBadd : ContDiff ℝ 2 (B + u) := hB.add hu
  have hplus : 0 ≤ (B - u) x := hcmp hBsub (by simp; linarith) (by simp; linarith)
    (fun y hy ↦ by rw [convDiffOp_sub ε a b hB hu y]; linarith [(abs_le.mp (hL y hy)).2]) x hx
  have hminus : 0 ≤ (B + u) x := hcmp hBadd (by simp; linarith) (by simp; linarith)
    (fun y hy ↦ by rw [convDiffOp_add ε a b hB hu y]; linarith [(abs_le.mp (hL y hy)).1]) x hx
  simp only [Pi.sub_apply, Pi.add_apply] at hplus hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 5. Concrete Coercive Benchmark Coefficients and Non-Degeneracy -/

/-- Benchmark convection coefficient `a(x) = 3 - x`. -/
def benchmarkConvection (x : ℝ) : ℝ := 3 - x

/-- Function-level unfolded definition of `benchmarkConvection`. -/
theorem benchmarkConvection_def : benchmarkConvection = fun x ↦ 3 - x := by rfl

@[simp, grind =]
theorem benchmarkConvection_apply (x : ℝ) : benchmarkConvection x = 3 - x := by rfl

/-- Benchmark reaction coefficient `b(x) = 1`. -/
def benchmarkReaction (_ : ℝ) : ℝ := 1

/-- Function-level unfolded definition of `benchmarkReaction`. -/
theorem benchmarkReaction_def : benchmarkReaction = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem benchmarkReaction_apply (x : ℝ) : benchmarkReaction x = 1 := by rfl

/-- The benchmark coefficients `a(x) = 3 - x` and `b(x) = 1` satisfy `IsCoerciveConvDiffData` with
`α = 2` and `γ = 3 / 2`. -/
theorem isCoerciveConvDiffData_benchmark :
    IsCoerciveConvDiffData 2 (3 / 2) benchmarkConvection benchmarkReaction := by
  refine ⟨by norm_num, by norm_num, contDiff_const.sub contDiff_id, contDiff_const,
    fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · simp only [benchmarkConvection_apply]; linarith [hx.2]
  · have hd : deriv benchmarkConvection x = -1 := by
      rw [benchmarkConvection_def]; exact ((hasDerivAt_id x).const_sub 3).deriv
    rw [benchmarkReaction_apply, hd]; norm_num

/-- Every classical BVP solution for the benchmark coefficients with constant source `f = 1` is
strictly non-degenerate on `(0, 1)`. -/
theorem exists_ne_zero_of_benchmark_const_source {ε : ℝ} {w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution ε benchmarkConvection benchmarkReaction (fun _ ↦ 1) w) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, w x ≠ 0 := by
  by_contra! hzero
  have heq : w =ᶠ[𝓝 (1 / 2 : ℝ)] 0 :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1))
      fun x hx ↦ hzero x hx
  have hL : convDiffOp ε benchmarkConvection benchmarkReaction w (1 / 2) = 0 :=
    (convDiffOp_congr_eventuallyEq rfl rfl heq).trans
      (convDiffOp_zero ε benchmarkConvection benchmarkReaction (1 / 2))
  linarith [hw.eq_on_Icc (x := 1 / 2) (by norm_num)]

end Papers.arxiv_2402_08912
