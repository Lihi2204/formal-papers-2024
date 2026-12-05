/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "On improving
   generalization in a class of learning problems with the method of small parameters for
   weakly-controlled optimal gradient systems", arXiv:2412.08772,
   https://arxiv.org/abs/2412.08772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08772.Asymptotics
public import Papers.arxiv_2412_08772.Convergence
public import Papers.arxiv_2412_08772.Perturbation
public import Papers.arxiv_2412_08772.Problem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Source Discrepancies (`arXiv:2412.08772`, Section 2 and Appendix A)

Constructs a concrete one-dimensional quadratic-loss optimal control problem (`p = 1`,
`m₁ = m₂ = 1`, `h_θ(x) = θ x`, `ℓ(ŷ, y) = ½ (ŷ - y)²`, training datum `(1, 0)`, validation datum
`(1, 1)`, control set `U = [-1, 1]`, horizon `T = 1`, initial state `θ₀ = 1`) satisfying every
standing and local
assumption of Getachew K. Befekadu, *"On improving generalization in a class of learning problems
with the method of small parameters for weakly-controlled optimal gradient systems"*
(`arXiv:2412.08772`), and proves compiling counterexamples for the errata documented in
`README.md#formalization-notes`:

* **Literal `Eq2.4` / Algorithm Step 1 / Appendix A (L364):** The paper writes
  $\dot{p}^0(t) = \nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)})$, omitting the costate factor
  $p^0(t)$. On this genuine problem, the true zeroth-order costate `exP0` (the $\epsilon \to 0^+$
  limit of `exPEps` and solution to repaired `IsZerothCostate`) satisfies
  $\dot{p}^0(t) < \nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)})$ everywhere on $[0, 1]$, and solving
  the literal equation produces `exPLit` with negative initial value `exPLit 0 < 0`, selecting
  suboptimal control `-1` instead of the unique optimal control `exU0 ≡ 1`.
* **Literal `Eq2.8` and `Eq2.9`:** The paper states exact equality between the nonlinear empirical
  loss changes $J_0(\theta^\epsilon(T), \mathcal{Z}^{(k)}) - J_0(\theta^0(T), \mathcal{Z}^{(k)})$
  and `firstOrderLossImprovement` without the $+\,\mathcal{O}(\epsilon^2)$ error term. For every
  $\epsilon \in (0, 1/2)$ along the exact optimal trajectory `exθEps ε`, strict inequality holds for
  both training (`Eq2.8`) and validation (`Eq2.9`) losses.

## Main declarations

* `Papers.arxiv_2412_08772.exHyp`, `Papers.arxiv_2412_08772.exLoss`,
  `Papers.arxiv_2412_08772.exZ1`, `Papers.arxiv_2412_08772.exZ2`,
  `Papers.arxiv_2412_08772.exΦ`, `Papers.arxiv_2412_08772.exθ0`,
  `Papers.arxiv_2412_08772.exP0`, `Papers.arxiv_2412_08772.exU0`,
  `Papers.arxiv_2412_08772.exθ1`, `Papers.arxiv_2412_08772.exθEps`,
  `Papers.arxiv_2412_08772.exPEps`, `Papers.arxiv_2412_08772.exPLit`: explicit 1D optimal
  control benchmark and trajectories.
* `Papers.arxiv_2412_08772.ex_isOptimalControl`: proves optimality of `(exU0, exθEps ε)` over
  all admissible controls for `ε ∈ Ioo 0 (1 / 2)`.
* `Papers.arxiv_2412_08772.ex_costate_eq14` and
  `Papers.arxiv_2412_08772.ex_asymptotic_expansions`: verifies the Pontryagin Euler–Lagrange
  system `(Eq1.3)–(Eq1.5)` and asymptotic expansions `(Eq2.1)`.
* `Papers.arxiv_2412_08772.literal_eq24_false_for_zerothCostate`: refutes literal `Eq2.4` /
  Algorithm Step 1 / Appendix A and proves sign reversal of `exPLit 0`.
* `Papers.arxiv_2412_08772.literal_eq28_eq29_false_exact_equality`: refutes exact equality in
  literal `Eq2.8` and `Eq2.9` for all `ε ∈ Ioo 0 (1 / 2)`.

## Source correspondence

* Main compiled TeX source in `arXiv:2412.08772` (`\label{Eq2.4}`,
  Algorithm Step 1, Appendix A lines 362–366, `arXiv:2412.08772`):
  all declarations in `Papers.arxiv_2412_08772`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2412_08772

section Counterexamples

/-- Canonical embedding of `ℝ` into 1-dimensional `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def vec1 (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ c)

@[simp] theorem vec1_apply (c : ℝ) (i : Fin 1) : (vec1 c).ofLp i = c := rfl

theorem eq_vec1_ofLp (θ : EuclideanSpace ℝ (Fin 1)) : θ = vec1 (θ.ofLp 0) := by
  ext i
  fin_cases i
  rfl

@[simp] theorem vec1_add (a b : ℝ) : vec1 a + vec1 b = vec1 (a + b) := by
  ext i; rfl

@[simp] theorem vec1_sub (a b : ℝ) : vec1 a - vec1 b = vec1 (a - b) := by
  ext i; rfl

@[simp] theorem vec1_smul (a b : ℝ) : a • vec1 b = vec1 (a * b) := by
  ext i; rfl

@[simp] theorem vec1_neg (a : ℝ) : -vec1 a = vec1 (-a) := by
  ext i; rfl

@[simp] theorem vec1_zero : vec1 0 = (0 : EuclideanSpace ℝ (Fin 1)) := by
  ext i; rfl

@[simp] theorem norm_vec1 (c : ℝ) : ‖vec1 c‖ = |c| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, vec1_apply,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

@[simp] theorem inner_vec1_vec1 (a b : ℝ) : inner ℝ (vec1 a) (vec1 b) = a * b := by
  rw [PiLp.inner_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, vec1_apply,
    RCLike.inner_apply, conj_trivial, mul_comm]

private lemma continuous_vec1 : Continuous vec1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

private lemma hasDerivAt_vec1 {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ vec1 (f s)) (vec1 f') t := by
  have heq : (fun s ↦ vec1 (f s)) = fun s ↦ f s • vec1 1 := by
    ext s i; simp
  rw [heq]
  convert hf.smul_const (vec1 1) using 1
  simp

private lemma intervalIntegral_eq_sub_of_hasDerivAt_vec1
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (g s) s)
    (hg : ContinuousOn g (Icc a b)) :
    vec1 (f b) - vec1 (f a) = ∫ s in a..b, vec1 (g s) := by
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun r ↦ vec1 (f r)) (vec1 (g s)) s := by
    rw [uIcc_of_le hab]
    exact fun s hs ↦ hasDerivAt_vec1 (hf s hs)
  have hint : IntervalIntegrable (fun s ↦ vec1 (g s)) volume a b :=
    (continuous_vec1.comp_continuousOn hg).intervalIntegrable_of_Icc hab
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm

/-- Linear 1D hypothesis `h_θ(x) = θ₀ * x`. -/
@[expose] def exHyp (θ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) : ℝ := θ.ofLp 0 * x

/-- Half-squared loss `ℓ(ŷ, y) = ½ (ŷ - y)²`. -/
@[expose] noncomputable def exLoss (yHat y : ℝ) : ℝ := (1 / 2 : ℝ) * (yHat - y) ^ 2

/-- Singleton training dataset `Z^{(1)} = [(1, 0)]`. -/
@[expose] def exZ1 : Fin 1 → ℝ × ℝ := ![(1, 0)]

/-- Singleton validation dataset `Z^{(2)} = [(1, 1)]`. -/
@[expose] def exZ2 : Fin 1 → ℝ × ℝ := ![(1, 1)]

/-- Validation objective `Φ(θ) = J_0(θ, Z^{(2)}) = ½ (θ₀ - 1)²`. -/
@[expose] noncomputable def exΦ (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  empiricalLoss exHyp exLoss exZ2 θ

/-- Compact admissible control set `U = [-1, 1]`. -/
@[expose] def exU : Set ℝ := Icc (-1) 1

/-- Horizon `T = 1`, bounding radius `R = 2`, and initial parameter `θ₀ = (1)`. -/
@[expose] def exT : ℝ := 1

/-- Bounding radius `R = 2` for the 1D optimal control benchmark. -/
@[expose] def exR : ℝ := 2

/-- Initial parameter `θ₀ = (1)` at `t = 0`. -/
@[expose] noncomputable def exθ₀ : EuclideanSpace ℝ (Fin 1) := vec1 1

/-- Unperturbed gradient trajectory `θ^0(t) = e^{-t}`. -/
@[expose] noncomputable def exθ0 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := vec1 (Real.exp (-t))

/-- Repaired zeroth-order costate `p^0(t) = (1 - e^{-1}) e^{t - 1}`. -/
@[expose] noncomputable def exP0 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  vec1 ((1 - Real.exp (-1)) * Real.exp (t - 1))

/-- First-order costate term `p^1(t)` matching `exPEps` to order `O(ε²)`. -/
@[expose] noncomputable def exP1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  let a := 1 - Real.exp (-t)
  let b := 1 - Real.exp (-1)
  vec1 ((2 * b - 3 * b * Real.exp (-1) - 2 * a * (1 - Real.exp (-1))) * Real.exp (t - 1))

/-- Maximizing zeroth-order control `u^0(t) = 1`. -/
@[expose] def exU0 (_ : ℝ) : ℝ := 1

/-- First-order variational state `θ^1(t) = e^{-t}(1 - e^{-t})`. -/
@[expose] noncomputable def exθ1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  vec1 (Real.exp (-t) * (1 - Real.exp (-t)))

/-- Exact controlled state trajectory `θ^ε(t) = e^{-t} / (1 - ε (1 - e^{-t}))` for `u ≡ 1`. -/
@[expose] noncomputable def exθEps (ε t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  vec1 (Real.exp (-t) / (1 - ε * (1 - Real.exp (-t))))

/-- Exact Pontryagin costate trajectory `p^ε(t)` along `(exU0, exθEps ε)`. -/
@[expose] noncomputable def exPEps (ε t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  vec1 ((1 - (exθEps ε 1).ofLp 0) * Real.exp (t - 1) *
    ((1 - ε * (1 - Real.exp (-t))) / (1 - ε * (1 - Real.exp (-1)))) ^ 2)

/-- Unique solution `p_lit(t) = t - e^{-1}` to the literal `Eq2.4` equation `p'(t) = 1`,
`p(1) = 1 - e^{-1}`. -/
@[expose] noncomputable def exPLit (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  vec1 (t - Real.exp (-1))

theorem ex_empiricalLoss_Z1 (θ : EuclideanSpace ℝ (Fin 1)) :
    empiricalLoss exHyp exLoss exZ1 θ = (1 / 2 : ℝ) * (θ.ofLp 0) ^ 2 := by
  simp only [empiricalLoss_apply, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, exZ1, Matrix.cons_val_zero, exLoss, exHyp,
    mul_one, sub_zero]

theorem ex_empiricalLoss_Z2 (θ : EuclideanSpace ℝ (Fin 1)) :
    exΦ θ = (1 / 2 : ℝ) * (θ.ofLp 0 - 1) ^ 2 := by
  simp only [exΦ, empiricalLoss_apply, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, exZ2, Matrix.cons_val_zero, exLoss, exHyp,
    mul_one]

theorem ex_contDiff_Z1 : ContDiff ℝ 3 (empiricalLoss exHyp exLoss exZ1) := by
  have heq : empiricalLoss exHyp exLoss exZ1 =
      fun θ ↦ (1 / 2 : ℝ) * (inner ℝ (vec1 1) θ) ^ 2 := by
    ext θ; rw [ex_empiricalLoss_Z1, PiLp.inner_apply]; simp
  rw [heq]
  exact contDiff_const.mul (((innerSL ℝ (vec1 1)).contDiff).pow 2)

theorem ex_contDiff_Φ : ContDiff ℝ 2 exΦ := by
  have heq : exΦ = fun θ ↦ (1 / 2 : ℝ) * (inner ℝ (vec1 1) θ - 1) ^ 2 := by
    ext θ; rw [ex_empiricalLoss_Z2, PiLp.inner_apply]; simp
  rw [heq]
  exact contDiff_const.mul ((((innerSL ℝ (vec1 1)).contDiff).sub contDiff_const).pow 2)

private lemma hasGradientAt_exZ1 (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (empiricalLoss exHyp exLoss exZ1) θ θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ ϑ.ofLp 0)
      (innerSL ℝ (vec1 1)) θ := by
    convert (innerSL ℝ (vec1 1)).hasFDerivAt using 1
    ext ϑ; rw [innerSL_apply_apply, PiLp.inner_apply]; simp
  have hsq : HasFDerivAt (fun ϑ ↦ (1 / 2 : ℝ) * (ϑ.ofLp 0) ^ 2)
      ((1 / 2 : ℝ) • ((2 * θ.ofLp 0) • (innerSL ℝ (vec1 1)))) θ := by
    convert (hproj.pow 2).const_mul (1 / 2 : ℝ) using 1
    ring_nf
  have heq : (fun ϑ ↦ (1 / 2 : ℝ) * (ϑ.ofLp 0) ^ 2) = empiricalLoss exHyp exLoss exZ1 := by
    ext ϑ; exact (ex_empiricalLoss_Z1 ϑ).symm
  rw [heq] at hsq
  convert hsq using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
    PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.inner_apply, conj_trivial, vec1_apply, smul_eq_mul]
  ring

theorem ex_gradient_Z1 (θ : EuclideanSpace ℝ (Fin 1)) :
    gradient (empiricalLoss exHyp exLoss exZ1) θ = θ :=
  (hasGradientAt_exZ1 θ).gradient

private lemma hasGradientAt_exΦ (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt exΦ (θ - vec1 1) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ ϑ.ofLp 0 - 1)
      (innerSL ℝ (vec1 1)) θ := by
    have heq0 : (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ ϑ.ofLp 0 - 1) =
        fun ϑ ↦ inner ℝ (vec1 1) ϑ - 1 := by
      ext ϑ; rw [PiLp.inner_apply]; simp
    rw [heq0]
    simpa using ((innerSL ℝ (vec1 1)).hasFDerivAt).fun_sub (hasFDerivAt_const (1 : ℝ) θ)
  have hsq : HasFDerivAt (fun ϑ ↦ (1 / 2 : ℝ) * (ϑ.ofLp 0 - 1) ^ 2)
      ((1 / 2 : ℝ) • ((2 * (θ.ofLp 0 - 1)) • (innerSL ℝ (vec1 1)))) θ := by
    convert (hproj.pow 2).const_mul (1 / 2 : ℝ) using 1
    ring_nf
  have heq : (fun ϑ ↦ (1 / 2 : ℝ) * (ϑ.ofLp 0 - 1) ^ 2) = exΦ := by
    ext ϑ; exact (ex_empiricalLoss_Z2 ϑ).symm
  rw [heq] at hsq
  convert hsq using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
    PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.inner_apply, conj_trivial, vec1_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem ex_gradient_Φ (θ : EuclideanSpace ℝ (Fin 1)) :
    gradient exΦ θ = θ - vec1 1 :=
  (hasGradientAt_exΦ θ).gradient

theorem ex_gradSqField_Z1 (θ : EuclideanSpace ℝ (Fin 1)) :
    gradSqField exHyp exLoss exZ1 θ = vec1 ((θ.ofLp 0) ^ 2) := by
  ext i; fin_cases i
  rw [gradSqField_apply, ex_gradient_Z1 θ]; rfl

theorem ex_hessianLin_Z1 (θ : EuclideanSpace ℝ (Fin 1)) :
    hessianLin (empiricalLoss exHyp exLoss exZ1) θ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hgrad : gradient (empiricalLoss exHyp exLoss exZ1) = fun ϑ ↦ ϑ := by
    ext ϑ i; rw [ex_gradient_Z1 ϑ]
  rw [hessianLin_def, hgrad, fderiv_fun_id]

theorem ex_hessianMatrix_Z1 (θ : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix (empiricalLoss exHyp exLoss exZ1) θ 0 0 = 1 := by
  rw [hessianMatrix_apply, ex_hessianLin_Z1 θ]
  simp

theorem ex_fderiv_gradSqField_Z1_adjoint (θ p : EuclideanSpace ℝ (Fin 1)) :
    (fderiv ℝ (gradSqField exHyp exLoss exZ1) θ).adjoint p = (2 * θ.ofLp 0) • p := by
  have heq : gradSqField exHyp exLoss exZ1 =
      fun ϑ ↦ (inner ℝ (vec1 1) ϑ) ^ 2 • vec1 1 := by
    ext ϑ i; fin_cases i
    rw [ex_gradSqField_Z1, PiLp.inner_apply]
    simp
  have hd : HasFDerivAt (gradSqField exHyp exLoss exZ1)
      (((2 * inner ℝ (vec1 1) θ) • innerSL ℝ (vec1 1)).smulRight (vec1 1)) θ := by
    rw [heq]
    have hlin : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ inner ℝ (vec1 1) ϑ)
        (innerSL ℝ (vec1 1)) θ := (innerSL ℝ (vec1 1)).hasFDerivAt
    have h1 : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ (inner ℝ (vec1 1) ϑ) ^ 2)
        ((2 * inner ℝ (vec1 1) θ) • innerSL ℝ (vec1 1)) θ := by
      convert (hlin.pow 2 : HasFDerivAt _ _ θ) using 1
      ext v; simp [innerSL_apply_apply]
    exact h1.smul_const (vec1 1)
  rw [hd.fderiv]
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.inner_apply, conj_trivial, vec1_apply, smul_eq_mul, PiLp.smul_apply]
  ring

theorem ex_denom_pos {ε t : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (ht : t ∈ Icc 0 1) :
    1 / 2 < 1 - ε * (1 - Real.exp (-t)) := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  nlinarith

theorem ex_exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by positivity) (by norm_num; linarith)

theorem ex_thetaEps_lt_one {ε t : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (ht : t ∈ Icc 0 1) :
    0 < (exθEps ε t).ofLp 0 ∧ (exθEps ε t).ofLp 0 ≤ 1 / (1 - ε * (1 - Real.exp (-t))) := by
  have hd := ex_denom_pos hε₀ hε ht
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  refine ⟨div_pos hexp_pos (by linarith), div_le_div_of_nonneg_right hexp_le (by linarith)⟩

theorem ex_thetaEps_one_lt_one {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    (exθEps ε 1).ofLp 0 < 1 := by
  have hd := ex_denom_pos hε₀ hε (right_mem_Icc.mpr zero_le_one)
  have hexp := ex_exp_neg_one_lt_half
  rw [exθEps, vec1_apply, div_lt_one (by linarith)]
  nlinarith

theorem ex_thetaEps_mem_ball {ε t : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (ht : t ∈ Icc 0 1) :
    exθEps ε t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
  rw [Metric.mem_ball, dist_zero_right, exθEps, norm_vec1]
  have hd := ex_denom_pos hε₀ hε ht
  have hpos := (ex_thetaEps_lt_one hε₀ hε ht).1
  rw [exθEps, vec1_apply] at hpos
  rw [abs_of_pos hpos, div_lt_iff₀ (by linarith)]
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  nlinarith

theorem ex_isUnperturbedState : IsUnperturbedState exHyp exLoss exZ1 exθ₀ 1 exθ0 := by
  refine ⟨(continuous_vec1.comp (Real.continuous_exp.comp continuous_neg)).continuousOn,
    fun t ht ↦ ?_⟩
  have hid := intervalIntegral_eq_sub_of_hasDerivAt_vec1 ht.1
    (f := fun s ↦ Real.exp (-s)) (g := fun s ↦ -Real.exp (-s))
    (fun s _ ↦ by simpa using (hasDerivAt_id s).neg.exp)
    (Real.continuous_exp.comp continuous_neg).neg.continuousOn
  have hsub : exθ0 t = exθ₀ + (vec1 (Real.exp (-t)) - vec1 (Real.exp (-0))) := by
    simp [exθ0, exθ₀]
  rw [hsub, hid]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [ex_gradient_Z1]; rfl

theorem ex_isZerothCostate : IsZerothCostate exHyp exLoss exZ1 exΦ 1 exθ0 exP0 := by
  refine ⟨(continuous_vec1.comp
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const))))
      |>.continuousOn,
    fun t ht ↦ ?_⟩
  have hid := intervalIntegral_eq_sub_of_hasDerivAt_vec1 ht.2
    (f := fun s ↦ (1 - Real.exp (-1)) * Real.exp (s - 1))
    (g := fun s ↦ (1 - Real.exp (-1)) * Real.exp (s - 1))
    (fun s _ ↦ by
      simpa using ((hasDerivAt_id s).sub_const 1).exp.const_mul (1 - Real.exp (-1)))
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const))).continuousOn
  have hterm : -gradient exΦ (exθ0 1) = exP0 1 := by
    rw [ex_gradient_Φ]; simp [exθ0, exP0]
  have hsub : exP0 t = exP0 1 -
      (vec1 ((1 - Real.exp (-1)) * Real.exp (1 - 1)) -
        vec1 ((1 - Real.exp (-1)) * Real.exp (t - 1))) := by
    simp [exP0]
  rw [hterm, hsub, hid]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [ex_hessianLin_Z1]; rfl

theorem ex_isZerothExtremalControl :
    IsZerothExtremalControl exHyp exLoss exZ1 exU 1 exθ0 exP0 exU0 := by
  refine ⟨⟨aestronglyMeasurable_const, fun _ _ ↦ by simp [exU, exU0]⟩, ?_⟩
  filter_upwards with t v hv
  rw [ex_gradSqField_Z1, exP0, exθ0]
  simp only [vec1_apply, vec1_smul, inner_vec1_vec1, exU0, one_mul]
  have hp : 0 ≤ (1 - Real.exp (-1)) * Real.exp (t - 1) :=
    mul_nonneg (by linarith [ex_exp_neg_one_lt_half]) (Real.exp_pos _).le
  have hb : 0 ≤ Real.exp (-t) ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hv.2 hb).trans_eq (one_mul _)) hp

theorem ex_isFirstOrderState :
    IsFirstOrderState exHyp exLoss exZ1 exZ1 1 exU0 exθ0 exθ1 := by
  refine ⟨(continuous_vec1.comp ((Real.continuous_exp.comp continuous_neg).mul
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)))).continuousOn,
    fun t ht ↦ ?_⟩
  have hd : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun r ↦ Real.exp (-r) * (1 - Real.exp (-r)))
        (-(Real.exp (-s) * (1 - Real.exp (-s))) + Real.exp (-s) ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have h2 : HasDerivAt (fun r ↦ 1 - Real.exp (-r)) (Real.exp (-s)) s := by
      simpa using (hasDerivAt_const s 1).fun_sub h1
    convert h1.mul h2 using 1
    ring
  have hcont : ContinuousOn (fun s ↦ -(Real.exp (-s) * (1 - Real.exp (-s))) + Real.exp (-s) ^ 2)
      (Icc 0 t) :=
    (((Real.continuous_exp.comp continuous_neg).mul
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).neg.add
      ((Real.continuous_exp.comp continuous_neg).pow 2)).continuousOn
  have hid := intervalIntegral_eq_sub_of_hasDerivAt_vec1 ht.1 hd hcont
  have hzero : vec1 (Real.exp (-0) * (1 - Real.exp (-0))) = 0 := by simp
  rw [sub_eq_add_neg, hzero, neg_zero, add_zero] at hid
  change exθ1 t = ∫ s in (0 : ℝ)..t, _
  rw [show exθ1 t = vec1 (Real.exp (-t) * (1 - Real.exp (-t))) from rfl, hid]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [ex_hessianLin_Z1, ex_gradSqField_Z1]
  simp only [ContinuousLinearMap.id_apply, exθ1, exθ0, exU0, one_smul, vec1_apply, vec1_neg,
    vec1_add]

theorem ex_isControlledState_u0 {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    IsControlledState exHyp exLoss exZ1 exZ1 ε exθ₀ 1 exU0 (exθEps ε) := by
  let d : ℝ → ℝ := fun s ↦ 1 - ε * (1 - Real.exp (-s))
  let q : ℝ → ℝ := fun s ↦ Real.exp (-s) / d s
  have hd_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < d s := fun s hs ↦ by
    linarith [ex_denom_pos hε₀ hε hs]
  have hd_cont : ContinuousOn d (Icc 0 1) :=
    (continuous_const.sub (continuous_const.mul
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)))).continuousOn
  have hq_cont : ContinuousOn q (Icc 0 1) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.div hd_cont
      (fun s hs ↦ (hd_pos s hs).ne')
  refine ⟨continuous_vec1.comp_continuousOn hq_cont, fun t ht ↦ ?_⟩
  have hderiv : ∀ s ∈ Icc 0 t, HasDerivAt q (-q s + ε * q s ^ 2) s := fun s hs ↦ by
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have h1 : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have hd_d : HasDerivAt d (-ε * Real.exp (-s)) s := by
      have hsub : HasDerivAt (fun r ↦ 1 - Real.exp (-r)) (Real.exp (-s)) s := by
        simpa using (hasDerivAt_const s 1).fun_sub h1
      convert (hasDerivAt_const s 1).fun_sub (hsub.const_mul ε) using 1
      ring
    convert h1.div hd_d (hd_pos s hs1).ne' using 1
    dsimp only [q]
    field_simp [(hd_pos s hs1).ne']
    ring
  have hg_cont : ContinuousOn (fun s ↦ -q s + ε * q s ^ 2) (Icc 0 t) :=
    (hq_cont.mono (Icc_subset_Icc_right ht.2)).neg.add
      (((hq_cont.mono (Icc_subset_Icc_right ht.2)).pow 2).const_mul ε)
  have hid := intervalIntegral_eq_sub_of_hasDerivAt_vec1 ht.1 hderiv hg_cont
  have hq0 : vec1 (q 0) = exθ₀ := by simp [q, d, exθ₀]
  have hsub : exθEps ε t = exθ₀ + (vec1 (q t) - vec1 (q 0)) := by
    rw [hq0]; change vec1 (q t) = exθ₀ + (vec1 (q t) - exθ₀); abel
  rw [hsub, hid]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [controlledDrift_apply, ex_gradient_Z1, ex_gradSqField_Z1]
  simp only [exθEps, exU0, mul_one, vec1_apply, vec1_neg, vec1_smul, vec1_add]; rfl

theorem ex_controlledState_le_exθEps {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    {u : ℝ → ℝ} (hu : IsAdmissibleControl exU 1 u)
    {θ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hθ : IsControlledState exHyp exLoss exZ1 exZ1 ε exθ₀ 1 u θ) :
    ∀ t ∈ Icc 0 1, (θ t).ofLp 0 ≤ (exθEps ε t).ofLp 0 := by
  let θc : ℝ → ℝ := fun s ↦ (θ s).ofLp 0
  let q : ℝ → ℝ := fun s ↦ (exθEps ε s).ofLp 0
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (vec1 1)
  have hproj_apply : ∀ v : EuclideanSpace ℝ (Fin 1), proj0 v = v.ofLp 0 := fun v ↦ by
    simp [proj0, innerSL_apply_apply, PiLp.inner_apply]
  have hθc_cont : ContinuousOn θc (Icc 0 1) :=
    (proj0.continuous.comp_continuousOn hθ.1).congr fun s _ ↦ (hproj_apply (θ s)).symm
  have hq_state := ex_isControlledState_u0 hε₀ hε
  have hq_cont : ContinuousOn q (Icc 0 1) :=
    (proj0.continuous.comp_continuousOn hq_state.1).congr fun s _ ↦
      (hproj_apply (exθEps ε s)).symm
  have hθ_int_full : IntegrableOn
      (fun s ↦ controlledDrift exHyp exLoss exZ1 exZ1 ε (θ s) (u s)) (Icc 0 1) := by
    have hf0 : IntegrableOn (fun s ↦ -gradient (empiricalLoss exHyp exLoss exZ1) (θ s))
        (Icc 0 1) := by
      have heq : (fun s ↦ -gradient (empiricalLoss exHyp exLoss exZ1) (θ s)) = fun s ↦ -θ s := by
        ext s i; rw [ex_gradient_Z1]
      rw [heq]
      exact hθ.1.neg.integrableOn_Icc
    obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθc_cont
    have hB_meas : AEStronglyMeasurable
        (fun s ↦ (ε * u s) • gradSqField exHyp exLoss exZ1 (θ s)) (volume.restrict (Icc 0 1)) :=
      (hu.1.const_mul ε).smul
        (((contDiff_gradSqField exHyp exLoss exZ1 (n := 1)
          (ex_contDiff_Z1.of_le (by norm_num))).continuous.comp_continuousOn
          hθ.1).aestronglyMeasurable measurableSet_Icc)
    have hB_int : IntegrableOn
        (fun s ↦ (ε * u s) • gradSqField exHyp exLoss exZ1 (θ s)) (Icc 0 1) := by
      refine (integrableOn_const (C := ε * (max Mθ 0) ^ 2)
        (hs := measure_Icc_lt_top.ne)).mono' hB_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [ex_gradSqField_Z1, norm_smul, norm_vec1, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε₀]
      have hu_abs : |u s| ≤ 1 := abs_le.mpr (hu.2 s hs)
      have hθs : |θc s| ≤ max Mθ 0 := by
        simpa [θc, Real.norm_eq_abs] using (hMθ s hs).trans (le_max_left Mθ 0)
      rw [abs_pow]
      have hprod : |u s| * |θc s| ^ 2 ≤ 1 * (max Mθ 0) ^ 2 :=
        mul_le_mul hu_abs (pow_le_pow_left₀ (abs_nonneg _) hθs 2) (sq_nonneg _) zero_le_one
      have hmul := mul_le_mul_of_nonneg_left hprod hε₀
      simpa only [θc, mul_assoc, one_mul] using hmul
    simpa only [controlledDrift_apply] using hf0.fun_add hB_int
  have hq_int_full : IntegrableOn
      (fun s ↦ controlledDrift exHyp exLoss exZ1 exZ1 ε (exθEps ε s) (exU0 s)) (Icc 0 1) := by
    have heq : (fun s ↦ controlledDrift exHyp exLoss exZ1 exZ1 ε (exθEps ε s) (exU0 s)) =
        fun s ↦ vec1 (-q s + ε * q s ^ 2) := by
      ext s i; fin_cases i
      rw [controlledDrift_apply, ex_gradient_Z1, ex_gradSqField_Z1]
      simp [exU0, q]
    rw [heq]
    exact (continuous_vec1.comp_continuousOn
      (hq_cont.neg.add ((hq_cont.pow 2).const_mul ε))).integrableOn_Icc
  have hθc_eq : ∀ t ∈ Icc 0 1, θc t = 1 + ∫ s in (0 : ℝ)..t, (-θc s + ε * u s * θc s ^ 2) :=
    fun t ht ↦ by
      have hi : IntervalIntegrable (fun s ↦ controlledDrift exHyp exLoss exZ1 exZ1 ε (θ s) (u s))
          volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hθ_int_full.mono_set (Icc_subset_Icc_right ht.2))
      have hcomm := congrArg proj0 (hθ.2 t ht)
      rw [hproj_apply, map_add, show proj0 exθ₀ = 1 from by simp [exθ₀, hproj_apply],
        ← proj0.intervalIntegral_comp_comm hi] at hcomm
      change θc t = 1 + ∫ x in (0 : ℝ)..t,
        proj0 (controlledDrift exHyp exLoss exZ1 exZ1 ε (θ x) (u x)) at hcomm
      rw [hcomm]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hproj_apply, controlledDrift_apply, ex_gradient_Z1, ex_gradSqField_Z1]
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, vec1_apply, smul_eq_mul, θc]
  have hq_eq : ∀ t ∈ Icc 0 1, q t = 1 + ∫ s in (0 : ℝ)..t, (-q s + ε * q s ^ 2) :=
    fun t ht ↦ by
      have hi : IntervalIntegrable
          (fun s ↦ controlledDrift exHyp exLoss exZ1 exZ1 ε (exθEps ε s) (exU0 s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hq_int_full.mono_set (Icc_subset_Icc_right ht.2))
      have hcomm := congrArg proj0 (hq_state.2 t ht)
      rw [hproj_apply, map_add, show proj0 exθ₀ = 1 from by simp [exθ₀, hproj_apply],
        ← proj0.intervalIntegral_comp_comm hi] at hcomm
      change q t = 1 + ∫ x in (0 : ℝ)..t,
        proj0 (controlledDrift exHyp exLoss exZ1 exZ1 ε (exθEps ε x) (exU0 x)) at hcomm
      rw [hcomm]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hproj_apply, controlledDrift_apply, ex_gradient_Z1, ex_gradSqField_Z1]
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, vec1_apply, smul_eq_mul,
        exU0, mul_one, q]
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, hgt⟩ := hnot
  let S : Set ℝ := {t ∈ Icc 0 t₁ | θc t ≤ q t}
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, ht₁.1⟩, by
    have h0 := hθc_eq 0 (left_mem_Icc.mpr zero_le_one)
    have hq0 := hq_eq 0 (left_mem_Icc.mpr zero_le_one)
    simp only [intervalIntegral.integral_same, add_zero] at h0 hq0
    linarith⟩⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have hS_closed : IsClosed S :=
    ((hθc_cont.mono (Icc_subset_Icc_right ht₁.2)).prodMk
      (hq_cont.mono (Icc_subset_Icc_right ht₁.2))).preimage_isClosed_of_isClosed
      isClosed_Icc OrderClosedTopology.isClosed_le'
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
    have := ht₀_mem.2; rw [heq] at this; linarith
  have hgt_on : ∀ s ∈ Ioc t₀ t₁, q s < θc s := fun s hs ↦ by
    by_contra hle
    push Not at hle
    have hs_mem : s ∈ S := ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩
    exact absurd (le_csSup hS_bdd hs_mem) (not_le_of_gt hs.1)
  have ht₀_eq : θc t₀ = q t₀ := by
    let r : ℕ → ℝ := fun n ↦ t₀ + (t₁ - t₀) / ((n : ℝ) + 2)
    have hr_mem : ∀ n : ℕ, r n ∈ Ioc t₀ t₁ := fun n ↦ by
      have hpos : 0 < (t₁ - t₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₀_lt) (by positivity)
      have hle : (t₁ - t₀) / ((n : ℝ) + 2) ≤ t₁ - t₀ :=
        div_le_self (sub_pos.mpr ht₀_lt).le (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hr_01 : ∀ n : ℕ, r n ∈ Icc 0 1 := fun n ↦
      ⟨ht₀_mem.1.1.trans (hr_mem n).1.le, (hr_mem n).2.trans ht₁.2⟩
    have hr_lim : Tendsto r atTop (𝓝 t₀) := by
      have hinv : Tendsto (fun n : ℕ ↦ (t₁ - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using (tendsto_const_nhds (x := t₀)).add hinv
    have hsub_lim : Tendsto (fun n ↦ θc (r n) - q (r n)) atTop (𝓝 (θc t₀ - q t₀)) :=
      ((hθc_cont.sub hq_cont).continuousWithinAt
        ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁.2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
          (Eventually.of_forall hr_01))
    have hge : 0 ≤ θc t₀ - q t₀ :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hsub_lim
        (fun n ↦ sub_nonneg.mpr (hgt_on (r n) (hr_mem n)).le)
    linarith [ht₀_mem.2]
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθc_cont
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  let K : ℝ := ε * (max Mθ 0 + max Mq 0)
  have hθc_int_01 : IntegrableOn (fun s ↦ -θc s + ε * u s * θc s ^ 2) (Icc 0 1) := by
    have heq : (fun s ↦ -θc s + ε * u s * θc s ^ 2) =
        fun s ↦ proj0 (controlledDrift exHyp exLoss exZ1 exZ1 ε (θ s) (u s)) := by
      ext s; rw [hproj_apply, controlledDrift_apply, ex_gradient_Z1, ex_gradSqField_Z1]
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, vec1_apply, smul_eq_mul, θc]
    rw [heq]
    exact proj0.integrable_comp hθ_int_full
  have hq_int_01 : IntegrableOn (fun s ↦ -q s + ε * q s ^ 2) (Icc 0 1) := by
    have heq : (fun s ↦ -q s + ε * q s ^ 2) =
        fun s ↦ proj0 (controlledDrift exHyp exLoss exZ1 exZ1 ε (exθEps ε s) (exU0 s)) := by
      ext s; rw [hproj_apply, controlledDrift_apply, ex_gradient_Z1, ex_gradSqField_Z1]
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, vec1_apply, smul_eq_mul,
        exU0, mul_one, q]
    rw [heq]
    exact proj0.integrable_comp hq_int_full
  have hgronwall : ∀ t ∈ Icc t₀ t₁, θc t - q t ≤ 0 + ∫ s in t₀..t, K * (θc s - q s) := by
    intro t ht
    have ht1 : t ∈ Icc 0 1 := ⟨ht₀_mem.1.1.trans ht.1, ht.2.trans ht₁.2⟩
    have ht0_1 : t₀ ∈ Icc 0 1 := ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁.2⟩
    have hθ_int_t0t : IntervalIntegrable (fun s ↦ -θc s + ε * u s * θc s ^ 2) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hθc_int_01.mono_set (Icc_subset_Icc ht₀_mem.1.1 (ht.2.trans ht₁.2)))
    have hq_int_t0t : IntervalIntegrable (fun s ↦ -q s + ε * q s ^ 2) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hq_int_01.mono_set (Icc_subset_Icc ht₀_mem.1.1 (ht.2.trans ht₁.2)))
    have hθ_int_0t0 : IntervalIntegrable (fun s ↦ -θc s + ε * u s * θc s ^ 2) volume 0 t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_mem.1.1).mpr
        (hθc_int_01.mono_set (Icc_subset_Icc_right ht0_1.2))
    have hθ_int_0t : IntervalIntegrable (fun s ↦ -θc s + ε * u s * θc s ^ 2) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht1.1).mpr
        (hθc_int_01.mono_set (Icc_subset_Icc_right ht1.2))
    have hq_int_0t0 : IntervalIntegrable (fun s ↦ -q s + ε * q s ^ 2) volume 0 t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_mem.1.1).mpr
        (hq_int_01.mono_set (Icc_subset_Icc_right ht0_1.2))
    have hq_int_0t : IntervalIntegrable (fun s ↦ -q s + ε * q s ^ 2) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht1.1).mpr
        (hq_int_01.mono_set (Icc_subset_Icc_right ht1.2))
    have hdiff_eq : θc t - q t = (θc t₀ - q t₀) +
        ∫ s in t₀..t, ((-θc s + ε * u s * θc s ^ 2) - (-q s + ε * q s ^ 2)) := by
      rw [hθc_eq t ht1, hθc_eq t₀ ht0_1, hq_eq t ht1, hq_eq t₀ ht0_1,
        intervalIntegral.integral_sub hθ_int_t0t hq_int_t0t,
        ← intervalIntegral.integral_interval_sub_left hθ_int_0t hθ_int_0t0,
        ← intervalIntegral.integral_interval_sub_left hq_int_0t hq_int_0t0]
      ring
    rw [hdiff_eq]
    refine add_le_add (sub_nonpos.mpr ht₀_mem.2) (intervalIntegral.integral_mono_ae_restrict ht.1
      (hθ_int_t0t.sub hq_int_t0t)
      ((((hθc_cont.mono (Icc_subset_Icc ht₀_mem.1.1 (ht.2.trans ht₁.2))).sub
        (hq_cont.mono (Icc_subset_Icc ht₀_mem.1.1 (ht.2.trans ht₁.2)))).const_mul K
        ).intervalIntegrable_of_Icc ht.1)
      ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs01 : s ∈ Icc 0 1 := ⟨ht₀_mem.1.1.trans hs.1, (hs.2.trans ht.2).trans ht₁.2⟩
    have hnonneg_diff : 0 ≤ θc s - q s := by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · linarith
      · exact sub_nonneg.mpr (hgt_on s ⟨hlt, hs.2.trans ht.2⟩).le
    have hu_le : u s ≤ 1 := (hu.2 s hs01).2
    have hsum_le : θc s + q s ≤ max Mθ 0 + max Mq 0 := by
      have h1 : θc s ≤ max Mθ 0 :=
        ((le_abs_self (θc s)).trans (by simpa [Real.norm_eq_abs] using hMθ s hs01)).trans
          (le_max_left _ _)
      have h2 : q s ≤ max Mq 0 :=
        ((le_abs_self (q s)).trans (by simpa [Real.norm_eq_abs] using hMq s hs01)).trans
          (le_max_left _ _)
      linarith
    have hid : (-θc s + ε * u s * θc s ^ 2) - (-q s + ε * q s ^ 2) =
        -(θc s - q s) + ε * (u s - 1) * θc s ^ 2 + ε * (θc s + q s) * (θc s - q s) := by ring
    rw [hid]
    have h_u_term : ε * (u s - 1) * θc s ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε₀ (by linarith))
        (sq_nonneg _)
    have h_lip_term : ε * (θc s + q s) * (θc s - q s) ≤ K * (θc s - q s) := by
      dsimp only [K]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hε₀) hnonneg_diff
    linarith
  have hle_t1 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    ((hθc_cont.mono (Icc_subset_Icc ht₀_mem.1.1 ht₁.2)).sub
      (hq_cont.mono (Icc_subset_Icc ht₀_mem.1.1 ht₁.2)))
    (integrableOn_const (C := K) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ mul_nonneg hε₀ (by positivity))
    hgronwall t₁ (right_mem_Icc.mpr ht₀_lt.le)
  simp only [zero_mul] at hle_t1
  have hle' : θc t₁ - q t₁ ≤ 0 := hle_t1
  linarith

theorem ex_isOptimalControl {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    IsOptimalControl exHyp exLoss exZ1 exZ1 exΦ exU 1 2 ε exθ₀ exU0 (exθEps ε) := by
  refine ⟨⟨aestronglyMeasurable_const, fun _ _ ↦ by simp [exU, exU0]⟩,
    ex_isControlledState_u0 hε₀ hε,
    fun t ht ↦ ex_thetaEps_mem_ball hε₀ hε ht,
    fun u θ hu hθ _ ↦ ?_⟩
  rw [costFunctional_apply, costFunctional_apply, ex_empiricalLoss_Z2, ex_empiricalLoss_Z2]
  have hle := ex_controlledState_le_exθEps hε₀ hε hu hθ 1 (right_mem_Icc.mpr zero_le_one)
  have hq1 := ex_thetaEps_one_lt_one hε₀ hε
  have hsq : (1 - (exθEps ε 1).ofLp 0) ^ 2 ≤ (1 - (θ 1).ofLp 0) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hsq' : ((exθEps ε 1).ofLp 0 - 1) ^ 2 ≤ ((θ 1).ofLp 0 - 1) ^ 2 := by linarith
  linarith

theorem ex_costate_eq14 {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ContinuousOn (exPEps ε) (Icc 0 1) ∧
    exPEps ε 1 = -gradient exΦ (exθEps ε 1) ∧
    (∀ t ∈ Icc 0 1, exPEps ε t = exPEps ε 1 - ∫ s in t..1,
      (hessianLin (empiricalLoss exHyp exLoss exZ1) (exθEps ε s) (exPEps ε s) -
        (ε * exU0 s) •
          (fderiv ℝ (gradSqField exHyp exLoss exZ1) (exθEps ε s)).adjoint (exPEps ε s))) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 1), ∀ v ∈ exU,
      hamiltonian exHyp exLoss exZ1 exZ1 ε (exθEps ε t) (exPEps ε t) v ≤
        hamiltonian exHyp exLoss exZ1 exZ1 ε (exθEps ε t) (exPEps ε t) (exU0 t)) := by
  let d : ℝ → ℝ := fun s ↦ 1 - ε * (1 - Real.exp (-s))
  let c : ℝ := (1 - (exθEps ε 1).ofLp 0) / (d 1) ^ 2
  let f : ℝ → ℝ := fun s ↦ c * (Real.exp (s - 1) * (d s) ^ 2)
  have hd_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < d s := fun s hs ↦ by
    linarith [ex_denom_pos hε₀ hε hs]
  have hd1_ne : d 1 ≠ 0 := (hd_pos 1 (right_mem_Icc.mpr zero_le_one)).ne'
  have hf_eq : ∀ s : ℝ, (exPEps ε s).ofLp 0 = f s := fun s ↦ by
    simp only [exPEps, vec1_apply, f, c, d]
    rw [div_pow]
    ring
  have hf_cont : Continuous f :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      ((continuous_const.sub (continuous_const.mul
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg)))).pow 2))
  refine ⟨(continuous_vec1.comp hf_cont).continuousOn.congr (fun s _ ↦ by
    simpa only [Function.comp_apply, ← hf_eq s] using eq_vec1_ofLp (exPEps ε s)), ?_, ?_, ?_⟩
  · have hd1' : 1 - ε * (1 - Real.exp (-1)) ≠ 0 :=
      (hd_pos 1 (right_mem_Icc.mpr zero_le_one)).ne'
    rw [ex_gradient_Φ, exPEps]
    ext i; fin_cases i
    simp only [Fin.zero_eta, vec1_apply, sub_self, Real.exp_zero, mul_one, div_self hd1',
      one_pow, PiLp.neg_apply, PiLp.sub_apply, exθEps]
    ring
  · intro t ht
    let g : ℝ → ℝ := fun s ↦ (1 - 2 * ε * (exθEps ε s).ofLp 0) * f s
    have hd_deriv : ∀ s ∈ Icc t 1, HasDerivAt f (g s) s := fun s hs ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
      have hexp1 : HasDerivAt (fun r ↦ Real.exp (r - 1)) (Real.exp (s - 1)) s := by
        simpa using ((hasDerivAt_id s).sub_const 1).exp
      have hexp2 : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      have hd_d : HasDerivAt d (-ε * Real.exp (-s)) s := by
        have hsub : HasDerivAt (fun r ↦ 1 - Real.exp (-r)) (Real.exp (-s)) s := by
          simpa using (hasDerivAt_const s 1).fun_sub hexp2
        convert (hasDerivAt_const s 1).fun_sub (hsub.const_mul ε) using 1; ring
      have hd_prod : HasDerivAt (fun r ↦ c * (Real.exp (r - 1) * (d r) ^ 2))
          (c * (Real.exp (s - 1) * (d s) ^ 2 +
            Real.exp (s - 1) * (2 * d s * (-ε * Real.exp (-s))))) s := by
        have hp := hd_d.fun_pow 2
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc] using
          (hexp1.fun_mul hp).const_mul c
      convert hd_prod using 1
      have hds : d s ≠ 0 := (hd_pos s hs01).ne'
      have hdiv : Real.exp (-s) / d s * (d s) ^ 2 = Real.exp (-s) * d s := by
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ hds]
      dsimp only [g, f]
      calc (1 - 2 * ε * (exθEps ε s).ofLp 0) * (c * (Real.exp (s - 1) * (d s) ^ 2))
          = c * Real.exp (s - 1) *
              ((d s) ^ 2 - 2 * ε * ((Real.exp (-s) / d s) * (d s) ^ 2)) := by
              dsimp only [exθEps, vec1_apply, d]; ring
        _ = c * Real.exp (s - 1) * ((d s) ^ 2 - 2 * ε * (Real.exp (-s) * d s)) := by rw [hdiv]
        _ = c * (Real.exp (s - 1) * (d s) ^ 2 +
              Real.exp (s - 1) * (2 * d s * (-ε * Real.exp (-s)))) := by ring
    have hg_cont : ContinuousOn g (Icc t 1) := by
      have hd_cont : Continuous d :=
        continuous_const.sub (continuous_const.mul
          (continuous_const.sub (Real.continuous_exp.comp continuous_neg)))
      have hq_cont : ContinuousOn (fun s ↦ (exθEps ε s).ofLp 0) (Icc 0 1) :=
        (Real.continuous_exp.comp continuous_neg).continuousOn.div hd_cont.continuousOn
          (fun s hs ↦ (hd_pos s hs).ne')
      exact ((continuousOn_const.sub
        ((hq_cont.mono (Icc_subset_Icc_left ht.1)).const_mul (2 * ε))).mul hf_cont.continuousOn)
    have hid := intervalIntegral_eq_sub_of_hasDerivAt_vec1 ht.2 hd_deriv hg_cont
    have hsub : exPEps ε t = exPEps ε 1 - (vec1 (f 1) - vec1 (f t)) := by
      rw [← hf_eq 1, ← hf_eq t, ← eq_vec1_ofLp, ← eq_vec1_ofLp]; abel
    rw [hsub, hid]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [ex_hessianLin_Z1, ex_fderiv_gradSqField_Z1_adjoint]
    simp only [ContinuousLinearMap.id_apply, exU0, mul_one]
    ext i; fin_cases i
    simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec1_apply, g,
      ← hf_eq s]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht v hv
    simp only [hamiltonian_apply, controlledDrift_apply, ex_gradient_Z1, ex_gradSqField_Z1,
      inner_add_right, inner_smul_right, add_le_add_iff_left]
    have hp_pos : 0 < (exPEps ε t).ofLp 0 := by
      rw [hf_eq t]
      have hq1 := ex_thetaEps_one_lt_one hε₀ hε
      have hd_p := hd_pos t ht
      exact mul_pos (div_pos (by linarith) (pow_pos (hd_pos 1 (right_mem_Icc.mpr zero_le_one)) 2))
        (mul_pos (Real.exp_pos _) (pow_pos hd_p 2))
    have hB_pos : 0 < (exθEps ε t).ofLp 0 ^ 2 :=
      pow_pos (ex_thetaEps_lt_one hε₀ hε ht).1 2
    have hinner : inner ℝ (exPEps ε t) (vec1 ((exθEps ε t).ofLp 0 ^ 2)) =
        (exPEps ε t).ofLp 0 * (exθEps ε t).ofLp 0 ^ 2 := by
      rw [eq_vec1_ofLp (exPEps ε t), inner_vec1_vec1]; simp
    rw [hinner]
    have hv_le : v ≤ 1 := hv.2
    have hprod : 0 ≤ ε * ((exPEps ε t).ofLp 0 * (exθEps ε t).ofLp 0 ^ 2) :=
      mul_nonneg hε₀ (mul_pos hp_pos hB_pos).le
    simp only [exU0]
    nlinarith

theorem ex_asymptotic_expansions :
    ∃ C ≥ 0, ∀ ε ∈ Ioo 0 (1 / 4 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖exθEps ε t - (exθ0 t + ε • exθ1 t)‖ ≤ C * ε ^ 2 ∧
      ‖exPEps ε t - (exP0 t + ε • exP1 t)‖ ≤ C * ε ^ 2 ∧
      |exU0 t - (exU0 t + ε * 0)| ≤ C * ε ^ 2 := by
  refine ⟨150, by norm_num, fun ε hε t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · have ha_bd : 0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ 1 :=
      ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith [ht.1] : -t ≤ 0)],
       by linarith [Real.exp_pos (-t)]⟩
    have hd_lb : 3 / 4 ≤ 1 - ε * (1 - Real.exp (-t)) := by nlinarith [hε.1, hε.2]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    rw [exθEps, exθ0, exθ1, vec1_smul, vec1_add, vec1_sub, norm_vec1]
    have hid : Real.exp (-t) / (1 - ε * (1 - Real.exp (-t))) -
        (Real.exp (-t) + ε * (Real.exp (-t) * (1 - Real.exp (-t)))) =
        Real.exp (-t) * (1 - Real.exp (-t)) ^ 2 * ε ^ 2 / (1 - ε * (1 - Real.exp (-t))) := by
      field_simp [(by linarith : 1 - ε * (1 - Real.exp (-t)) ≠ 0)]
      ring
    have hnum_nn : 0 ≤ Real.exp (-t) * (1 - Real.exp (-t)) ^ 2 * ε ^ 2 := by positivity
    rw [hid, abs_div, abs_of_nonneg hnum_nn,
      abs_of_pos (by linarith : 0 < 1 - ε * (1 - Real.exp (-t))), div_le_iff₀ (by linarith)]
    have ha_sq : (1 - Real.exp (-t)) ^ 2 ≤ 1 := by nlinarith
    have hnum_le : Real.exp (-t) * (1 - Real.exp (-t)) ^ 2 * ε ^ 2 ≤ 1 * ε ^ 2 := by
      have h1 : Real.exp (-t) * (1 - Real.exp (-t)) ^ 2 ≤ 1 * 1 :=
        mul_le_mul hexp_le ha_sq (sq_nonneg _) zero_le_one
      exact mul_le_mul_of_nonneg_right (h1.trans_eq (one_mul 1)) (sq_nonneg ε)
    nlinarith [sq_nonneg ε]
  · let a : ℝ := 1 - Real.exp (-t)
    let b : ℝ := 1 - Real.exp (-1)
    have ha : 0 ≤ a ∧ a ≤ 1 :=
      ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith [ht.1] : -t ≤ 0)],
       by linarith [Real.exp_pos (-t)]⟩
    have hb : 0 ≤ b ∧ b ≤ 1 :=
      ⟨by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)],
       by linarith [Real.exp_pos (-1)]⟩
    have hdb : 3 / 4 ≤ 1 - ε * b := by nlinarith [hε.1, hε.2]
    have hd1 : 1 - ε * b ≠ 0 := by linarith
    have he_t1 : Real.exp (t - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.2])
    have he_t1_pos : 0 ≤ Real.exp (t - 1) := (Real.exp_pos _).le
    rw [exPEps, exP0, exP1, vec1_smul, vec1_add, vec1_sub, norm_vec1]
    have hre1 : Real.exp (-1) = 1 - b := by dsimp only [b]; ring
    have h1_eps1 : 1 - (exθEps ε 1).ofLp 0 = b * (1 - ε) / (1 - ε * b) := by
      rw [exθEps, vec1_apply, eq_div_iff hd1]
      change (1 - Real.exp (-1) / (1 - ε * b)) * (1 - ε * b) = b * (1 - ε)
      rw [sub_mul, div_mul_cancel₀ _ hd1, hre1]
      ring
    have hid2 : (1 - (exθEps ε 1).ofLp 0) * Real.exp (t - 1) *
        ((1 - ε * a) / (1 - ε * b)) ^ 2 -
        ((1 - Real.exp (-1)) * Real.exp (t - 1) +
          ε * ((2 * b - 3 * b * Real.exp (-1) - 2 * a * (1 - Real.exp (-1))) *
            Real.exp (t - 1))) =
        b * Real.exp (t - 1) * ε ^ 2 *
          ((a ^ 2 + 2 * a - 3 * b ^ 2 + 3 * b * (-1 + 3 * b - 2 * a)) +
            ε * (-a ^ 2 + b ^ 3 - 3 * b ^ 2 * (-1 + 3 * b - 2 * a)) +
            ε ^ 2 * (b ^ 3 * (-1 + 3 * b - 2 * a))) /
          (1 - ε * b) ^ 3 := by
      rw [h1_eps1, hre1, eq_div_iff (pow_ne_zero 3 hd1), sub_mul, div_pow]
      have hterm1 : (b * (1 - ε) / (1 - ε * b)) * Real.exp (t - 1) *
          ((1 - ε * a) ^ 2 / (1 - ε * b) ^ 2) * (1 - ε * b) ^ 3 =
          b * Real.exp (t - 1) * (1 - ε) * (1 - ε * a) ^ 2 := by
        calc (b * (1 - ε) / (1 - ε * b)) * Real.exp (t - 1) *
              ((1 - ε * a) ^ 2 / (1 - ε * b) ^ 2) * (1 - ε * b) ^ 3
            = (b * (1 - ε) / (1 - ε * b) * (1 - ε * b)) * Real.exp (t - 1) *
                ((1 - ε * a) ^ 2 / (1 - ε * b) ^ 2 * (1 - ε * b) ^ 2) := by ring
          _ = b * (1 - ε) * Real.exp (t - 1) * (1 - ε * a) ^ 2 := by
                rw [div_mul_cancel₀ _ hd1, div_mul_cancel₀ _ (pow_ne_zero 2 hd1)]
          _ = b * Real.exp (t - 1) * (1 - ε) * (1 - ε * a) ^ 2 := by ring
      rw [hterm1]
      ring
    change |((1 - (exθEps ε 1).ofLp 0) * Real.exp (t - 1) * ((1 - ε * a) / (1 - ε * b)) ^ 2) -
        ((1 - Real.exp (-1)) * Real.exp (t - 1) +
          ε * ((2 * b - 3 * b * Real.exp (-1) - 2 * a * (1 - Real.exp (-1))) *
            Real.exp (t - 1)))| ≤ 150 * ε ^ 2
    rw [hid2, abs_div, abs_of_pos (pow_pos (by linarith : 0 < 1 - ε * b) 3),
      div_le_iff₀ (pow_pos (by linarith : 0 < 1 - ε * b) 3)]
    have hlin_abs : |-1 + 3 * b - 2 * a| ≤ 5 := by
      rw [abs_le]; constructor <;> linarith
    have hpoly_abs : |(a ^ 2 + 2 * a - 3 * b ^ 2 + 3 * b * (-1 + 3 * b - 2 * a)) +
        ε * (-a ^ 2 + b ^ 3 - 3 * b ^ 2 * (-1 + 3 * b - 2 * a)) +
        ε ^ 2 * (b ^ 3 * (-1 + 3 * b - 2 * a))| ≤ 30 := by
      have ha2 : a ^ 2 ≤ 1 := by nlinarith
      have hb2 : b ^ 2 ≤ 1 := by nlinarith
      have hb3 : b ^ 3 ≤ 1 := by nlinarith
      have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith [hε.1, hε.2]
      have h1 : |a ^ 2 + 2 * a - 3 * b ^ 2 + 3 * b * (-1 + 3 * b - 2 * a)| ≤ 21 := by
        rw [abs_le]; constructor <;> nlinarith
      have h2 : |ε * (-a ^ 2 + b ^ 3 - 3 * b ^ 2 * (-1 + 3 * b - 2 * a))| ≤ 5 := by
        rw [abs_mul, abs_of_pos hε.1]
        have h2' : |-a ^ 2 + b ^ 3 - 3 * b ^ 2 * (-1 + 3 * b - 2 * a)| ≤ 20 := by
          rw [abs_le]; constructor <;> nlinarith
        nlinarith [hε.1, hε.2]
      have h3 : |ε ^ 2 * (b ^ 3 * (-1 + 3 * b - 2 * a))| ≤ 4 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
        have h3' : |b ^ 3 * (-1 + 3 * b - 2 * a)| ≤ 5 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hb.1 3)]
          exact (mul_le_mul hb3 hlin_abs (abs_nonneg _) (by positivity)).trans_eq (one_mul 5)
        have hle4 : ε ^ 2 * |b ^ 3 * (-1 + 3 * b - 2 * a)| ≤ (1 / 16 : ℝ) * 5 :=
          mul_le_mul hε2 h3' (abs_nonneg _) (by norm_num)
        linarith
      have htri : |a ^ 2 + 2 * a - 3 * b ^ 2 + 3 * b * (-1 + 3 * b - 2 * a) +
          ε * (-a ^ 2 + b ^ 3 - 3 * b ^ 2 * (-1 + 3 * b - 2 * a)) +
          ε ^ 2 * (b ^ 3 * (-1 + 3 * b - 2 * a))| ≤
          |a ^ 2 + 2 * a - 3 * b ^ 2 + 3 * b * (-1 + 3 * b - 2 * a)| +
            |ε * (-a ^ 2 + b ^ 3 - 3 * b ^ 2 * (-1 + 3 * b - 2 * a))| +
            |ε ^ 2 * (b ^ 3 * (-1 + 3 * b - 2 * a))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hmul_bd : |b * Real.exp (t - 1) * ε ^ 2 *
        ((a ^ 2 + 2 * a - 3 * b ^ 2 + 3 * b * (-1 + 3 * b - 2 * a)) +
          ε * (-a ^ 2 + b ^ 3 - 3 * b ^ 2 * (-1 + 3 * b - 2 * a)) +
          ε ^ 2 * (b ^ 3 * (-1 + 3 * b - 2 * a)))| ≤ 30 * ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg he_t1_pos,
        abs_of_nonneg (sq_nonneg ε)]
      have hbe : b * Real.exp (t - 1) ≤ 1 := (mul_le_of_le_one_right hb.1 he_t1).trans hb.2
      have hbe2 : b * Real.exp (t - 1) * ε ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
      exact (mul_le_mul hbe2 hpoly_abs (abs_nonneg _) (sq_nonneg ε)).trans_eq (by ring)
    have hdenom3 : 27 / 64 ≤ (1 - ε * b) ^ 3 := pow_le_pow_left₀ (by norm_num) hdb 3 |>.trans_eq'
      (by norm_num)
    have hrhs : 30 * ε ^ 2 ≤ 150 * ε ^ 2 * (1 - ε * b) ^ 3 := by
      have h1 : (30 : ℝ) ≤ 150 * (1 - ε * b) ^ 3 := by linarith
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)).trans_eq (by ring)
    exact hmul_bd.trans hrhs
  · simp only [mul_zero, add_zero, sub_self, abs_zero]
    positivity

/-- **Counterexample to literal `Eq2.4` / Algorithm Step 1 / Appendix A (L364):**
On the 1D optimal control problem `(exHyp, exLoss, exZ1, exΦ, exU, 1, exθ₀)`:
1. `(exU0, exθEps, exPEps)` satisfies `(Eq1.3)–(Eq1.5)` and `(Eq2.1)` around `(exθ0, exP0, exU0)`.
2. `exP0` satisfies the repaired backward costate equation `IsZerothCostate`.
3. Every $t \in [0, 1]$ violates literal `Eq2.4` ($\dot{p}^0(t) = \nabla^2 J_0(\theta^0(t)) = 1$):
   `deriv (fun s ↦ (exP0 s).ofLp 0) t <
     hessianMatrix (empiricalLoss exHyp exLoss exZ1) (exθ0 t) 0 0`.
4. Solving the literal `Eq2.4` equation gives `exPLit` (`exPLit'(t) = 1`,
   `exPLit 1 = -gradient exΦ (exθ0 1)`), which flips sign at $t = 0$: `(exPLit 0).ofLp 0 < 0`
   whereas `(exP0 0).ofLp 0 > 0`.
   Thus maximizing $\langle p_{\mathrm{lit}}(0), v B(\theta^0(0)) \rangle$ selects `v = -1` instead
   of the true optimal control `exU0 ≡ 1`, strictly worsening the validation cost. -/
theorem literal_eq24_false_for_zerothCostate :
    IsUnperturbedState exHyp exLoss exZ1 exθ₀ 1 exθ0 ∧
    IsZerothCostate exHyp exLoss exZ1 exΦ 1 exθ0 exP0 ∧
    IsZerothExtremalControl exHyp exLoss exZ1 exU 1 exθ0 exP0 exU0 ∧
    (∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      IsOptimalControl exHyp exLoss exZ1 exZ1 exΦ exU 1 2 ε exθ₀ exU0 (exθEps ε)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      deriv (fun s ↦ (exP0 s).ofLp 0) t <
        hessianMatrix (empiricalLoss exHyp exLoss exZ1) (exθ0 t) 0 0) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ (exPLit s).ofLp 0)
      (hessianMatrix (empiricalLoss exHyp exLoss exZ1) (exθ0 t) 0 0) t) ∧
    exPLit 1 = -gradient exΦ (exθ0 1) ∧
    (exPLit 0).ofLp 0 < 0 ∧ 0 < (exP0 0).ofLp 0 ∧
    (∀ v ∈ exU,
      inner ℝ (exPLit 0) (v • gradSqField exHyp exLoss exZ1 (exθ0 0)) ≤
        inner ℝ (exPLit 0) ((-1 : ℝ) • gradSqField exHyp exLoss exZ1 (exθ0 0))) ∧
    (∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
      let θ_neg : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ vec1 (Real.exp (-t) / (1 + ε * (1 - Real.exp (-t))))
      IsAdmissibleControl exU 1 (fun _ ↦ (-1 : ℝ)) ∧
      IsControlledState exHyp exLoss exZ1 exZ1 ε exθ₀ 1 (fun _ ↦ (-1 : ℝ)) θ_neg ∧
      costFunctional exΦ 1 (exθEps ε) < costFunctional exΦ 1 θ_neg) := by
  refine ⟨ex_isUnperturbedState, ex_isZerothCostate, ex_isZerothExtremalControl,
    fun ε hε ↦ ex_isOptimalControl hε.1.le hε.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hd : HasDerivAt (fun s ↦ (exP0 s).ofLp 0)
        ((1 - Real.exp (-1)) * Real.exp (t - 1)) t := by
      change HasDerivAt (fun s ↦ (1 - Real.exp (-1)) * Real.exp (s - 1)) _ t
      simpa using ((hasDerivAt_id t).sub_const 1).exp.const_mul (1 - Real.exp (-1))
    rw [hd.deriv, ex_hessianMatrix_Z1]
    have h1 : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
    have h2 : Real.exp (t - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.2])
    nlinarith [Real.exp_pos (t - 1), Real.exp_pos (-1)]
  · intro t
    rw [ex_hessianMatrix_Z1]
    change HasDerivAt (fun s ↦ s - Real.exp (-1)) 1 t
    simpa using (hasDerivAt_id t).sub_const (Real.exp (-1))
  · rw [ex_gradient_Φ, exPLit, exθ0]
    ext i; fin_cases i; simp only [vec1_apply, PiLp.neg_apply, PiLp.sub_apply]; ring
  · simp [exPLit, Real.exp_pos]
  · simp only [exP0, vec1_apply]
    exact mul_pos (by linarith [ex_exp_neg_one_lt_half]) (Real.exp_pos _)
  · intro v hv
    rw [ex_gradSqField_Z1, exPLit, exθ0]
    simp only [vec1_apply, zero_sub, vec1_smul, inner_vec1_vec1, neg_zero, Real.exp_zero, one_pow,
      mul_one]
    nlinarith [hv.1, Real.exp_pos (-1)]
  · intro ε hε θ_neg
    refine ⟨⟨aestronglyMeasurable_const, fun _ _ ↦ by simp [exU]⟩, ?_, ?_⟩
    · let d_neg : ℝ → ℝ := fun s ↦ 1 + ε * (1 - Real.exp (-s))
      let q_neg : ℝ → ℝ := fun s ↦ Real.exp (-s) / d_neg s
      have hd_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < d_neg s := fun s hs ↦ by
        have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
        nlinarith [hε.1]
      have hd_cont : ContinuousOn d_neg (Icc 0 1) :=
        (continuous_const.add (continuous_const.mul
          (continuous_const.sub (Real.continuous_exp.comp continuous_neg)))).continuousOn
      have hq_cont : ContinuousOn q_neg (Icc 0 1) :=
        (Real.continuous_exp.comp continuous_neg).continuousOn.div hd_cont
          (fun s hs ↦ (hd_pos s hs).ne')
      refine ⟨continuous_vec1.comp_continuousOn hq_cont, fun t ht ↦ ?_⟩
      have hderiv : ∀ s ∈ Icc 0 t, HasDerivAt q_neg (-q_neg s - ε * q_neg s ^ 2) s := fun s hs ↦ by
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have h1 : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_id s).neg.exp
        have hd_d : HasDerivAt d_neg (ε * Real.exp (-s)) s := by
          have hsub : HasDerivAt (fun r ↦ 1 - Real.exp (-r)) (Real.exp (-s)) s := by
            simpa using (hasDerivAt_const s 1).fun_sub h1
          simpa only [zero_add] using (hasDerivAt_const s 1).fun_add (hsub.const_mul ε)
        convert h1.div hd_d (hd_pos s hs1).ne' using 1
        dsimp only [q_neg]
        field_simp [(hd_pos s hs1).ne']
      have hg_cont : ContinuousOn (fun s ↦ -q_neg s - ε * q_neg s ^ 2) (Icc 0 t) :=
        (hq_cont.mono (Icc_subset_Icc_right ht.2)).neg.sub
          (((hq_cont.mono (Icc_subset_Icc_right ht.2)).pow 2).const_mul ε)
      have hid := intervalIntegral_eq_sub_of_hasDerivAt_vec1 ht.1 hderiv hg_cont
      have hq0 : vec1 (q_neg 0) = exθ₀ := by simp [q_neg, d_neg, exθ₀]
      have hsub : θ_neg t = exθ₀ + (vec1 (q_neg t) - vec1 (q_neg 0)) := by
        rw [hq0]; change vec1 (q_neg t) = exθ₀ + (vec1 (q_neg t) - exθ₀); abel
      rw [hsub, hid]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [controlledDrift_apply, ex_gradient_Z1, ex_gradSqField_Z1]
      ext i; fin_cases i
      simp only [Fin.zero_eta, vec1_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul, q_neg, θ_neg]
      ring
    · rw [costFunctional_apply, costFunctional_apply, ex_empiricalLoss_Z2, ex_empiricalLoss_Z2]
      simp only [exθEps, θ_neg, vec1_apply]
      have he1_pos : 0 < Real.exp (-1) := Real.exp_pos _
      have he1_half : Real.exp (-1) < 1 / 2 := ex_exp_neg_one_lt_half
      have hb_pos : 0 < 1 - Real.exp (-1) := by linarith
      have hd_minus : 1 / 2 < 1 - ε * (1 - Real.exp (-1)) :=
        ex_denom_pos hε.1.le (by linarith [hε.2]) (right_mem_Icc.mpr zero_le_one)
      have hd_plus : 1 < 1 + ε * (1 - Real.exp (-1)) := by nlinarith [hε.1]
      have hlt_vals : Real.exp (-1) / (1 + ε * (1 - Real.exp (-1))) <
          Real.exp (-1) / (1 - ε * (1 - Real.exp (-1))) :=
        div_lt_div_of_pos_left he1_pos (by linarith) (by nlinarith [hε.1])
      have hupper : Real.exp (-1) / (1 - ε * (1 - Real.exp (-1))) < 1 := by
        rw [div_lt_one (by linarith)]; nlinarith [hε.2]
      have hsq : (1 - Real.exp (-1) / (1 - ε * (1 - Real.exp (-1)))) ^ 2 <
          (1 - Real.exp (-1) / (1 + ε * (1 - Real.exp (-1)))) ^ 2 := by
        nlinarith
      nlinarith

/-- **Counterexample to exact equality in literal `Eq2.8` and `Eq2.9`:**
On the 1D optimal control problem `(exHyp, exLoss, exZ1, exZ2, exU, 1, exθ₀)`, where `(exU0,
exθEps ε)` is optimal (`ex_isOptimalControl`) for all $\epsilon \in (0, 1/2)$, strict inequality
holds for both training loss improvement (`Eq2.8`) and validation loss improvement (`Eq2.9`) at
every $\epsilon \in (0, 1/2)$, showing the omitted $+\,\mathcal{O}(\epsilon^2)$ error term is
genuinely nonzero. -/
theorem literal_eq28_eq29_false_exact_equality {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    IsOptimalControl exHyp exLoss exZ1 exZ1 exΦ exU 1 2 ε exθ₀ exU0 (exθEps ε) ∧
    firstOrderLossImprovement exHyp exLoss exZ1 exθ0 exθ1 1 ε <
      empiricalLoss exHyp exLoss exZ1 (exθEps ε 1) -
        empiricalLoss exHyp exLoss exZ1 (exθ0 1) ∧
    empiricalLoss exHyp exLoss exZ2 (exθEps ε 1) -
      empiricalLoss exHyp exLoss exZ2 (exθ0 1) <
      firstOrderLossImprovement exHyp exLoss exZ2 exθ0 exθ1 1 ε := by
  refine ⟨ex_isOptimalControl hε₀.le hε, ?_, ?_⟩
  · rw [firstOrderLossImprovement_eq_empiricalLoss_sub, ex_empiricalLoss_Z1, ex_empiricalLoss_Z1,
      ex_empiricalLoss_Z1]
    simp only [exθ0, exθ1, exθEps, vec1_smul, vec1_add, vec1_apply]
    have he_pos : 0 < Real.exp (-1) := Real.exp_pos _
    have he_lt : Real.exp (-1) < 1 / 2 := ex_exp_neg_one_lt_half
    have hd_pos : 1 / 2 < 1 - ε * (1 - Real.exp (-1)) :=
      ex_denom_pos hε₀.le hε (right_mem_Icc.mpr zero_le_one)
    have hdiff : Real.exp (-1) / (1 - ε * (1 - Real.exp (-1))) -
        (Real.exp (-1) + ε * (Real.exp (-1) * (1 - Real.exp (-1)))) =
        Real.exp (-1) * ε ^ 2 * (1 - Real.exp (-1)) ^ 2 / (1 - ε * (1 - Real.exp (-1))) := by
      field_simp [(by linarith : 1 - ε * (1 - Real.exp (-1)) ≠ 0)]; ring
    have hlt_pt : Real.exp (-1) + ε * (Real.exp (-1) * (1 - Real.exp (-1))) <
        Real.exp (-1) / (1 - ε * (1 - Real.exp (-1))) := by
      rw [← sub_pos, hdiff]
      exact div_pos (mul_pos (mul_pos he_pos (sq_pos_of_pos hε₀))
        (sq_pos_of_pos (by linarith))) (by linarith)
    have hnn : 0 < Real.exp (-1) + ε * (Real.exp (-1) * (1 - Real.exp (-1))) := by
      have h1 : 0 < 1 - Real.exp (-1) := by linarith
      positivity
    nlinarith
  · rw [firstOrderLossImprovement_eq_empiricalLoss_sub]
    change exΦ (exθEps ε 1) - exΦ (exθ0 1) < exΦ (exθ0 1 + ε • exθ1 1) - exΦ (exθ0 1)
    rw [ex_empiricalLoss_Z2, ex_empiricalLoss_Z2, ex_empiricalLoss_Z2]
    simp only [exθ0, exθ1, exθEps, vec1_smul, vec1_add, vec1_apply]
    have he_pos : 0 < Real.exp (-1) := Real.exp_pos _
    have he_lt : Real.exp (-1) < 1 / 2 := ex_exp_neg_one_lt_half
    have hd_pos : 1 / 2 < 1 - ε * (1 - Real.exp (-1)) :=
      ex_denom_pos hε₀.le hε (right_mem_Icc.mpr zero_le_one)
    have hdiff : Real.exp (-1) / (1 - ε * (1 - Real.exp (-1))) -
        (Real.exp (-1) + ε * (Real.exp (-1) * (1 - Real.exp (-1)))) =
        Real.exp (-1) * ε ^ 2 * (1 - Real.exp (-1)) ^ 2 / (1 - ε * (1 - Real.exp (-1))) := by
      field_simp [(by linarith : 1 - ε * (1 - Real.exp (-1)) ≠ 0)]; ring
    have hlt_pt : Real.exp (-1) + ε * (Real.exp (-1) * (1 - Real.exp (-1))) <
        Real.exp (-1) / (1 - ε * (1 - Real.exp (-1))) := by
      rw [← sub_pos, hdiff]
      exact div_pos (mul_pos (mul_pos he_pos (sq_pos_of_pos hε₀))
        (sq_pos_of_pos (by linarith))) (by linarith)
    have hupper : Real.exp (-1) / (1 - ε * (1 - Real.exp (-1))) < 1 := by
      rw [div_lt_one (by linarith)]; nlinarith
    nlinarith

end Counterexamples

end Papers.arxiv_2412_08772
