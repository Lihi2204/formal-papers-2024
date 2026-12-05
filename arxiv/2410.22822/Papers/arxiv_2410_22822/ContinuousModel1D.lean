module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangting Yu, Shiwei Lan, Kookjin Lee, Alex
   Mahalov, "Reconstruction of Space-Dependent Thermal Conductivity from Sparse Temperature
   Measurements", arXiv:2410.22822, https://arxiv.org/abs/2410.22822. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuous Periodic Thermal Conductivity Model (1D & Shared Torus Foundations)

This module formalizes the continuous periodic thermal diffusion foundations on the 1D torus
`AddCircle (1 : ℝ)` (`ℝ / ℤ`) and 2D torus `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` (`ℝ² / ℤ²`),
together with the 1D non-recoverability and Lipschitz stability theorems of Section 2.1:

1. Exact quotient lifts and pullbacks between `1`-periodic functions on `ℝ` (respectively `ℝ × ℝ`)
   and functions on `AddCircle (1 : ℝ)` (respectively `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`).
2. Classical solutions to the periodic heat equations
   `u_t - ∂_x (a(x) u_x) = f(t, x)` and
   `u_t - ∂_x (a(x, y) u_x) - ∂_y (a(x, y) u_y) = f(t, x, y)`.
3. **1D Non-recoverability of conductivity**: when `∇u(0, ·) = 0` and `∇f(t, ·) = 0`, any
   classical 1D solution reduces to `u(t, x) = u₀(0) + ∫₀ᵗ f(s, 0) ds`, independent of `a`.
4. **1D Lipschitz dependence on conductivity**: for non-degenerate smooth conductivities bounded
   below by `m > 0`, the forward map `a ↦ u(·, ·; a)` is Lipschitz from `L^∞` to `L²_t L²_x` on
   `[0, T] × [0, 1]`, proved via periodic energy estimates and Grönwall's inequality.

All proofs use standard Lean axioms.

## Source correspondence

- Equations `(1)` and `(11)`: `IsClassicalHeatSol1D`, `IsClassicalHeatSol2D`.
- Proposition 2.1 (1D): `non_recoverability_1d`, `non_recoverability_indistinguishable_1d`,
  `non_recoverability_concrete_1d`.
- Lemma 2.2 (1D): `lipschitz_dependence_1d`, `joint_hypotheses_concrete_1d`.
-/

public section

namespace Papers.arxiv_2410_22822

open MeasureTheory Set Filter

/-! ### 1. Periodic Domains and `AddCircle (1 : ℝ)` Quotient Lifts -/

/-- A function `g : ℝ → ℝ` is `1`-periodic, modeling functions on `𝕋 = ℝ / ℤ`. -/
def IsPeriodic1D (g : ℝ → ℝ) : Prop := ∀ x : ℝ, g (x + 1) = g x

theorem isPeriodic1D_def (g : ℝ → ℝ) : IsPeriodic1D g ↔ ∀ x : ℝ, g (x + 1) = g x := Iff.rfl

private lemma isPeriodic1D_add_nat {g : ℝ → ℝ} (hg : IsPeriodic1D g) (n : ℕ) (x : ℝ) :
    g (x + n) = g x := by
  induction n with
  | zero => simp
  | succ k ih => push_cast; rw [← add_assoc, hg, ih]

private lemma isPeriodic1D_add_int {g : ℝ → ℝ} (hg : IsPeriodic1D g) (n : ℤ) (x : ℝ) :
    g (x + n) = g x := by
  cases n with
  | ofNat k => simpa using isPeriodic1D_add_nat hg k x
  | negSucc k =>
    have h1 := isPeriodic1D_add_nat hg (k + 1) (x + Int.negSucc k)
    have h2 : x + (Int.negSucc k : ℝ) + ((k + 1 : ℕ) : ℝ) = x := by push_cast; ring
    rw [h2] at h1; exact h1.symm

private lemma addCircle_leftRel_eq {a b : ℝ}
    (hab : (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) a b) :
    ∃ n : ℤ, a = b + n := by
  rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
  obtain ⟨n, hn⟩ := hab
  refine ⟨-n, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hn; push_cast; linarith

/-- Canonical descent of a `1`-periodic function `ℝ → ℝ` to the quotient circle
`AddCircle (1 : ℝ)`. -/
@[expose] def periodic1DToAddCircle (g : ℝ → ℝ) (hg : IsPeriodic1D g) : AddCircle (1 : ℝ) → ℝ :=
  fun q ↦ Quotient.liftOn' q g fun _ _ hab ↦ by
    obtain ⟨n, rfl⟩ := addCircle_leftRel_eq hab; exact isPeriodic1D_add_int hg n _

/-- Pullback of a function on `AddCircle (1 : ℝ)` to a `1`-periodic function on `ℝ`. -/
@[expose] def addCircleToPeriodic1D (φ : AddCircle (1 : ℝ) → ℝ) : ℝ → ℝ :=
  fun x ↦ φ (x : AddCircle (1 : ℝ))

@[simp] theorem periodic1DToAddCircle_coe (g : ℝ → ℝ) (hg : IsPeriodic1D g) (x : ℝ) :
    periodic1DToAddCircle g hg (x : AddCircle (1 : ℝ)) = g x := rfl

@[simp] theorem addCircleToPeriodic1D_apply (φ : AddCircle (1 : ℝ) → ℝ) (x : ℝ) :
    addCircleToPeriodic1D φ x = φ (x : AddCircle (1 : ℝ)) := rfl

theorem addCircleToPeriodic1D_isPeriodic1D (φ : AddCircle (1 : ℝ) → ℝ) :
    IsPeriodic1D (addCircleToPeriodic1D φ) := fun x ↦ by simp [addCircleToPeriodic1D]

@[simp] theorem addCircleToPeriodic1D_periodic1DToAddCircle (g : ℝ → ℝ) (hg : IsPeriodic1D g) :
    addCircleToPeriodic1D (periodic1DToAddCircle g hg) = g := rfl

@[simp] theorem periodic1DToAddCircle_addCircleToPeriodic1D (φ : AddCircle (1 : ℝ) → ℝ) :
    periodic1DToAddCircle (addCircleToPeriodic1D φ)
      (addCircleToPeriodic1D_isPeriodic1D φ) = φ := by
  ext q; exact Quotient.inductionOn' q fun _ ↦ rfl

/-- A function `g : ℝ × ℝ → ℝ` is `1`-periodic in each spatial coordinate, modeling functions
on `𝕋² = ℝ² / ℤ²`. -/
def IsPeriodic2D (g : ℝ × ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, g (x + 1, y) = g (x, y)) ∧ (∀ x y : ℝ, g (x, y + 1) = g (x, y))

theorem isPeriodic2D_def (g : ℝ × ℝ → ℝ) :
    IsPeriodic2D g ↔
      (∀ x y : ℝ, g (x + 1, y) = g (x, y)) ∧ (∀ x y : ℝ, g (x, y + 1) = g (x, y)) := Iff.rfl

private lemma isPeriodic2D_add_int {g : ℝ × ℝ → ℝ} (hg : IsPeriodic2D g) (m n : ℤ) (x y : ℝ) :
    g (x + m, y + n) = g (x, y) := by
  have hx : IsPeriodic1D (fun t ↦ g (t, y + n)) := fun t ↦ hg.1 t (y + n)
  have hy : IsPeriodic1D (fun s ↦ g (x, s)) := fun s ↦ hg.2 x s
  rw [isPeriodic1D_add_int hx m x, isPeriodic1D_add_int hy n y]

/-- Canonical descent of a doubly `1`-periodic function `ℝ × ℝ → ℝ` to the `2`-torus
`AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
@[expose] def periodic2DToAddCircle (g : ℝ × ℝ → ℝ) (hg : IsPeriodic2D g) :
    AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ :=
  fun q ↦ Quotient.liftOn₂' q.1 q.2 (fun x y ↦ g (x, y)) fun _ _ _ _ h₁ h₂ ↦ by
    obtain ⟨m, rfl⟩ := addCircle_leftRel_eq h₁
    obtain ⟨n, rfl⟩ := addCircle_leftRel_eq h₂
    exact isPeriodic2D_add_int hg m n _ _

/-- Pullback of a function on `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` to a doubly `1`-periodic
function on `ℝ × ℝ`. -/
@[expose] def addCircleToPeriodic2D (φ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ φ ((p.1 : AddCircle (1 : ℝ)), (p.2 : AddCircle (1 : ℝ)))

@[simp] theorem periodic2DToAddCircle_coe (g : ℝ × ℝ → ℝ) (hg : IsPeriodic2D g) (x y : ℝ) :
    periodic2DToAddCircle g hg ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ))) = g (x, y) := rfl

@[simp] theorem addCircleToPeriodic2D_apply (φ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ)
    (p : ℝ × ℝ) :
    addCircleToPeriodic2D φ p = φ ((p.1 : AddCircle (1 : ℝ)), (p.2 : AddCircle (1 : ℝ))) := rfl

theorem addCircleToPeriodic2D_isPeriodic2D (φ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ) :
    IsPeriodic2D (addCircleToPeriodic2D φ) :=
  ⟨fun _ _ ↦ by simp [addCircleToPeriodic2D], fun _ _ ↦ by simp [addCircleToPeriodic2D]⟩

@[simp] theorem addCircleToPeriodic2D_periodic2DToAddCircle (g : ℝ × ℝ → ℝ) (hg : IsPeriodic2D g) :
    addCircleToPeriodic2D (periodic2DToAddCircle g hg) = g := rfl

@[simp] theorem periodic2DToAddCircle_addCircleToPeriodic2D
    (φ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ) :
    periodic2DToAddCircle (addCircleToPeriodic2D φ)
      (addCircleToPeriodic2D_isPeriodic2D φ) = φ := by
  ext ⟨q₁, q₂⟩; exact Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl

/-! ### 2. Classical Periodic Heat Equation Solutions -/

/-- Classical solution to the 1D periodic thermal diffusion equation
`u_t - ∂_x (a(x) u_x) = f(t, x)` with initial datum `u(0, x) = u₀(x)`. -/
def IsClassicalHeatSol1D (a u₀ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry u) ∧ (∀ t : ℝ, IsPeriodic1D (u t)) ∧ (∀ x : ℝ, u 0 x = u₀ x) ∧
    (∀ t x : ℝ, deriv (fun s ↦ u s x) t - deriv (fun y ↦ a y * deriv (u t) y) x = f t x)

theorem isClassicalHeatSol1D_iff (a u₀ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) :
    IsClassicalHeatSol1D a u₀ f u ↔
      ContDiff ℝ 2 (Function.uncurry u) ∧ (∀ t : ℝ, IsPeriodic1D (u t)) ∧
        (∀ x : ℝ, u 0 x = u₀ x) ∧
        (∀ t x : ℝ,
          deriv (fun s ↦ u s x) t - deriv (fun y ↦ a y * deriv (u t) y) x = f t x) := Iff.rfl

/-- Classical solution to the 2D periodic thermal diffusion equation
`u_t - ∂_x (a(x, y) u_x) - ∂_y (a(x, y) u_y) = f(t, x, y)` with initial datum
`u(0, x, y) = u₀(x, y)`. -/
def IsClassicalHeatSol2D (a u₀ : ℝ × ℝ → ℝ) (f u : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry u) ∧ (∀ t : ℝ, IsPeriodic2D (u t)) ∧
    (∀ p : ℝ × ℝ, u 0 p = u₀ p) ∧
    (∀ t : ℝ, ∀ p : ℝ × ℝ,
      deriv (fun s ↦ u s p) t -
        (deriv (fun x ↦ a (x, p.2) * deriv (fun x' ↦ u t (x', p.2)) x) p.1 +
          deriv (fun y ↦ a (p.1, y) * deriv (fun y' ↦ u t (p.1, y')) y) p.2) = f t p)

theorem isClassicalHeatSol2D_iff (a u₀ : ℝ × ℝ → ℝ) (f u : ℝ → ℝ × ℝ → ℝ) :
    IsClassicalHeatSol2D a u₀ f u ↔
      ContDiff ℝ 2 (Function.uncurry u) ∧ (∀ t : ℝ, IsPeriodic2D (u t)) ∧
        (∀ p : ℝ × ℝ, u 0 p = u₀ p) ∧
        (∀ t : ℝ, ∀ p : ℝ × ℝ,
          deriv (fun s ↦ u s p) t -
            (deriv (fun x ↦ a (x, p.2) * deriv (fun x' ↦ u t (x', p.2)) x) p.1 +
              deriv (fun y ↦ a (p.1, y) * deriv (fun y' ↦ u t (p.1, y')) y) p.2) =
            f t p) := Iff.rfl

/-! ### 3. Shared Calculus & Energy Helpers -/

private lemma hasDerivAt_t_1d {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t :=
  ((hu.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const x))
    t).hasDerivAt

private lemma hasDerivAt_x_1d {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (u t) (deriv (u t) x) x :=
  ((hu.differentiable (by decide)).comp ((differentiable_const t).prodMk differentiable_id)
    x).hasDerivAt

private lemma hasDerivAt_intervalIntegral_zero_one {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, F s x)
      (∫ x in (0 : ℝ)..1, deriv (fun s ↦ F s x) t) t := by
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (a := 0) (b := 1) Filter.univ_mem hF.contDiffOn (x₀ := t)).hasDerivAt
  have hcont_fderiv : Continuous (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) := by
    have heq : (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) =
        fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ →L[ℝ] ℝ)
          (fderiv ℝ (Function.uncurry F) (t, x) (1, 0)) := by
      funext x; refine ContinuousLinearMap.ext fun y ↦ ?_
      have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
        (hF.differentiable (by decide) (t, x)).hasFDerivAt
      have h2 : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
      have h3 := DFunLike.congr_fun (h1.comp t h2).fderiv 1
      simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
        one_apply_eq_self, smul_eq_mul] at h3 ⊢
      calc (fderiv ℝ (fun s ↦ F s x) t) y = (fderiv ℝ (fun s ↦ F s x) t) (y • 1) := by simp
        _ = y * (fderiv ℝ (fun x_1 ↦ Function.uncurry F (x_1, x)) t) 1 := by
          rw [map_smul, smul_eq_mul, mul_comm]; simp [Function.uncurry, mul_comm]
        _ = fderiv ℝ (Function.uncurry F) (t, x) (1, 0) * y := by rw [h3, mul_comm]
    rw [heq]
    exact (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      ((hF.continuous_fderiv_apply (by decide)).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const))
  have hint : IntegrableOn (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) (Set.Ioc 0 1) volume :=
    hcont_fderiv.integrableOn_Ioc
  have happly : (∫ x in (0 : ℝ)..1, fderiv ℝ (fun s ↦ F s x) t) 1 =
      ∫ x in (0 : ℝ)..1, deriv (fun s ↦ F s x) t := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact ContinuousLinearMap.integral_apply hint 1
  rwa [happly] at h

private lemma contDiff_fderiv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v : E) : ContDiff ℝ 1 (fun p : E ↦ fderiv ℝ g p v) :=
  (hg.comp contDiff_snd).fderiv_apply contDiff_id contDiff_const
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)

private lemma hasDerivAt_pair_right (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
  (hasDerivAt_const y x).prodMk (hasDerivAt_id y)

private lemma deriv_comp_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) {γ : ℝ → E} {v : E} {x : ℝ} (hγ : HasDerivAt γ v x) :
    deriv (fun s ↦ g (γ s)) x = fderiv ℝ g (γ x) v :=
  ((hg.differentiable (by decide) (γ x)).hasFDerivAt.comp_hasDerivAt x hγ).deriv

private lemma contDiff_partial_x_1d {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (0, 1) :=
    funext fun ⟨t, x⟩ ↦ deriv_comp_dir hu (hasDerivAt_pair_right t x)
  rw [heq]; exact contDiff_fderiv_dir hu (0, 1)

private lemma contDiff_one_continuous_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) :=
  (hf.continuous_fderiv_apply (by decide)).comp (continuous_id.prodMk continuous_const)

private lemma isPeriodic1D_deriv {g : ℝ → ℝ} (hg : IsPeriodic1D g) :
    IsPeriodic1D (deriv g) := by
  intro x
  have heq : deriv (fun y ↦ g (y + 1)) x = deriv g (x + 1) := by
    simpa [Function.comp_def] using deriv_comp_add_const g 1 x
  rw [← heq, show (fun y ↦ g (y + 1)) = g from funext hg]

private lemma periodic1D_ibp {v w : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hv_per : IsPeriodic1D v) (hw_per : IsPeriodic1D w) :
    ∫ x in (0 : ℝ)..1, v x * deriv w x = - ∫ x in (0 : ℝ)..1, deriv v x * w x := by
  have hv_cont := contDiff_one_continuous_deriv hv
  have hw_cont := contDiff_one_continuous_deriv hw
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hv.differentiable (by decide) x).hasDerivAt.mul
      (hw.differentiable (by decide) x).hasDerivAt)
    (((hv_cont.mul hw.continuous).add (hv.continuous.mul hw_cont)).intervalIntegrable 0 1)
  have hbc : v 1 * w 1 - v 0 * w 0 = 0 := by
    have hv1 : v 1 = v 0 := by simpa using hv_per 0
    have hw1 : w 1 = w 0 := by simpa using hw_per 0
    rw [hv1, hw1, sub_self]
  simp only [Pi.mul_apply] at hftc
  rw [hbc, intervalIntegral.integral_add
    (f := fun x ↦ deriv v x * w x) (g := fun x ↦ v x * deriv w x)
    ((hv_cont.mul hw.continuous).intervalIntegrable 0 1)
    ((hv.continuous.mul hw_cont).intervalIntegrable 0 1)] at hftc
  linarith

private lemma young_mul_two_le {m : ℝ} (hm : 0 < m) (p q : ℝ) :
    2 * p * q ≤ m * p ^ 2 + q ^ 2 / m := by
  have hdiv : 0 ≤ (m * p - q) ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
  have hid : (m * p - q) ^ 2 / m = m * p ^ 2 + q ^ 2 / m - 2 * p * q := by field_simp [hm.ne']; ring
  linarith

private lemma intervalIntegral_eq_zero_of_nonneg {g : ℝ → ℝ} (hg : Continuous g)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x) (hle : ∫ x in (0 : ℝ)..1, g x ≤ 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one] at hle
  have hnonneg_ae : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc 0 1))] g :=
    Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioc) fun x hx ↦
      hnonneg x (Set.Ioc_subset_Icc_self hx)
  have heq_ae : g =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hg.integrableOn_Ioc).mp
      (le_antisymm hle (integral_nonneg_of_ae hnonneg_ae))
  have heq_on : Set.EqOn g 0 (Set.Ioc 0 1) := MeasureTheory.Measure.eqOn_of_ae_eq heq_ae
    hg.continuousOn continuousOn_const
    (by rw [interior_Ioc, closure_Ioo zero_ne_one]; exact Set.Ioc_subset_Icc_self)
  have hclosure := heq_on.closure hg continuous_const
  rw [closure_Ioc zero_ne_one] at hclosure; exact fun _ hx ↦ hclosure hx

private lemma isPeriodic1D_eq_zero_of_integral_sq_le_zero {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : IsPeriodic1D g) (hle : ∫ x in (0 : ℝ)..1, (g x) ^ 2 ≤ 0) (x : ℝ) : g x = 0 := by
  have h0 := intervalIntegral_eq_zero_of_nonneg (hg_cont.pow 2) (fun _ _ ↦ sq_nonneg _) hle
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨⌊x⌋, by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  have h2 : g x = g (x - (k : ℝ)) := by simpa using isPeriodic1D_add_int hg_per k (x - (k : ℝ))
  exact h2.trans (sq_eq_zero_iff.mp (h0 _ hk))

private lemma integral_le_of_deriv_le {E : ℝ → ℝ} (hE_diff : Differentiable ℝ E)
    (hE_deriv : ∀ t ≥ 0, deriv E t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : E t ≤ E 0 :=
  antitoneOn_of_deriv_nonpos (convex_Ici 0) hE_diff.continuous.continuousOn
    hE_diff.differentiableOn (fun s hs ↦ hE_deriv s (le_of_lt (by simpa using hs)))
    (Set.mem_Ici.mpr le_rfl) ht ht

private lemma exp_weighted_gronwall_bound {Y F : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hY_diff : Differentiable ℝ Y) (hY_nonneg : ∀ t ≥ 0, 0 ≤ Y t)
    (hF_cont : Continuous F) (hF_nonneg : ∀ t ≥ 0, 0 ≤ F t)
    (hineq : ∀ t ≥ 0, deriv Y t ≤ Y t + F t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, Y t ≤ Real.exp T * (Y 0 + ∫ s in (0 : ℝ)..T, F s) := by
  let Z : ℝ → ℝ := fun t ↦ Real.exp (-t) * Y t - ∫ s in (0 : ℝ)..t, F s
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Real.exp (-t) * (deriv Y t - Y t) - F t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 := intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
      (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt
    convert (h1.mul (hY_diff t).hasDerivAt).sub h3 using 1; ring
  have hZ_nonpos : ∀ t ≥ 0, deriv Z t ≤ 0 := fun t ht ↦ by
    rw [(hZ_deriv t).deriv]
    have h1 : Real.exp (-t) * (deriv Y t - Y t) ≤ Real.exp (-t) * F t :=
      mul_le_mul_of_nonneg_left (by linarith [hineq t ht]) (Real.exp_pos (-t)).le
    have h2 : Real.exp (-t) * F t ≤ 1 * F t :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (hF_nonneg t ht)
    linarith
  intro t ht
  have hZt := integral_le_of_deriv_le (fun s ↦ (hZ_deriv s).differentiableAt) hZ_nonpos ht.1
  simp only [Z, neg_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at hZt
  have hint_le : ∫ s in (0 : ℝ)..t, F s ≤ ∫ s in (0 : ℝ)..T, F s := by
    refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
      (hF_cont.intervalIntegrable 0 T)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hF_nonneg s hs.1.le
  have hYt_exp : Real.exp (-t) * Y t ≤ Y 0 + ∫ s in (0 : ℝ)..T, F s := by linarith
  have hF_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, F s :=
    intervalIntegral.integral_nonneg hT fun s hs ↦ hF_nonneg s hs.1
  calc Y t = Real.exp t * (Real.exp (-t) * Y t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp t * (Y 0 + ∫ s in (0 : ℝ)..T, F s) :=
        mul_le_mul_of_nonneg_left hYt_exp (Real.exp_pos t).le
    _ ≤ Real.exp T * (Y 0 + ∫ s in (0 : ℝ)..T, F s) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (by linarith [hY_nonneg 0 le_rfl])

private lemma contDiff_sq_integral_1d {v : ℝ → ℝ → ℝ} (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    ContDiff ℝ 1 (fun t ↦ ∫ x in (0 : ℝ)..1, (v t x) ^ 2) := (hv.pow 2).parametric_intervalIntegral

private lemma hasDerivAt_sq_integral_1d {v : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, (v s x) ^ 2)
      (∫ x in (0 : ℝ)..1, 2 * v t x * deriv (fun s ↦ v s x) t) t := by
  have h := hasDerivAt_intervalIntegral_zero_one (F := fun s x ↦ (v s x) ^ 2) (hv.pow 2) t
  have hint_eq : (∫ x in (0 : ℝ)..1, deriv (fun s ↦ (v s x) ^ 2) t) =
      ∫ x in (0 : ℝ)..1, 2 * v t x * deriv (fun s ↦ v s x) t := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hd := (((hv.differentiable (by decide)).comp
      (differentiable_id.prodMk (differentiable_const x)) t).hasDerivAt.pow 2).deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd; exact hd
  rwa [hint_eq] at h

private lemma h1_energy_bound_of_gronwall {Y F G : ℝ → ℝ} {m T : ℝ}
    (hm : 0 < m) (hT : 0 < T)
    (hY_diff : Differentiable ℝ Y) (hY_deriv_cont : Continuous (deriv Y))
    (hY_nonneg : ∀ t ≥ 0, 0 ≤ Y t)
    (hF_cont : Continuous F) (hF_nonneg : ∀ t ≥ 0, 0 ≤ F t)
    (hG_cont : Continuous G) (hG_nonneg : ∀ t ≥ 0, 0 ≤ G t)
    (h_identity : ∀ t : ℝ, deriv Y t + 2 * m * G t ≤ Y t + F t) :
    ∫ t in (0 : ℝ)..T, G t ≤ (1 / (2 * m)) *
      (Y 0 + T * (Real.exp T * (Y 0 + ∫ s in (0 : ℝ)..T, F s)) + ∫ t in (0 : ℝ)..T, F t) := by
  let B₀ : ℝ := Real.exp T * (Y 0 + ∫ s in (0 : ℝ)..T, F s)
  have hY_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, Y t ≤ B₀ :=
    exp_weighted_gronwall_bound hT.le hY_diff hY_nonneg hF_cont hF_nonneg fun t ht ↦ by
      linarith [h_identity t, mul_nonneg (by positivity : 0 ≤ 2 * m) (hG_nonneg t ht)]
  have h_int_ineq := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t ↦ deriv Y t + 2 * m * G t) (g := fun t ↦ B₀ + F t) hT.le
    ((hY_deriv_cont.add (hG_cont.const_mul (2 * m))).intervalIntegrable 0 T)
    (((continuous_const (y := B₀)).add hF_cont).intervalIntegrable 0 T)
    fun t ht ↦ by linarith [h_identity t, hY_bound t ht]
  rw [intervalIntegral.integral_add (f := deriv Y) (g := fun t ↦ 2 * m * G t)
      (hY_deriv_cont.intervalIntegrable 0 T) ((hG_cont.const_mul (2 * m)).intervalIntegrable 0 T),
    intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hY_diff t)
      (hY_deriv_cont.intervalIntegrable 0 T), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun _ ↦ B₀) (g := F)
      ((continuous_const (y := B₀)).intervalIntegrable 0 T) (hF_cont.intervalIntegrable 0 T),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h_int_ineq
  have hYT : 0 ≤ Y T := hY_nonneg T hT.le
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith

private lemma l2_bound_of_energy_deriv {E H : ℝ → ℝ} {m T D B₁ C : ℝ}
    (hm : 0 < m) (hT : 0 < T) (hD_nonneg : 0 ≤ D)
    (hE_diff : Differentiable ℝ E) (hE_deriv_cont : Continuous (deriv E))
    (hE0 : E 0 = 0)
    (hH_cont : Continuous H) (hH_nonneg : ∀ t ≥ 0, 0 ≤ H t)
    (hB₁_bound : ∫ t in (0 : ℝ)..T, H t ≤ B₁)
    (hE_deriv_le : ∀ t : ℝ, deriv E t ≤ (D ^ 2 / m) * H t)
    (hC : Real.sqrt (T * B₁ / m) ≤ C) :
    Real.sqrt (∫ s in (0 : ℝ)..T, E s) ≤ C * D := by
  have hEt_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, E s ≤ (D ^ 2 / m) * B₁ := fun s hs ↦ by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hs.1
      (hE_deriv_cont.intervalIntegrable 0 s)
      ((hH_cont.const_mul (D ^ 2 / m)).intervalIntegrable 0 s) fun t _ ↦ hE_deriv_le t
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hE_diff t)
      (hE_deriv_cont.intervalIntegrable 0 s), hE0, sub_zero,
      intervalIntegral.integral_const_mul] at h1
    have hH_mono : ∫ t in (0 : ℝ)..s, H t ≤ ∫ t in (0 : ℝ)..T, H t := by
      refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 ?_
        (hH_cont.intervalIntegrable 0 T)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hH_nonneg t ht.1.le
    exact h1.trans (mul_le_mul_of_nonneg_left (hH_mono.trans hB₁_bound)
      (div_nonneg (sq_nonneg _) hm.le))
  have hB₁_nonneg : 0 ≤ B₁ :=
    (intervalIntegral.integral_nonneg hT.le fun t ht ↦ hH_nonneg t ht.1).trans hB₁_bound
  have h_double_int : ∫ s in (0 : ℝ)..T, E s ≤ (T * B₁ / m) * D ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (hE_diff.continuous.intervalIntegrable 0 T)
      ((continuous_const (y := (D ^ 2 / m) * B₁)).intervalIntegrable 0 T) hEt_bound
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    calc ∫ s in (0 : ℝ)..T, E s ≤ T * ((D ^ 2 / m) * B₁) := h1
      _ = (T * B₁ / m) * D ^ 2 := by ring
  have h_sqrt : Real.sqrt (∫ s in (0 : ℝ)..T, E s) ≤ Real.sqrt (T * B₁ / m) * D := by
    calc Real.sqrt (∫ s in (0 : ℝ)..T, E s) ≤ Real.sqrt ((T * B₁ / m) * D ^ 2) :=
          Real.sqrt_le_sqrt h_double_int
      _ = Real.sqrt (T * B₁ / m) * Real.sqrt (D ^ 2) := Real.sqrt_mul (by positivity) (D ^ 2)
      _ = Real.sqrt (T * B₁ / m) * D := by rw [Real.sqrt_sq hD_nonneg]
  exact h_sqrt.trans (mul_le_mul_of_nonneg_right hC hD_nonneg)

/-! ### 4. Proposition 2.1 (1D): Non-Recoverability of Conductivity (`prop:non-recoverability`) -/

/-- The spatially constant temperature trajectory `u(t) = c₀ + ∫₀ᵗ φ(s) ds` solving the reduced
scalar ODE `u'(t) = φ(t)` with initial condition `u(0) = c₀`. -/
@[expose] noncomputable def spatiallyConstSol (c₀ : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  c₀ + ∫ s in (0 : ℝ)..t, φ s

@[simp] theorem spatiallyConstSol_apply (c₀ : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    spatiallyConstSol c₀ φ t = c₀ + ∫ s in (0 : ℝ)..t, φ s := rfl

theorem spatiallyConstSol_zero (c₀ : ℝ) (φ : ℝ → ℝ) :
    spatiallyConstSol c₀ φ 0 = c₀ := by simp [spatiallyConstSol]

theorem hasDerivAt_spatiallyConstSol {c₀ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (spatiallyConstSol c₀ φ) (φ t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 t)
    (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt).const_add c₀

/-- **Proposition 2.1 (1D non-recoverability)**: if `∇u(0, x) = 0` and `∇f(t, x) = 0` for all
`(t, x)`, then any classical periodic heat solution satisfies
`u(t, x) = u₀(0) + ∫₀ᵗ f(s, 0) ds`, independent of the conductivity `a(x)`. -/
theorem non_recoverability_1d {a u₀ : ℝ → ℝ} {f u : ℝ → ℝ → ℝ}
    (ha_diff : ContDiff ℝ 2 a) (ha_pos : ∀ x : ℝ, 0 < a x) (ha_per : IsPeriodic1D a)
    (hu₀ : ∀ x : ℝ, deriv u₀ x = 0)
    (hf_diff : ∀ t : ℝ, Differentiable ℝ (f t))
    (hf_space : ∀ t x : ℝ, deriv (f t) x = 0)
    (hf_cont : Continuous (fun t ↦ f t 0))
    (hu : IsClassicalHeatSol1D a u₀ f u) :
    ∀ t ≥ 0, ∀ x : ℝ, u t x = spatiallyConstSol (u₀ 0) (fun s ↦ f s 0) t := by
  obtain ⟨hu_c2, hu_per, hu_init, hu_pde⟩ := hu
  have hu₀_c2 : ContDiff ℝ 2 u₀ := by
    rw [show u₀ = fun x ↦ Function.uncurry u (0, x) from funext fun x ↦ (hu_init x).symm]
    exact hu_c2.comp (contDiff_const.prodMk contDiff_id)
  have hu₀_eq : ∀ x : ℝ, u₀ x = u₀ 0 :=
    fun x ↦ is_const_of_deriv_eq_zero (hu₀_c2.differentiable (by decide)) hu₀ x 0
  have hf_eq : ∀ t x : ℝ, f t x = f t 0 :=
    fun t x ↦ is_const_of_deriv_eq_zero (hf_diff t) (hf_space t) x 0
  let U : ℝ → ℝ := spatiallyConstSol (u₀ 0) (fun s ↦ f s 0)
  let v : ℝ → ℝ → ℝ := fun t x ↦ u t x - U t
  have hU_c1 : ContDiff ℝ 1 U :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_spatiallyConstSol hf_cont t).differentiableAt,
      by rw [show deriv U = fun s ↦ f s 0 from
        funext fun t ↦ (hasDerivAt_spatiallyConstSol hf_cont t).deriv]; exact hf_cont⟩
  have hv_c1 : ContDiff ℝ 1 (Function.uncurry v) :=
    (hu_c2.of_le (by decide)).sub (hU_c1.comp contDiff_fst)
  let E : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, (v t x) ^ 2
  have hE_hasDeriv := hasDerivAt_sq_integral_1d hv_c1
  have hE_deriv_nonpos : ∀ t ≥ 0, deriv E t ≤ 0 := fun t _ ↦ by
    rw [(hE_hasDeriv t).deriv]
    have hvt_c1 : ContDiff ℝ 1 (v t) := hv_c1.comp (contDiff_const.prodMk contDiff_id)
    have hflux_c1 : ContDiff ℝ 1 (fun x ↦ a x * deriv (u t) x) :=
      (ha_diff.of_le (by decide)).mul
        ((contDiff_partial_x_1d hu_c2).comp (contDiff_const.prodMk contDiff_id))
    have h_integrand : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 2 * v t x * deriv (fun s ↦ v s x) t =
        2 * (v t x * deriv (fun y ↦ a y * deriv (u t) y) x) := fun x _ ↦ by
      rw [show deriv (fun s ↦ v s x) t = deriv (fun s ↦ u s x) t - f t 0 from
        ((hasDerivAt_t_1d hu_c2 t x).sub (hasDerivAt_spatiallyConstSol hf_cont t)).deriv]
      have hpde := hu_pde t x; rw [hf_eq t x] at hpde
      rw [show deriv (fun s ↦ u s x) t - f t 0 = deriv (fun y ↦ a y * deriv (u t) y) x by linarith]
      ring
    rw [intervalIntegral.integral_congr h_integrand, intervalIntegral.integral_const_mul,
      periodic1D_ibp hvt_c1 hflux_c1 (fun x ↦ by simp [v, hu_per t x])
        (fun x ↦ by simp [ha_per x, isPeriodic1D_deriv (hu_per t) x]),
      intervalIntegral.integral_congr fun x _ ↦ show deriv (v t) x * (a x * deriv (u t) x) =
        a x * (deriv (u t) x) ^ 2 by
          rw [show deriv (v t) x = deriv (u t) x from
            ((hasDerivAt_x_1d hu_c2 t x).sub_const (U t)).deriv]; ring]
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, a x * (deriv (u t) x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ mul_nonneg (ha_pos x).le (sq_nonneg _)
    linarith
  have hE0 : E 0 = 0 := by simp [E, v, U, hu_init, hu₀_eq]
  intro t ht x
  have hEt_le : E t ≤ 0 := hE0 ▸ integral_le_of_deriv_le
    (fun s ↦ (hE_hasDeriv s).differentiableAt) hE_deriv_nonpos ht
  exact sub_eq_zero.mp (isPeriodic1D_eq_zero_of_integral_sq_le_zero
    (hv_c1.continuous.comp (continuous_const.prodMk continuous_id))
    (fun y ↦ by simp [v, hu_per t y]) hEt_le x)

/-- **Corollary to Proposition 2.1 (1D indistinguishability)**: any two positive smooth
`1`-periodic conductivities `a` and `b` yield the same temperature field `uₐ(t, x) = u_b(t, x)`
for all `t ≥ 0` and `x ∈ ℝ` whenever `∇u₀ = 0` and `∇f = 0`. -/
theorem non_recoverability_indistinguishable_1d {a b u₀ : ℝ → ℝ} {f uₐ u_b : ℝ → ℝ → ℝ}
    (ha_diff : ContDiff ℝ 2 a) (ha_pos : ∀ x : ℝ, 0 < a x) (ha_per : IsPeriodic1D a)
    (hb_diff : ContDiff ℝ 2 b) (hb_pos : ∀ x : ℝ, 0 < b x) (hb_per : IsPeriodic1D b)
    (hu₀ : ∀ x : ℝ, deriv u₀ x = 0)
    (hf_diff : ∀ t : ℝ, Differentiable ℝ (f t))
    (hf_space : ∀ t x : ℝ, deriv (f t) x = 0)
    (hf_cont : Continuous (fun t ↦ f t 0))
    (huₐ : IsClassicalHeatSol1D a u₀ f uₐ)
    (hu_b : IsClassicalHeatSol1D b u₀ f u_b) :
    ∀ t ≥ 0, ∀ x : ℝ, uₐ t x = u_b t x := fun t ht x ↦ by
  rw [non_recoverability_1d ha_diff ha_pos ha_per hu₀ hf_diff hf_space hf_cont huₐ t ht x,
    non_recoverability_1d hb_diff hb_pos hb_per hu₀ hf_diff hf_space hf_cont hu_b t ht x]

/-- Concrete witness for 1D non-recoverability: distinct positive conductivities `a ≡ 1/100`
and `b ≡ 2/100` produce identical classical solutions `uₐ = u_b ≡ 1` under constant initial data
`u₀ ≡ 1` and zero source `f ≡ 0`. -/
theorem non_recoverability_concrete_1d :
    ∃ (a b u₀ : ℝ → ℝ) (f uₐ u_b : ℝ → ℝ → ℝ), a ≠ b ∧
      IsClassicalHeatSol1D a u₀ f uₐ ∧ IsClassicalHeatSol1D b u₀ f u_b ∧
      ∀ t ≥ 0, ∀ x : ℝ, uₐ t x = u_b t x := by
  refine ⟨fun _ ↦ 1 / 100, fun _ ↦ 2 / 100, fun _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    ⟨contDiff_const, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by simp⟩,
    ⟨contDiff_const, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by simp⟩, fun _ _ _ ↦ rfl⟩

/-! ### 5. Lemma 2.2 (1D): Lipschitz Dependence on Conductivity (`lemma:lipschitz-dep`) -/

/-- Space-time `L²([0, T] × [0, 1])` norm of a time-dependent 1D field `w : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def l2SpaceTime1D (T : ℝ) (w : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (w t x) ^ 2)

@[simp] theorem l2SpaceTime1D_apply (T : ℝ) (w : ℝ → ℝ → ℝ) :
    l2SpaceTime1D T w = Real.sqrt (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (w t x) ^ 2) := rfl

/-- Spatial `L^∞([0, 1])` norm of a 1D function `g : ℝ → ℝ`. -/
@[expose] noncomputable def linfSpace1D (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' Set.Icc 0 1)

@[simp] theorem linfSpace1D_apply (g : ℝ → ℝ) :
    linfSpace1D g = sSup ((fun x ↦ |g x|) '' Set.Icc 0 1) := rfl

theorem abs_le_linfSpace1D {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |g x| ≤ linfSpace1D g := le_csSup (isCompact_Icc.image hg.abs).bddAbove ⟨x, hx, rfl⟩

theorem linfSpace1D_nonneg (g : ℝ → ℝ) : 0 ≤ linfSpace1D g := by
  have hmem : |g 0| ∈ (fun x ↦ |g x|) '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩
  by_cases hbdd : BddAbove ((fun x ↦ |g x|) '' Set.Icc (0 : ℝ) 1)
  · exact (abs_nonneg (g 0)).trans (le_csSup hbdd hmem)
  · rw [linfSpace1D, Real.sSup_of_not_bddAbove hbdd]

private lemma sq_le_linfSpace1D_sq {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : (g x) ^ 2 ≤ (linfSpace1D g) ^ 2 := by
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le_linfSpace1D hg hx) 2

private lemma young_coeff_diff_le {m D a b u w : ℝ} (hm : 0 < m) (ha : m ≤ a)
    (hD : (a - b) ^ 2 ≤ D ^ 2) :
    -2 * a * w ^ 2 + 2 * (-w) * ((a - b) * u) ≤ (D ^ 2 / m) * u ^ 2 := by
  have hyoung := young_mul_two_le hm (-w) ((a - b) * u)
  have ha_le := mul_le_mul_of_nonneg_right ha (sq_nonneg w)
  have hq_sq : ((a - b) * u) ^ 2 / m ≤ (D ^ 2 / m) * u ^ 2 := by
    rw [mul_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg _)) hm.le
  rw [neg_sq] at hyoung; nlinarith [sq_nonneg w]

private lemma energy_bound_1d {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {u₀ b : ℝ → ℝ} {f u_b : ℝ → ℝ → ℝ}
    (hb_diff : ContDiff ℝ 2 b) (hb_per : IsPeriodic1D b) (hb_min : ∀ x : ℝ, m ≤ b x)
    (hf_cont : Continuous (Function.uncurry f)) (hu_b : IsClassicalHeatSol1D b u₀ f u_b) :
    ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (deriv (u_b t) x) ^ 2 ≤ (1 / (2 * m)) *
      ((∫ x in (0 : ℝ)..1, (u₀ x) ^ 2) + T * (Real.exp T * ((∫ x in (0 : ℝ)..1, (u₀ x) ^ 2) +
        ∫ s in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (f s x) ^ 2)) +
        ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (f t x) ^ 2) := by
  obtain ⟨hub_c2, hub_per, hub_init, hub_pde⟩ := hu_b
  let Y : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, (u_b t x) ^ 2
  let F : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, (f t x) ^ 2
  let G : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, (deriv (u_b t) x) ^ 2
  have hub_c1 : ContDiff ℝ 1 (Function.uncurry u_b) := hub_c2.of_le (by decide)
  have hY_hasDeriv := hasDerivAt_sq_integral_1d hub_c1
  have h_identity : ∀ t : ℝ, deriv Y t + 2 * m * G t ≤ Y t + F t := fun t ↦ by
    rw [(hY_hasDeriv t).deriv]
    have hubt_c1 : ContDiff ℝ 1 (u_b t) := hub_c1.comp (contDiff_const.prodMk contDiff_id)
    have hubx_c1 : ContDiff ℝ 1 (deriv (u_b t)) :=
      (contDiff_partial_x_1d hub_c2).comp (contDiff_const.prodMk contDiff_id)
    have hflux_c1 : ContDiff ℝ 1 (fun x ↦ b x * deriv (u_b t) x) :=
      (hb_diff.of_le (by decide)).mul hubx_c1
    have hft_cont : Continuous (f t) := hf_cont.comp (continuous_const.prodMk continuous_id)
    have h_pt : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 2 * u_b t x * deriv (fun s ↦ u_b s x) t =
        2 * (u_b t x * deriv (fun y ↦ b y * deriv (u_b t) y) x) + 2 * u_b t x * f t x :=
      fun x _ ↦ by
        have hpde := hub_pde t x
        rw [show deriv (fun s ↦ u_b s x) t = deriv (fun y ↦ b y * deriv (u_b t) y) x + f t x
          by linarith]; ring
    rw [intervalIntegral.integral_congr h_pt, intervalIntegral.integral_add
      (f := fun x ↦ 2 * (u_b t x * deriv (fun y ↦ b y * deriv (u_b t) y) x))
      (g := fun x ↦ 2 * u_b t x * f t x)
      (((hubt_c1.continuous.mul
        (contDiff_one_continuous_deriv hflux_c1)).const_mul 2).intervalIntegrable 0 1)
      (((hubt_c1.continuous.const_mul 2).mul hft_cont).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, periodic1D_ibp hubt_c1 hflux_c1 (hub_per t)
        (fun x ↦ by simp [hb_per x, isPeriodic1D_deriv (hub_per t) x])]
    have h_b_bound : 2 * m * G t ≤
        2 * ∫ x in (0 : ℝ)..1, deriv (u_b t) x * (b x * deriv (u_b t) x) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hubx_c1.continuous.pow 2).const_mul (2 * m)).intervalIntegrable 0 1)
        (((hubx_c1.continuous.mul hflux_c1.continuous).const_mul 2).intervalIntegrable 0 1)
        fun x _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_right (hb_min x) (sq_nonneg (deriv (u_b t) x))
      linarith [show deriv (u_b t) x * (b x * deriv (u_b t) x) =
        b x * (deriv (u_b t) x) ^ 2 by ring]
    have h_f_bound : (∫ x in (0 : ℝ)..1, 2 * u_b t x * f t x) ≤ Y t + F t := by
      rw [← intervalIntegral.integral_add (f := fun x ↦ (u_b t x) ^ 2) (g := fun x ↦ (f t x) ^ 2)
        ((hubt_c1.continuous.pow 2).intervalIntegrable 0 1)
        ((hft_cont.pow 2).intervalIntegrable 0 1)]
      exact intervalIntegral.integral_mono_on zero_le_one
        (((hubt_c1.continuous.const_mul 2).mul hft_cont).intervalIntegrable 0 1)
        (((hubt_c1.continuous.pow 2).add (hft_cont.pow 2)).intervalIntegrable 0 1)
        fun x _ ↦ by nlinarith [sq_nonneg (u_b t x - f t x)]
    linarith
  rw [show ∫ x in (0 : ℝ)..1, (u₀ x) ^ 2 = Y 0 by simp [Y, hub_init]]
  exact h1_energy_bound_of_gronwall hm hT (fun t ↦ (hY_hasDeriv t).differentiableAt)
    (contDiff_one_continuous_deriv (contDiff_sq_integral_1d hub_c1))
    (fun t _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hf_cont.pow 2) 0 1)
    (fun t _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((contDiff_partial_x_1d hub_c2).continuous.pow 2) 0 1)
    (fun t _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _) h_identity

/-- **Lemma 2.2 (1D Lipschitz dependence on conductivity)**: for fixed `m > 0`, `M > 0`, `T > 0`,
initial datum `u₀`, and source `f`, there exists a constant `C > 0` such that for all smooth
`1`-periodic conductivities `a, b` satisfying `m ≤ a, b` and `a + b ≤ M`, and any classical
solutions `uₐ, u_b`,
`‖uₐ - u_b‖_{L²_t L²_x([0, T] × [0, 1])} ≤ C ‖a - b‖_{L^∞([0, 1])}`. -/
theorem lipschitz_dependence_1d {m M T : ℝ} (hm : 0 < m) (_hM : 0 < M) (hT : 0 < T)
    {u₀ : ℝ → ℝ} (_hu₀_diff : ContDiff ℝ 2 u₀) (_hu₀_per : IsPeriodic1D u₀)
    {f : ℝ → ℝ → ℝ} (hf_diff : ContDiff ℝ 1 (Function.uncurry f))
    (_hf_per : ∀ t, IsPeriodic1D (f t)) :
    ∃ C > 0, ∀ (a b : ℝ → ℝ) (uₐ u_b : ℝ → ℝ → ℝ),
      ContDiff ℝ 2 a → ContDiff ℝ 2 b → IsPeriodic1D a → IsPeriodic1D b →
      (∀ x : ℝ, m ≤ a x) → (∀ x : ℝ, m ≤ b x) → (∀ x : ℝ, a x + b x ≤ M) →
      IsClassicalHeatSol1D a u₀ f uₐ → IsClassicalHeatSol1D b u₀ f u_b →
      l2SpaceTime1D T (fun t x ↦ uₐ t x - u_b t x) ≤ C * linfSpace1D (fun x ↦ a x - b x) := by
  let B₁ : ℝ := (1 / (2 * m)) * ((∫ x in (0 : ℝ)..1, (u₀ x) ^ 2) +
    T * (Real.exp T * ((∫ x in (0 : ℝ)..1, (u₀ x) ^ 2) +
      ∫ s in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (f s x) ^ 2)) +
    ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (f t x) ^ 2)
  refine ⟨Real.sqrt (T * B₁ / m) + 1, by positivity, ?_⟩
  intro a b uₐ u_b ha_diff hb_diff ha_per hb_per ha_min hb_min _hab_max huₐ hu_b
  have hB₁_bound := energy_bound_1d hm hT hb_diff hb_per hb_min hf_diff.continuous hu_b
  obtain ⟨hua_c2, hua_per, hua_init, hua_pde⟩ := huₐ
  obtain ⟨hub_c2, hub_per, hub_init, hub_pde⟩ := hu_b
  let w : ℝ → ℝ → ℝ := fun t x ↦ uₐ t x - u_b t x
  let D : ℝ := linfSpace1D (fun x ↦ a x - b x)
  have hw_c1 : ContDiff ℝ 1 (Function.uncurry w) :=
    (hua_c2.of_le (by decide)).sub (hub_c2.of_le (by decide))
  let E : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, (w t x) ^ 2
  let H : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, (deriv (u_b t) x) ^ 2
  have hE_hasDeriv := hasDerivAt_sq_integral_1d hw_c1
  have hE_deriv_le : ∀ t : ℝ, deriv E t ≤ (D ^ 2 / m) * H t := fun t ↦ by
    rw [(hE_hasDeriv t).deriv]
    have hwt_c1 : ContDiff ℝ 1 (w t) := hw_c1.comp (contDiff_const.prodMk contDiff_id)
    have huax_c1 : ContDiff ℝ 1 (deriv (uₐ t)) :=
      (contDiff_partial_x_1d hua_c2).comp (contDiff_const.prodMk contDiff_id)
    have hubx_c1 : ContDiff ℝ 1 (deriv (u_b t)) :=
      (contDiff_partial_x_1d hub_c2).comp (contDiff_const.prodMk contDiff_id)
    have hflux_a_c1 : ContDiff ℝ 1 (fun x ↦ a x * deriv (uₐ t) x) :=
      (ha_diff.of_le (by decide)).mul huax_c1
    have hflux_b_c1 : ContDiff ℝ 1 (fun x ↦ b x * deriv (u_b t) x) :=
      (hb_diff.of_le (by decide)).mul hubx_c1
    have hw_per : IsPeriodic1D (w t) := fun x ↦ by simp [w, hua_per t x, hub_per t x]
    have h_pt : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 2 * w t x * deriv (fun s ↦ w s x) t =
        2 * (w t x * deriv (fun y ↦ a y * deriv (uₐ t) y) x -
          w t x * deriv (fun y ↦ b y * deriv (u_b t) y) x) := fun x _ ↦ by
      rw [show deriv (fun s ↦ w s x) t = deriv (fun s ↦ uₐ s x) t - deriv (fun s ↦ u_b s x) t
        from ((hasDerivAt_t_1d hua_c2 t x).sub (hasDerivAt_t_1d hub_c2 t x)).deriv]
      have hpdea := hua_pde t x; have hpdeb := hub_pde t x
      rw [show deriv (fun s ↦ uₐ s x) t - deriv (fun s ↦ u_b s x) t =
        deriv (fun y ↦ a y * deriv (uₐ t) y) x - deriv (fun y ↦ b y * deriv (u_b t) y) x
        by linarith]; ring
    rw [intervalIntegral.integral_congr h_pt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun x ↦ w t x * deriv (fun y ↦ a y * deriv (uₐ t) y) x)
        (g := fun x ↦ w t x * deriv (fun y ↦ b y * deriv (u_b t) y) x)
        ((hwt_c1.continuous.mul (contDiff_one_continuous_deriv hflux_a_c1)).intervalIntegrable 0 1)
        ((hwt_c1.continuous.mul (contDiff_one_continuous_deriv hflux_b_c1)).intervalIntegrable 0 1),
      periodic1D_ibp hwt_c1 hflux_a_c1 hw_per
        (fun x ↦ by simp [ha_per x, isPeriodic1D_deriv (hua_per t) x]),
      periodic1D_ibp hwt_c1 hflux_b_c1 hw_per
        (fun x ↦ by simp [hb_per x, isPeriodic1D_deriv (hub_per t) x]),
      neg_sub_neg, ← intervalIntegral.integral_sub
        (f := fun x ↦ deriv (w t) x * (b x * deriv (u_b t) x))
        (g := fun x ↦ deriv (w t) x * (a x * deriv (uₐ t) x))
        (((contDiff_one_continuous_deriv hwt_c1).mul hflux_b_c1.continuous).intervalIntegrable 0 1)
        (((contDiff_one_continuous_deriv hwt_c1).mul hflux_a_c1.continuous).intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    have h_ibp_congr : (∫ x in (0 : ℝ)..1, 2 * (deriv (w t) x * (b x * deriv (u_b t) x) -
          deriv (w t) x * (a x * deriv (uₐ t) x))) =
        ∫ x in (0 : ℝ)..1, (-2 * a x * (deriv (w t) x) ^ 2 +
          2 * (-deriv (w t) x) * ((a x - b x) * deriv (u_b t) x)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hdwx : deriv (w t) x = deriv (uₐ t) x - deriv (u_b t) x :=
        ((hasDerivAt_x_1d hua_c2 t x).sub (hasDerivAt_x_1d hub_c2 t x)).deriv
      rw [show deriv (uₐ t) x = deriv (w t) x + deriv (u_b t) x by linarith]; ring
    rw [h_ibp_congr, show (D ^ 2 / m) * H t = ∫ x in (0 : ℝ)..1, (D ^ 2 / m) * (deriv (u_b t) x) ^ 2
      by simp [H, intervalIntegral.integral_const_mul]]
    exact intervalIntegral.integral_mono_on zero_le_one ((((ha_diff.continuous.const_mul (-2)).mul
        ((contDiff_one_continuous_deriv hwt_c1).pow 2)).add (((contDiff_one_continuous_deriv
          hwt_c1).neg.const_mul 2).mul ((ha_diff.continuous.sub hb_diff.continuous).mul
            hubx_c1.continuous))).intervalIntegrable 0 1)
      (((hubx_c1.continuous.pow 2).const_mul (D ^ 2 / m)).intervalIntegrable 0 1)
      fun x hx ↦ young_coeff_diff_le hm (ha_min x)
        (sq_le_linfSpace1D_sq (ha_diff.continuous.sub hb_diff.continuous) hx)
  exact l2_bound_of_energy_deriv hm hT (linfSpace1D_nonneg _)
    (fun t ↦ (hE_hasDeriv t).differentiableAt)
    (contDiff_one_continuous_deriv (contDiff_sq_integral_1d hw_c1)) (by simp [hua_init, hub_init])
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((contDiff_partial_x_1d hub_c2).continuous.pow 2) 0 1)
    (fun t _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    hB₁_bound hE_deriv_le (by linarith)

/-- Intended-domain joint hypothesis instantiation for 1D Lipschitz stability: non-degenerate
positive conductivities `a ≡ 1/100`, `b ≡ 2/100` on `[0, 1]` with `m = 1/100`, `M = 1`, `T = 1`,
initial profile `u₀(x) = sin(2πx)`, and source `f(t, x) = sin(πt)`. -/
theorem joint_hypotheses_concrete_1d :
    ∃ (m M T : ℝ) (u₀ a b : ℝ → ℝ) (f : ℝ → ℝ → ℝ),
      0 < m ∧ 0 < M ∧ 0 < T ∧ ContDiff ℝ 2 u₀ ∧ IsPeriodic1D u₀ ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧ (∀ t, IsPeriodic1D (f t)) ∧
      ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧ IsPeriodic1D a ∧ IsPeriodic1D b ∧
      (∀ x : ℝ, m ≤ a x) ∧ (∀ x : ℝ, m ≤ b x) ∧ (∀ x : ℝ, a x + b x ≤ M) :=
  ⟨1 / 100, 1, 1, fun x ↦ Real.sin (2 * Real.pi * x), fun _ ↦ 1 / 100, fun _ ↦ 2 / 100,
    fun t _ ↦ Real.sin (Real.pi * t), by norm_num, by norm_num, by norm_num,
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), fun x ↦ by
      dsimp only; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
        Real.sin_add_two_pi],
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst), fun _ _ ↦ rfl, contDiff_const,
    contDiff_const, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num⟩

end Papers.arxiv_2410_22822
