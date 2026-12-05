module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Directional Advection Operators and Koopman Pullback Propagators (`arXiv:2406.09941`)

Formalizes abstract directional advection differential operators `advectionOp` and iterated powers
`iterAdvectionOp`, the higher-order integral-curve chain rule and truncated exponential-integrator
Taylor remainder bound, and Koopman pullback propagators (`flowPullback`, `multiStagePullback`,
`strangPullback`) with flow-composition order reversal and non-commutativity witnesses.

## Main declarations

- `advectionOp`, `iterAdvectionOp`, `iteratedDeriv_comp_integralCurve`,
  `abs_comp_integralCurve_sub_taylor_le`, `advectionOp_eq_inner_gradient`.
- `flowPullback`, `flowPullback_comp`, `multiStagePullback`, `multiStagePullback_eq_comp`,
  `flowPullback_comm_of_flow_comm`, `exists_flowPullback_noncomm_witness`, `strangPullback`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 3.1
  (`\label{subsec:SplittingMethodsforOdesAndDifferentialOperators}`,
  `\label{num:equ:AbstractAdvectionEq}`, `\label{num:equ:ExponentialIntegratorDerivation}`,
  `\label{num:equ:LieSplittingExponentialIntegrator}`, `\label{num:equ:TwoStepExpIntegrator}`,
  lines 482–568).

-/

@[expose] public section

noncomputable section
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2406_09941

/-! ### Part 1: Directional Advection Operators and Koopman Taylor Calculus -/

section DirectionalAdvection

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Directional advection differential operator `D_A g(y) = fderiv ℝ g y (A y)` corresponding to
$\mathbf{A}(\mathbf{y}) \cdot \nabla_{\mathbf{y}} g(\mathbf{y})$. -/
def advectionOp (A : Y → Y) (g : Y → ℝ) (y : Y) : ℝ := fderiv ℝ g y (A y)

lemma advectionOp_def (A : Y → Y) (g : Y → ℝ) :
    advectionOp A g = fun y ↦ fderiv ℝ g y (A y) := rfl

@[simp, grind =] lemma advectionOp_apply (A : Y → Y) (g : Y → ℝ) (y : Y) :
    advectionOp A g y = fderiv ℝ g y (A y) := rfl

/-- Linearity of `advectionOp A` in the observable `g` at a differentiable point `y`. -/
theorem advectionOp_add_right (A : Y → Y) {g₁ g₂ : Y → ℝ} {y : Y}
    (hg₁ : DifferentiableAt ℝ g₁ y) (hg₂ : DifferentiableAt ℝ g₂ y) :
    advectionOp A (g₁ + g₂) y = advectionOp A g₁ y + advectionOp A g₂ y := by
  simp only [advectionOp_apply]
  change fderiv ℝ (fun z ↦ g₁ z + g₂ z) y (A y) = _
  rw [fderiv_fun_add hg₁ hg₂, add_apply]

/-- Scalar homogeneity of `advectionOp A` in the observable `g`. -/
theorem advectionOp_smul_right (A : Y → Y) (c : ℝ) (g : Y → ℝ) (y : Y) :
    advectionOp A (c • g) y = c * advectionOp A g y := by
  simp only [advectionOp_apply]
  change fderiv ℝ (fun z ↦ c * g z) y (A y) = _
  rw [show (fun z ↦ c * g z) = c • g from rfl, fderiv_const_smul_field]; simp

/-- Additivity of `advectionOp · g` in the vector field `A`. -/
theorem advectionOp_add_left (A₁ A₂ : Y → Y) (g : Y → ℝ) (y : Y) :
    advectionOp (A₁ + A₂) g y = advectionOp A₁ g y + advectionOp A₂ g y := by
  simp only [advectionOp_apply, Pi.add_apply, map_add]

/-- Scalar homogeneity of `advectionOp · g` in the vector field `A`. -/
theorem advectionOp_smul_left (c : ℝ) (A : Y → Y) (g : Y → ℝ) (y : Y) :
    advectionOp (c • A) g y = c * advectionOp A g y := by
  simp only [advectionOp_apply, Pi.smul_apply, map_smul, smul_eq_mul]

/-- Iterated directional advection operator $D_A^n g$. -/
def iterAdvectionOp (A : Y → Y) : ℕ → (Y → ℝ) → Y → ℝ
  | 0, g => g
  | n + 1, g => advectionOp A (iterAdvectionOp A n g)

lemma iterAdvectionOp_def (A : Y → Y) (n : ℕ) (g : Y → ℝ) :
    iterAdvectionOp A n g = match n with
      | 0 => g
      | m + 1 => advectionOp A (iterAdvectionOp A m g) := by cases n <;> rfl

@[simp, grind =] lemma iterAdvectionOp_zero (A : Y → Y) (g : Y → ℝ) :
    iterAdvectionOp A 0 g = g := rfl

@[simp, grind =] lemma iterAdvectionOp_succ (A : Y → Y) (n : ℕ) (g : Y → ℝ) :
    iterAdvectionOp A (n + 1) g = advectionOp A (iterAdvectionOp A n g) := rfl

lemma iterAdvectionOp_one (A : Y → Y) (g : Y → ℝ) :
    iterAdvectionOp A 1 g = advectionOp A g := rfl

/-- First-order chain rule along an integral curve: `d/dt g(φ(t, y₀)) = D_A g(φ(t, y₀))`. -/
theorem hasDerivAt_comp_integralCurve {φ : ℝ → Y → Y} {A : Y → Y} {g : Y → ℝ} {y₀ : Y} {t : ℝ}
    (hφ : HasDerivAt (fun s ↦ φ s y₀) (A (φ t y₀)) t) (hg : DifferentiableAt ℝ g (φ t y₀)) :
    HasDerivAt (fun s ↦ g (φ s y₀)) (advectionOp A g (φ t y₀)) t := by
  simpa only [Function.comp_def, advectionOp_apply] using hg.hasFDerivAt.comp_hasDerivAt t hφ

/-- Explicit second-order expansion `D_A^2 g(y) = Dg(y)(DA(y)(A y)) + D(Dg)(y)(A y)(A y)`. -/
theorem iterAdvectionOp_two_eq {A : Y → Y} {g : Y → ℝ} (hA : ContDiff ℝ 1 A)
    (hg : ContDiff ℝ 2 g) (y : Y) :
    iterAdvectionOp A 2 g y =
      fderiv ℝ g y (fderiv ℝ A y (A y)) + fderiv ℝ (fderiv ℝ g) y (A y) (A y) := by
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  have hdA := (hA.differentiable one_ne_zero) y
  rw [iterAdvectionOp_succ, iterAdvectionOp_one, advectionOp_apply, advectionOp_def,
    (hdg.hasFDerivAt.clm_apply hdA.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- Second-order chain rule along an integral curve:
`d/dt (D_A g)(φ(t, y₀)) = D_A^2 g(φ(t, y₀))`. -/
theorem hasDerivAt_advectionOp_comp_integralCurve {φ : ℝ → Y → Y} {A : Y → Y} {g : Y → ℝ}
    {y₀ : Y} {t : ℝ} (hA : ContDiff ℝ 1 A) (hg : ContDiff ℝ 2 g)
    (hφ : HasDerivAt (fun s ↦ φ s y₀) (A (φ t y₀)) t) :
    HasDerivAt (fun s ↦ advectionOp A g (φ s y₀)) (iterAdvectionOp A 2 g (φ t y₀)) t := by
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (φ t y₀)
  have hdA := (hA.differentiable one_ne_zero) (φ t y₀)
  exact hasDerivAt_comp_integralCurve hφ
    (hdg.hasFDerivAt.clm_apply hdA.hasFDerivAt).differentiableAt

/-- Smoothness preservation for iterated advection operators `iterAdvectionOp A n g`. -/
theorem contDiff_iterAdvectionOp {A : Y → Y} {g : Y → ℝ} (hA : ContDiff ℝ ∞ A)
    (hg : ContDiff ℝ ∞ g) (n : ℕ) : ContDiff ℝ ∞ (iterAdvectionOp A n g) := by
  induction n with
  | zero => exact hg
  | succ k ih =>
    change ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (iterAdvectionOp A k g) y (A y))
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply hA

/-- General $n$-th time derivative along an integral curve `γ` with `γ' = A ∘ γ`:
`iteratedDeriv n (fun s ↦ g (γ s)) t = iterAdvectionOp A n g (γ t)`. -/
theorem iteratedDeriv_comp_integralCurve {A : Y → Y} {g : Y → ℝ} {γ : ℝ → Y}
    (hA : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ g) (hγ : ∀ t : ℝ, HasDerivAt γ (A (γ t)) t)
    (n : ℕ) (t : ℝ) : iteratedDeriv n (fun s ↦ g (γ s)) t = iterAdvectionOp A n g (γ t) := by
  induction n generalizing t with
  | zero => simp
  | succ k ih =>
    have hcomp_eq : (iteratedDeriv k fun s ↦ g (γ s)) = fun s ↦ iterAdvectionOp A k g (γ s) :=
      funext ih
    rw [iteratedDeriv_succ, hcomp_eq, iterAdvectionOp_succ]
    have hk_diff := ((contDiff_iterAdvectionOp hA hg k).differentiable (by simp)) (γ t)
    exact (hasDerivAt_comp_integralCurve (φ := fun s _ ↦ γ s) (y₀ := 0) (hγ t) hk_diff).deriv

/-- Truncated exponential-integrator Taylor expansion with Lagrange remainder bound along a `C^∞`
integral curve `γ` starting at `γ 0 = y₀`. -/
theorem abs_comp_integralCurve_sub_taylor_le {A : Y → Y} {g : Y → ℝ} {γ : ℝ → Y}
    {y₀ : Y} {h M : ℝ} (hA : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ g) (hγ_cd : ContDiff ℝ ∞ γ)
    (hγ : ∀ t : ℝ, HasDerivAt γ (A (γ t)) t) (hγ₀ : γ 0 = y₀) (n : ℕ)
    (hM : ∀ s ∈ Set.uIcc (0 : ℝ) h, |iterAdvectionOp A (n + 1) g (γ s)| ≤ M) :
    |g (γ h) - ∑ k ∈ Finset.range (n + 1),
        (h ^ k / (k.factorial : ℝ)) * iterAdvectionOp A k g y₀| ≤
      M * |h| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hf_cd : ContDiff ℝ ∞ (fun s ↦ g (γ s)) := hg.comp hγ_cd
  rcases eq_or_ne h 0 with rfl | hh0
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 Set.left_mem_uIcc)
    simp [hγ₀, Finset.sum_range_succ']
  · have hcd_n1 : ContDiffOn ℝ (n + 1 : ℕ) (fun s ↦ g (γ s)) (Set.uIcc (0 : ℝ) h) :=
      (hf_cd.of_le (by simp)).contDiffOn
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := fun s ↦ g (γ s)) (x₀ := 0) (x := h) (n := n) hh0.symm hcd_n1
    have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) h) := uniqueDiffOn_uIcc hh0.symm
    have htay : taylorWithinEval (fun s ↦ g (γ s)) n (Set.uIcc (0 : ℝ) h) 0 h =
        ∑ k ∈ Finset.range (n + 1),
          (h ^ k / (k.factorial : ℝ)) * iterAdvectionOp A k g y₀ := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf_cd.contDiffAt.of_le (by simp))
        Set.left_mem_uIcc, sub_zero, smul_eq_mul,
        iteratedDeriv_comp_integralCurve hA hg hγ k 0, hγ₀, div_eq_inv_mul]
    rw [htay] at hrem
    rw [hrem, iteratedDeriv_comp_integralCurve hA hg hγ (n + 1) ξ, sub_zero,
      abs_div, abs_mul, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hM ξ (Set.uIoo_subset_uIcc_self hξ)) (pow_nonneg (abs_nonneg h) (n + 1)))
      (Nat.cast_nonneg _)

end DirectionalAdvection

section DirectionalAdvectionInner

/-- In a real Hilbert space, `advectionOp A g y = ⟪A y, ∇ g y⟫_ℝ` when `g` is differentiable
at `y`. -/
theorem advectionOp_eq_inner_gradient {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : Y → Y) {g : Y → ℝ} {y : Y} (hg : DifferentiableAt ℝ g y) :
    advectionOp A g y = inner ℝ (A y) (gradient g y) := by
  rw [advectionOp_apply, hg.hasGradientAt.fderiv_apply, real_inner_comm]

end DirectionalAdvectionInner

/-! ### Part 2: Koopman Pullback Propagators, Lie Splitting, and Strang Splitting -/

section KoopmanPullback

/-- Koopman pullback propagator `flowPullback φ h g z = g (φ h z)`. -/
def flowPullback {Z : Type*} (φ : ℝ → Z → Z) (h : ℝ) (g : Z → ℝ) (z : Z) : ℝ := g (φ h z)

lemma flowPullback_def {Z : Type*} (φ : ℝ → Z → Z) (h : ℝ) (g : Z → ℝ) :
    flowPullback φ h g = fun z ↦ g (φ h z) := rfl

@[simp, grind =] lemma flowPullback_apply {Z : Type*} (φ : ℝ → Z → Z) (h : ℝ) (g : Z → ℝ)
    (z : Z) : flowPullback φ h g z = g (φ h z) := rfl

/-- Additivity of `flowPullback φ h` in the observable. -/
theorem flowPullback_add {Z : Type*} (φ : ℝ → Z → Z) (h : ℝ) (g₁ g₂ : Z → ℝ) (z : Z) :
    flowPullback φ h (g₁ + g₂) z = flowPullback φ h g₁ z + flowPullback φ h g₂ z := rfl

/-- Scalar homogeneity of `flowPullback φ h` in the observable. -/
theorem flowPullback_smul {Z : Type*} (φ : ℝ → Z → Z) (h c : ℝ) (g : Z → ℝ) (z : Z) :
    flowPullback φ h (c • g) z = c * flowPullback φ h g z := rfl

/-- Exact composition-reversal identity for Koopman pullback operators. -/
theorem flowPullback_comp {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z) (h : ℝ) (g : Z → ℝ) (y₀ : Z) :
    flowPullback φ₁ h (flowPullback φ₂ h g) y₀ = g ((φ₂ h ∘ φ₁ h) y₀) := rfl

/-- Multi-stage $m$-step splitting Koopman pullback propagator. -/
def multiStagePullback {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z) (stages : List (ℝ × ℝ))
    (h : ℝ) (g : Z → ℝ) : Z → ℝ :=
  stages.foldr (fun ab acc ↦ flowPullback φ₁ (ab.1 * h) (flowPullback φ₂ (ab.2 * h) acc)) g

lemma multiStagePullback_def {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z) (stages : List (ℝ × ℝ))
    (h : ℝ) (g : Z → ℝ) :
    multiStagePullback φ₁ φ₂ stages h g =
      stages.foldr (fun ab acc ↦ flowPullback φ₁ (ab.1 * h) (flowPullback φ₂ (ab.2 * h) acc)) g :=
  rfl

@[simp, grind =] lemma multiStagePullback_nil {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z) (h : ℝ)
    (g : Z → ℝ) : multiStagePullback φ₁ φ₂ [] h g = g := rfl

@[simp, grind =] lemma multiStagePullback_cons {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z)
    (ab : ℝ × ℝ) (stages : List (ℝ × ℝ)) (h : ℝ) (g : Z → ℝ) :
    multiStagePullback φ₁ φ₂ (ab :: stages) h g =
      flowPullback φ₁ (ab.1 * h) (flowPullback φ₂ (ab.2 * h)
        (multiStagePullback φ₁ φ₂ stages h g)) := rfl

/-- Exact composition-reversal identity for `multiStagePullback`. -/
theorem multiStagePullback_eq_comp {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z)
    (stages : List (ℝ × ℝ)) (h : ℝ) (g : Z → ℝ) (y₀ : Z) :
    multiStagePullback φ₁ φ₂ stages h g y₀ =
      g (stages.foldl (fun z ab ↦ φ₂ (ab.2 * h) (φ₁ (ab.1 * h) z)) y₀) := by
  induction stages generalizing y₀ with
  | nil => rfl
  | cons ab rest ih =>
    simp only [multiStagePullback_cons, flowPullback_apply, List.foldl_cons]
    exact ih (φ₂ (ab.2 * h) (φ₁ (ab.1 * h) y₀))

/-- List-foldr spatial composition version of `multiStagePullback_eq_comp`. -/
theorem multiStagePullback_eq_foldr {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z)
    (stages : List (ℝ × ℝ)) (h : ℝ) (g : Z → ℝ) (y₀ : Z) :
    multiStagePullback φ₁ φ₂ stages h g y₀ =
      g (stages.reverse.foldr (fun ab acc ↦ φ₂ (ab.2 * h) (φ₁ (ab.1 * h) acc)) y₀) := by
  rw [multiStagePullback_eq_comp, ← List.foldl_reverse]
  simp only [List.reverse_reverse, List.foldl_eq_foldr_reverse]

/-- Commuting flows induce commuting Koopman pullback propagators. -/
theorem flowPullback_comm_of_flow_comm {Z : Type*} {φ₁ φ₂ : ℝ → Z → Z} {h₁ h₂ : ℝ}
    (hcomm : ∀ z : Z, φ₂ h₂ (φ₁ h₁ z) = φ₁ h₁ (φ₂ h₂ z)) (g : Z → ℝ) (y₀ : Z) :
    flowPullback φ₁ h₁ (flowPullback φ₂ h₂ g) y₀ =
      flowPullback φ₂ h₂ (flowPullback φ₁ h₁ g) y₀ := by
  simp only [flowPullback_apply, hcomm]

/-- Non-commuting flow witness on `ℝ × ℝ`: exact flows `φ₁, φ₂` and combined flow `φ₁₂`
where both `flowPullback φ₂ h (flowPullback φ₁ h g) (0, 0) ≠ flowPullback φ₁₂ h g (0, 0)` and
`flowPullback φ₁ h (flowPullback φ₂ h g) (0, 0) ≠ flowPullback φ₂ h (flowPullback φ₁ h g) (0, 0)`
for all `h ≠ 0`. -/
theorem exists_flowPullback_noncomm_witness :
    ∃ (φ₁ φ₂ φ₁₂ : ℝ → (ℝ × ℝ) → ℝ × ℝ) (g : ℝ × ℝ → ℝ) (y₀ : ℝ × ℝ),
      (∀ t₁ t₂ z, φ₁ (t₁ + t₂) z = φ₁ t₁ (φ₁ t₂ z)) ∧
      (∀ t₁ t₂ z, φ₂ (t₁ + t₂) z = φ₂ t₁ (φ₂ t₂ z)) ∧
      (∀ t z, HasDerivAt (fun s ↦ φ₁ s z) (1, 0) t) ∧
      (∀ t z, HasDerivAt (fun s ↦ φ₂ s z) (0, (φ₂ t z).1) t) ∧
      (∀ t z, HasDerivAt (fun s ↦ φ₁₂ s z) (1, (φ₁₂ t z).1) t) ∧
      (∀ h : ℝ, h ≠ 0 →
        flowPullback φ₂ h (flowPullback φ₁ h g) y₀ ≠ flowPullback φ₁₂ h g y₀ ∧
        flowPullback φ₁ h (flowPullback φ₂ h g) y₀ ≠
          flowPullback φ₂ h (flowPullback φ₁ h g) y₀) := by
  let φ₁ : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun t z ↦ (z.1 + t, z.2)
  let φ₂ : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun t z ↦ (z.1, z.2 + t * z.1)
  let φ₁₂ : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun t z ↦ (z.1 + t, z.2 + t * z.1 + t ^ 2 / 2)
  let g : ℝ × ℝ → ℝ := fun z ↦ z.2
  refine ⟨φ₁, φ₂, φ₁₂, g, (0, 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ z; ext <;> dsimp [φ₁]; ring
  · intro t₁ t₂ z; ext <;> dsimp [φ₂]; ring
  · intro t z
    exact HasDerivAt.prodMk (by simpa using (hasDerivAt_id t).const_add z.1)
      (hasDerivAt_const t z.2)
  · intro t z
    exact HasDerivAt.prodMk (hasDerivAt_const t z.1)
      (by simpa using ((hasDerivAt_id t).mul_const z.1).const_add z.2)
  · intro t z
    have hx : HasDerivAt (fun s : ℝ ↦ z.1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add z.1
    have hy : HasDerivAt (fun s : ℝ ↦ z.2 + s * z.1 + s ^ 2 / 2) (z.1 + t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ z.2 + s * z.1) z.1 t := by
        simpa using ((hasDerivAt_id t).mul_const z.1).const_add z.2
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa [mul_comm] using ((hasDerivAt_id t).pow 2).div_const 2
      exact h1.fun_add h2
    exact HasDerivAt.prodMk hx hy
  · intro h hh0; have hsq : h ^ 2 ≠ 0 := pow_ne_zero 2 hh0
    simp only [flowPullback_apply, φ₁, φ₂, φ₁₂, g, zero_add, mul_zero, add_zero]
    exact ⟨fun hEq ↦ hsq (by linarith), fun hEq ↦ hsq (by linarith)⟩

/-- Symmetric Strang pullback propagator. -/
def strangPullback {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z) (h : ℝ) (g : Z → ℝ) : Z → ℝ :=
  flowPullback φ₁ (h / 2) (flowPullback φ₂ h (flowPullback φ₁ (h / 2) g))

lemma strangPullback_def {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z) (h : ℝ) (g : Z → ℝ) :
    strangPullback φ₁ φ₂ h g =
      flowPullback φ₁ (h / 2) (flowPullback φ₂ h (flowPullback φ₁ (h / 2) g)) := rfl

@[simp, grind =] lemma strangPullback_apply {Z : Type*} (φ₁ φ₂ : ℝ → Z → Z) (h : ℝ)
    (g : Z → ℝ) (y₀ : Z) :
    strangPullback φ₁ φ₂ h g y₀ = g (strangSplitStep φ₁ φ₂ h y₀) := by
  simp only [strangPullback, flowPullback_apply, strangSplitStep_apply]

end KoopmanPullback

end Papers.arxiv_2406_09941
