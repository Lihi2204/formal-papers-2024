module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.LocalConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Intended-Domain Non-Vacuity Witness (`arxiv-2404.14758`)

Constructs a concrete, genuine non-quadratic finite-sum minimization problem
`witnessProblem : FiniteSumProblem (Fin 2) (2 ^ 74 + 2 ^ 74)` on `ℝ²` (`n = 2 ^ 75` using
`Fin.addCases` so the large finite sum never unfolds in the kernel) with:
- two distinct component families `ψ₀(x) = (1/2) x₀² + x₁²` and
  `ψ₁(x) = (3/4) x₀² + (1/4)(1 - cos x₀) + (3/4) x₁² + (1/4)(1 - cos x₁)` (`κ = 2 > 1`, `L = 1`,
  `μ = 1`, `λ = 2`),
- a genuine non-exact approximate Hessian oracle `H_oracle x = (1 / 2 : ℝ) • P.hess x` (`α = 4`,
  `H_oracle 0 ≠ P.hess 0`),
- nontrivial initial point `x0 = (2 ^ (-85 : ℝ), 0) ≠ 0` inside `localNeighborhood P 0 (eps0 * eta)`
  and parameters `b = 1`, `s = 1`, `δ = 1 / 4`, `ε₀ = 1 / 256`,

and proves `witness_joint_nonvacuity`, showing that this single non-degenerate instance jointly
satisfies `theorem5_final_result` (Theorem 5, `\ref{final_result}`),
`theorem5_single_epoch_strong`, and `theorem6_global_convergence_strict`
(Theorem 6, `\ref{global_convergence}`).
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_14758

section SeparableQuadCos

/-- Smooth 1D quadratic-plus-cosine building block `a * t^2 + b * (1 - cos t)`. -/
noncomputable def quadCos1D (a b t : ℝ) : ℝ :=
  a * t ^ 2 + b * (1 - Real.cos t)

/-- Definitional unfolding of `quadCos1D`. -/
theorem quadCos1D_def (a b t : ℝ) :
    quadCos1D a b t = a * t ^ 2 + b * (1 - Real.cos t) := rfl

/-- Derivative formula `2 a t + b sin t` for `quadCos1D a b`. -/
lemma hasDerivAt_quadCos1D (a b t : ℝ) :
    HasDerivAt (quadCos1D a b) (2 * a * t + b * Real.sin t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s ^ 2) (2 * a * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul a using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ b * (1 - Real.cos s)) (b * Real.sin t) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul b using 1
    ring
  exact h1.add h2

/-- Smoothness (`ContDiff ℝ n`) of `quadCos1D a b`. -/
lemma contDiff_quadCos1D {n : WithTop ℕ∞} (a b : ℝ) : ContDiff ℝ n (quadCos1D a b) := by
  have heq : quadCos1D a b = fun t : ℝ ↦ a * t ^ 2 + b * (1 - Real.cos t) := rfl
  rw [heq]
  exact (contDiff_const.mul (contDiff_id.pow 2)).add
    (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos))

/-- Global convexity of `quadCos1D a b` when `|b| ≤ 2 a`. -/
lemma convexOn_quadCos1D {a b : ℝ} (hab : |b| ≤ 2 * a) :
    ConvexOn ℝ Set.univ (quadCos1D a b) := by
  let g' : ℝ → ℝ := fun t ↦ 2 * a * t + b * Real.sin t
  let g'' : ℝ → ℝ := fun t ↦ 2 * a + b * Real.cos t
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (contDiff_quadCos1D (n := (⊤ : ℕ∞)) a b).continuous.continuousOn
    (fun t _ ↦ (hasDerivAt_quadCos1D a b t).hasDerivWithinAt)
    (f'' := g'') (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · have hd : HasDerivAt g' (g'' t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * a * s) (2 * a) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * a)
      have h2 : HasDerivAt (fun s : ℝ ↦ b * Real.sin s) (b * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul b
      exact h1.add h2
    exact hd.hasDerivWithinAt
  · have hcos_abs : |b * Real.cos t| ≤ 2 * a := by
      rw [abs_mul]
      calc
        |b| * |Real.cos t| ≤ |b| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg b)
        _ = |b| := mul_one _
        _ ≤ 2 * a := hab
    linarith [(abs_le.mp hcos_abs).1]

/-- Coordinatewise separable quadratic-plus-cosine objective on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def quadCosSum {d : ℕ} (a b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, quadCos1D (a i) (b i) (x i)

/-- Definitional unfolding of `quadCosSum`. -/
theorem quadCosSum_def {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadCosSum a b x = ∑ i : Fin d, quadCos1D (a i) (b i) (x i) := rfl

/-- Smoothness (`ContDiff ℝ m`) of `quadCosSum a b`. -/
lemma contDiff_quadCosSum {d : ℕ} {m : WithTop ℕ∞} (a b : Fin d → ℝ) :
    ContDiff ℝ m (quadCosSum a b) := by
  have heq : quadCosSum a b = fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, quadCos1D (a i) (b i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x) := rfl
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    (contDiff_quadCos1D (a i) (b i)).comp (EuclideanSpace.proj i : _ →L[ℝ] ℝ).contDiff

/-- Global convexity of `quadCosSum a b` when `|b i| ≤ 2 a i` in every coordinate. -/
lemma convexOn_quadCosSum {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, |b i| ≤ 2 * a i) :
    ConvexOn ℝ Set.univ (quadCosSum a b) := by
  have heq : quadCosSum a b =
      ∑ i : Fin d, fun x : EuclideanSpace ℝ (Fin d) ↦ quadCos1D (a i) (b i) (x i) := by
    ext x
    simp [quadCosSum_def]
  rw [heq]
  refine Finset.sum_induction _ (fun g ↦ ConvexOn ℝ Set.univ g)
    (fun _ _ hf hg ↦ hf.add hg) (convexOn_const 0 convex_univ) fun i _ ↦ ?_
  exact (convexOn_quadCos1D (hab i)).comp_linearMap
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap

/-- Exact gradient vector field of `quadCosSum a b`. -/
noncomputable def gradQuadCosSum {d : ℕ} (a b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ 2 * a i * x i + b i * Real.sin (x i))

/-- Coordinate formula for `gradQuadCosSum`. -/
@[simp]
theorem gradQuadCosSum_apply {d : ℕ} (a b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradQuadCosSum a b x i = 2 * a i * x i + b i * Real.sin (x i) := rfl

/-- Exact gradient relation `HasGradientAt (quadCosSum a b) (gradQuadCosSum a b x) x`. -/
lemma hasGradientAt_quadCosSum {d : ℕ} (a b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadCosSum a b) (gradQuadCosSum a b x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin d, HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦ quadCos1D (a i) (b i) (z i))
      ((2 * a i * x i + b i * Real.sin (x i)) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := fun i ↦ by
    have hp := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt (x := x)
    exact (hasDerivAt_quadCos1D (a i) (b i) (x i)).comp_hasFDerivAt x hp
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, quadCos1D (a i) (b i) (z i))
      (∑ i : Fin d, (2 * a i * x i + b i * Real.sin (x i)) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  change HasFDerivAt (quadCosSum a b) _ x at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, mul_comm]

/-- Identification of `gradient (quadCosSum a b) x` with `gradQuadCosSum a b x`. -/
theorem gradient_quadCosSum {d : ℕ} (a b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (quadCosSum a b) x = gradQuadCosSum a b x :=
  (hasGradientAt_quadCosSum a b x).gradient

/-- `L`-Lipschitz gradient continuity of `quadCosSum a b` when `2 |a i| + |b i| ≤ L`. -/
lemma hasLipschitzGrad_quadCosSum {d : ℕ} {a b : Fin d → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ i : Fin d, 2 * |a i| + |b i| ≤ L) :
    TauCeti.HasLipschitzGrad L (quadCosSum a b) (gradient (quadCosSum a b)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL0, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_quadCosSum]
    exact (hasGradientAt_quadCosSum a b x).hasFDerivAt
  · rw [gradient_quadCosSum, gradient_quadCosSum]
    have hsq : ‖gradQuadCosSum a b x - gradQuadCosSum a b y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : ‖gradQuadCosSum a b x i - gradQuadCosSum a b y i‖ ≤ L * ‖x i - y i‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have heq : (2 * a i * x i + b i * Real.sin (x i)) -
            (2 * a i * y i + b i * Real.sin (y i)) =
            2 * a i * (x i - y i) + b i * (Real.sin (x i) - Real.sin (y i)) := by ring
        rw [gradQuadCosSum_apply, gradQuadCosSum_apply, heq]
        calc
          |2 * a i * (x i - y i) + b i * (Real.sin (x i) - Real.sin (y i))|
              ≤ |2 * a i * (x i - y i)| + |b i * (Real.sin (x i) - Real.sin (y i))| :=
                abs_add_le _ _
          _ = 2 * |a i| * |x i - y i| + |b i| * |Real.sin (x i) - Real.sin (y i)| := by
                simp [abs_mul]
          _ ≤ 2 * |a i| * |x i - y i| + |b i| * |x i - y i| :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left
                  (Real.abs_sin_sub_sin_le (x i) (y i)) (abs_nonneg _))
          _ = (2 * |a i| + |b i|) * |x i - y i| := by ring
          _ ≤ L * |x i - y i| := mul_le_mul_of_nonneg_right (hL i) (abs_nonneg _)
      have hsq_i := pow_le_pow_left₀ (norm_nonneg _) hcoord 2
      simpa only [PiLp.sub_apply, mul_pow] using hsq_i
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _))).mp hsq

/-- `m`-strong convexity of `quadCosSum a b` when `m ≤ 2 a i - |b i|`. -/
lemma strongConvexOn_quadCosSum {d : ℕ} {a b : Fin d → ℝ} {m : ℝ}
    (hm : ∀ i : Fin d, m ≤ 2 * a i - |b i|) :
    StrongConvexOn Set.univ m (quadCosSum a b) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ quadCosSum a b x - m / 2 * ‖x‖ ^ 2) =
      quadCosSum (fun i ↦ a i - m / 2) b := by
    ext x
    rw [quadCosSum_def, quadCosSum_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [quadCos1D_def, Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  refine convexOn_quadCosSum fun i ↦ ?_
  linarith [hm i]

/-- Origin `0` is a global minimizer of `quadCosSum a b` when `|b i| ≤ 2 a i`. -/
lemma isMinOn_quadCosSum_zero {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, |b i| ≤ 2 * a i) :
    IsMinOn (quadCosSum a b) Set.univ 0 := by
  intro x _
  have hg0 : gradQuadCosSum a b 0 = 0 := by
    ext i
    simp
  have hconv := convexOn_quadCosSum hab
  have hfd := (hasGradientAt_quadCosSum a b 0).hasFDerivAt
  rw [hg0, map_zero, ← map_zero (innerSL ℝ)] at hfd
  have hle := hconv.add_inner_le_of_hasFDerivAt
    (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) hfd x
  simpa using hle

/-- Explicit continuous linear Hessian operator for `quadCosSum a b`. -/
noncomputable def hessQuadCosSum {d : ℕ} (a b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, ((2 * a i + b i * Real.cos (x i)) •
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single i (1 : ℝ))

/-- Coordinate formula for `hessQuadCosSum a b x u`. -/
lemma hessQuadCosSum_apply {d : ℕ} (a b : Fin d → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    hessQuadCosSum a b x u j = (2 * a j + b j * Real.cos (x j)) * u j := by
  simp [hessQuadCosSum, Finset.sum_apply, Pi.single_apply]

/-- Identification of `TauCeti.hessianOperator (quadCosSum a b) x` with `hessQuadCosSum`. -/
lemma hessianOperator_quadCosSum {d : ℕ} (a b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.hessianOperator (quadCosSum a b) x = hessQuadCosSum a b x := by
  rw [← TauCeti.fderiv_gradient]
  have hgrad_eq : gradient (quadCosSum a b) = fun z : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, (2 * a i * z i + b i * Real.sin (z i)) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext z j
    rw [gradient_quadCosSum, gradQuadCosSum_apply]
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hgrad_eq]
  have hterm : ∀ i : Fin d, HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        (2 * a i * z i + b i * Real.sin (z i)) • EuclideanSpace.single i (1 : ℝ))
      (((2 * a i + b i * Real.cos (x i)) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single i (1 : ℝ))) x := fun i ↦ by
    have hp := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt (x := x)
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * a i * s + b i * Real.sin s)
        (2 * a i + b i * Real.cos (x i)) (x i) := by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * a i * s) (2 * a i) (x i) := by
        simpa using (hasDerivAt_id (x i)).const_mul (2 * a i)
      have hb : HasDerivAt (fun s : ℝ ↦ b i * Real.sin s) (b i * Real.cos (x i)) (x i) :=
        (Real.hasDerivAt_sin (x i)).const_mul (b i)
      exact ha.add hb
    have hcomp := (h1.comp_hasFDerivAt x hp).smul_const (EuclideanSpace.single i (1 : ℝ))
    exact hcomp
  exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).fderiv

/-- `L`-Lipschitz Hessian operator bound for `quadCosSum a b` when `|b i| ≤ L`. -/
lemma hessian_lip_quadCosSum {d : ℕ} {a b : Fin d → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ i : Fin d, |b i| ≤ L) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖TauCeti.hessianOperator (quadCosSum a b) x -
      TauCeti.hessianOperator (quadCosSum a b) y‖ ≤ L * ‖x - y‖ := by
  rw [hessianOperator_quadCosSum, hessianOperator_quadCosSum]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL0 (norm_nonneg _)) fun u ↦ ?_
  have hsq : ‖(hessQuadCosSum a b x - hessQuadCosSum a b y) u‖ ^ 2 ≤
      (L * ‖x - y‖ * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2 (x := u), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : ‖((hessQuadCosSum a b x - hessQuadCosSum a b y) u) j‖ ≤
        L * ‖x - y‖ * ‖u j‖ := by
      simp only [sub_apply, PiLp.sub_apply, hessQuadCosSum_apply]
      have heq : (2 * a j + b j * Real.cos (x j)) * u j -
          (2 * a j + b j * Real.cos (y j)) * u j =
          b j * (Real.cos (x j) - Real.cos (y j)) * u j := by ring
      rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have hcos : |Real.cos (x j) - Real.cos (y j)| ≤ ‖x - y‖ := by
        calc
          |Real.cos (x j) - Real.cos (y j)| ≤ |x j - y j| := Real.abs_cos_sub_cos_le _ _
          _ = ‖(x - y) j‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖x - y‖ := PiLp.norm_apply_le _ j
      have hfac : |b j| * |Real.cos (x j) - Real.cos (y j)| ≤ L * ‖x - y‖ :=
        mul_le_mul (hL j) hcos (abs_nonneg _) hL0
      exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    have hsq_j := pow_le_pow_left₀ (norm_nonneg _) hj 2
    simpa only [mul_pow] using hsq_j
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hL0 (norm_nonneg _))
    (norm_nonneg _))).mp hsq

end SeparableQuadCos

section NonvacuityInstance

/-- Half the large finite-sum size (`k = 2 ^ 74`, so `N = k + k = 2 ^ 75`). -/
def witnessHalfSize : ℕ := 2 ^ 74

/-- Total finite-sum size `N = 2 ^ 75`, kept symbolic via `Fin.addCases`. -/
abbrev witnessSize : ℕ := witnessHalfSize + witnessHalfSize

/-- Positivity of `witnessSize = 2 ^ 75`. -/
instance instNeZeroWitnessSize : NeZero witnessSize :=
  ⟨by dsimp [witnessSize, witnessHalfSize]; positivity⟩

/-- First component family `ψ₀(x) = (1 / 2) x₀² + x₁²`. -/
noncomputable def witnessCompZero : EuclideanSpace ℝ (Fin 2) → ℝ :=
  quadCosSum ![1 / 2, 1] ![0, 0]

/-- Second component family
`ψ₁(x) = (3 / 4) x₀² + (1 / 4)(1 - cos x₀) + (3 / 4) x₁² + (1 / 4)(1 - cos x₁)`. -/
noncomputable def witnessCompOne : EuclideanSpace ℝ (Fin 2) → ℝ :=
  quadCosSum ![3 / 4, 3 / 4] ![1 / 4, 1 / 4]

/-- Component family tuple on `Fin witnessSize`, kept opaque to `Finset.sum` defeq checks. -/
noncomputable def witnessPsi : Fin witnessSize → EuclideanSpace ℝ (Fin 2) → ℝ :=
  Fin.addCases (fun _ ↦ witnessCompZero) (fun _ ↦ witnessCompOne)

private lemma witness_avg_eq (x : EuclideanSpace ℝ (Fin 2)) :
    (witnessSize : ℝ)⁻¹ * ∑ i : Fin witnessSize, witnessPsi i x =
      quadCosSum ![5 / 8, 7 / 8] ![1 / 8, 1 / 8] x := by
  have hsum :
      ∑ i : Fin witnessSize, witnessPsi i x =
        (witnessHalfSize : ℝ) * (witnessCompZero x + witnessCompOne x) := by
    dsimp only [witnessPsi]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    ring
  have hk0 : (witnessHalfSize : ℝ) ≠ 0 := by
    dsimp [witnessHalfSize]
    positivity
  have hN : (witnessSize : ℝ) = 2 * (witnessHalfSize : ℝ) := by
    dsimp [witnessSize]
    push_cast
    ring
  rw [hsum, hN]
  have hhalf : (2 * (witnessHalfSize : ℝ))⁻¹ *
      ((witnessHalfSize : ℝ) * (witnessCompZero x + witnessCompOne x)) =
      (1 / 2 : ℝ) * (witnessCompZero x + witnessCompOne x) := by
    field_simp
  rw [hhalf]
  simp only [witnessCompZero, witnessCompOne, quadCosSum_def, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, quadCos1D_def]
  ring

/-- Concrete non-quadratic 2D finite-sum problem of size `2 ^ 75` (`μ = 1, λ = 2, κ = 2, L = 1`).
-/
noncomputable def witnessProblem : FiniteSumProblem (Fin 2) witnessSize where
  ψ := witnessPsi
  lam := 2
  mu := 1
  L := 1
  hlam_nn := by norm_num
  hmu_pos := by norm_num
  hL_pos := by norm_num
  ψ_convex := fun i ↦ by
    cases i using Fin.addCases with
    | left _ =>
      dsimp only [witnessPsi]
      simp only [Fin.addCases_left]
      exact convexOn_quadCosSum fun j ↦ by fin_cases j <;> norm_num
    | right _ =>
      dsimp only [witnessPsi]
      simp only [Fin.addCases_right]
      exact convexOn_quadCosSum fun j ↦ by fin_cases j <;> norm_num
  ψ_smooth := fun i ↦ by
    cases i using Fin.addCases with
    | left _ =>
      dsimp only [witnessPsi]
      simp only [Fin.addCases_left]
      exact hasLipschitzGrad_quadCosSum (by norm_num) fun j ↦ by fin_cases j <;> norm_num
    | right _ =>
      dsimp only [witnessPsi]
      simp only [Fin.addCases_right]
      exact hasLipschitzGrad_quadCosSum (by norm_num) fun j ↦ by fin_cases j <;> norm_num
  f_contDiff := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (witnessSize : ℝ)⁻¹ * ∑ i : Fin witnessSize, witnessPsi i x) =
        quadCosSum ![5 / 8, 7 / 8] ![1 / 8, 1 / 8] := funext witness_avg_eq
    rw [heq]
    exact contDiff_quadCosSum _ _
  f_strongConvex := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (witnessSize : ℝ)⁻¹ * ∑ i : Fin witnessSize, witnessPsi i x) =
        quadCosSum ![5 / 8, 7 / 8] ![1 / 8, 1 / 8] := funext witness_avg_eq
    rw [heq]
    exact strongConvexOn_quadCosSum fun j ↦ by fin_cases j <;> norm_num
  hessian_lip := fun x y ↦ by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (witnessSize : ℝ)⁻¹ * ∑ i : Fin witnessSize, witnessPsi i z) =
        quadCosSum ![5 / 8, 7 / 8] ![1 / 8, 1 / 8] := funext witness_avg_eq
    rw [heq]
    exact hessian_lip_quadCosSum (by norm_num) (fun j ↦ by fin_cases j <;> norm_num) x y

/-- Closed-form expression for the average objective of `witnessProblem`. -/
lemma witnessProblem_obj_eq :
    witnessProblem.obj = quadCosSum ![5 / 8, 7 / 8] ![1 / 8, 1 / 8] := by
  ext x
  rw [FiniteSumProblem.obj_def]
  exact witness_avg_eq x

/-- The origin `0` is the global minimizer of `witnessProblem.obj`. -/
lemma witnessProblem_isMinOn_zero : IsMinOn witnessProblem.obj Set.univ 0 := by
  rw [witnessProblem_obj_eq]
  exact isMinOn_quadCosSum_zero fun j ↦ by fin_cases j <;> norm_num

/-- Condition number `witnessProblem.kappa = 2`. -/
lemma witnessProblem_kappa : witnessProblem.kappa = 2 := by
  rw [FiniteSumProblem.kappa_def]
  change (2 : ℝ) / 1 = 2
  norm_num

/-- Non-exact `4`-approximate Hessian oracle `(1 / 2) • ∇²f(x)`. -/
noncomputable def witnessOracle (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • witnessProblem.hess x

/-- `witnessOracle` satisfies `IsHessianApprox witnessProblem 4` at every point `x`. -/
lemma witnessOracle_isHessianApprox (x : EuclideanSpace ℝ (Fin 2)) :
    IsHessianApprox witnessProblem 4 x (witnessOracle x) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, (witnessProblem.isSymm_hess x).smul (1 / 2 : ℝ), ?_, ?_⟩
  · rw [hsqrt4]
    exact le_rfl
  · rw [hsqrt4, witnessOracle, Matrix.le_iff, ← sub_smul]
    exact (witnessProblem.posDef_hess x).posSemidef.smul (by norm_num)

/-- `witnessOracle x` is strictly distinct from the exact Hessian `witnessProblem.hess x`. -/
lemma witnessOracle_ne_hess (x : EuclideanSpace ℝ (Fin 2)) :
    witnessOracle x ≠ witnessProblem.hess x := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  dsimp [witnessOracle] at h00
  have hpos : 0 < witnessProblem.hess x 0 0 := (witnessProblem.posDef_hess x).diag_pos (i := 0)
  linarith

/-- Nonzero initial iterate `x₀ = (2 ^ (-85 : ℝ), 0)` inside the local neighborhood. -/
noncomputable def witnessX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((2 : ℝ) ^ (85 : ℕ))⁻¹, 0]

/-- The initial iterate `witnessX0` is nonzero (`witnessX0 ≠ 0`). -/
lemma witnessX0_ne_zero : witnessX0 ≠ 0 := by
  intro heq
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
  simp only [witnessX0, WithLp.ofLp_toLp, Matrix.cons_val_zero, PiLp.zero_apply] at h0
  norm_num at h0

private lemma exp_30_gt_two_pow_40 : (2 : ℝ) ^ 40 < Real.exp 30 := by
  have he1 : 2.7 < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have he3 : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hpow]
    have h1 : (2 : ℝ) ^ 4 < (2.7 : ℝ) ^ 3 := by norm_num
    exact h1.trans (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
  have hpow30 : Real.exp 30 = Real.exp 3 ^ 10 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hpow40 : (2 : ℝ) ^ 40 = ((2 : ℝ) ^ 4) ^ 10 := by norm_num
  rw [hpow30, hpow40]
  exact pow_lt_pow_left₀ he3 (by positivity) (by norm_num)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have he1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) (he1.trans_eq (by norm_num : (4 : ℝ) = 2 ^ 2))
    rwa [Real.log_exp] at hlt
  rw [Real.log_pow, Nat.cast_ofNat] at h2
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have hlt := Real.log_lt_log (by norm_num) h
  rwa [Real.log_exp] at hlt

/-- **Joint Non-Vacuity Theorem**: on the genuine non-quadratic `2 ^ 75`-sum problem
`witnessProblem` (`κ = 2`, `α = 4`, non-exact Hessian oracle `witnessOracle`, `b = 1`, `s = 1`,
`δ = 1 / 4`, `ε₀ = 1 / 256`, `x0 = witnessX0 ≠ 0`), ALL hypotheses of `theorem5_final_result`,
`theorem5_single_epoch_strong`, and `theorem6_global_convergence_strict` are simultaneously
satisfied, yielding explicit high-probability and global strict contraction guarantees. -/
theorem witness_joint_nonvacuity :
    let P := witnessProblem
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let b : ℕ := 1
    let tMax : ℕ := witnessSize / b
    let s : ℕ := 1
    let alpha : ℝ := 4
    let eps0 : ℝ := 1 / 256
    let delta : ℝ := 1 / 4
    let eta : ℝ := (b : ℝ) * Real.sqrt alpha *
      (32 * Real.log ((witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa))) / (witnessSize : ℝ)
    let c3 : ℝ := 6 * Real.exp 2 * 1280 * 32 ^ 2
    witnessX0 ≠ xStar ∧
      witnessOracle 0 ≠ P.hess 0 ∧
      1 - 2 * delta ≤
        (multiEpochMeasure witnessSize b tMax s).real
          {ω : MultiEpochSample witnessSize b tMax s |
            P.obj (outerIterate P witnessOracle b eta tMax s witnessX0 ω s) - P.obj xStar ≤
              (c3 * P.kappa * alpha ^ 2 *
                (Real.log ((witnessSize : ℝ) * max (s : ℝ) 1 / delta)) ^ 3 /
                  (witnessSize : ℝ)) ^ s *
                (P.obj witnessX0 - P.obj xStar)} ∧
      1 - (23 / 24 : ℝ) * delta ≤
        (epochMeasure witnessSize b tMax).real
          {ω : EpochSample witnessSize b tMax |
            P.obj (innerIterate P (witnessOracle witnessX0) eta witnessX0 ω tMax) -
                P.obj xStar ≤
              (c3 * P.kappa * alpha ^ 2 *
                (Real.log ((witnessSize : ℝ) / delta)) ^ 3 / (witnessSize : ℝ)) *
                (P.obj witnessX0 - P.obj xStar) ∧
            innerIterate P (witnessOracle witnessX0) eta witnessX0 ω tMax ∈
              localNeighborhood P xStar (eps0 * eta)} ∧
      (∃ rho'' < 1,
        ∫ ω : EpochSample witnessSize b (witnessSize / b),
            (P.obj (innerIterate P (witnessOracle witnessX0)
              (min (1 / (2 * P.kappa * Real.sqrt alpha))
                ((b : ℝ) / (8 * P.kappa ^ 3 * alpha ^ ((3 : ℝ) / 2))))
              witnessX0 ω (witnessSize / b)) - P.obj xStar)
              ∂(epochMeasure witnessSize b (witnessSize / b)) <
          rho'' * (P.obj witnessX0 - P.obj xStar)) := by
  intro P xStar b tMax s alpha eps0 delta eta c3
  have hxStar : IsMinOn P.obj Set.univ xStar := witnessProblem_isMinOn_zero
  have hb : 0 < b := Nat.one_pos
  have hbn : b ≤ witnessSize := by
    have h1 : 1 ≤ witnessHalfSize := Nat.one_le_two_pow
    exact h1.trans (Nat.le_add_right _ _)
  have htMax_eq : tMax = witnessSize / b := rfl
  have hN_eq : (witnessSize : ℝ) = (2 : ℝ) ^ 75 := by
    dsimp [witnessSize, witnessHalfSize]
    norm_num
  have hκ : P.kappa = 2 := witnessProblem_kappa
  have hH_all : ∀ x ∈ localNeighborhood P xStar (eps0 * eta),
      IsHessianApprox P alpha x (witnessOracle x) := fun x _ ↦
    witnessOracle_isHessianApprox x
  have heps0 : 0 ≤ eps0 := by dsimp [eps0]; norm_num
  have hsqrt4 : Real.sqrt alpha = 2 := by
    dsimp [alpha]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha) := by
    have he1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
    have he2 : Real.exp 2 < 8 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    rw [hsqrt4]
    dsimp [eps0]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hδ0 : 0 < delta := by dsimp [delta]; norm_num
  have hδ1 : delta ≤ 1 := by dsimp [delta]; norm_num
  have hn_thm5 : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
      (Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
        max (s : ℝ) 1 / delta)) ^ 7 < (witnessSize : ℝ) := by
    have hmax1 : max (s : ℝ) 1 = 1 := by dsimp [s]; norm_num
    have harg_lt : 2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
        max (s : ℝ) 1 / delta < (2 : ℝ) ^ 40 := by
      rw [hmax1, hκ]
      dsimp [alpha, delta]
      norm_num
    have harg_ge1 : (1 : ℝ) ≤ 2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
        max (s : ℝ) 1 / delta := by
      rw [hmax1, hκ]
      dsimp [alpha, delta]
      norm_num
    have hlog_lt : Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
        max (s : ℝ) 1 / delta) < 30 := by
      rw [← Real.log_exp 30]
      exact Real.log_lt_log (by linarith) (harg_lt.trans exp_30_gt_two_pow_40)
    have hlog_nn : 0 ≤ Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
        max (s : ℝ) 1 / delta) := Real.log_nonneg harg_ge1
    have hpow7 : (Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
        max (s : ℝ) 1 / delta)) ^ 7 < (30 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ hlog_lt hlog_nn (by norm_num)
    have hc1_lt : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * (30 : ℝ) ^ 7 <
        (witnessSize : ℝ) := by
      rw [hκ, hN_eq]
      dsimp [alpha]
      norm_num
    have hmul := mul_lt_mul_of_pos_left hpow7
      (by positivity : 0 < (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2)
    exact hmul.trans hc1_lt
  have hb_thm5 : (b : ℝ) < min
      ((witnessSize : ℝ) / (128 * alpha *
        Real.log ((witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa))))
      ((witnessSize : ℝ) / (500 *
        (Real.log ((witnessSize : ℝ) * max (s : ℝ) 1 / delta)) ^ 3)) := by
    have hlog_n_lt : Real.log ((witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa)) < 69 := by
      have heq : (witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa) = (2 : ℝ) ^ 69 := by
        rw [hN_eq, hκ]; dsimp [alpha]; norm_num
      rw [heq, Real.log_pow, Nat.cast_ofNat]
      linarith [log_two_lt_one]
    have hlog_n_pos : 0 < Real.log ((witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa)) := by
      have heq : (witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa) = (2 : ℝ) ^ 69 := by
        rw [hN_eq, hκ]; dsimp [alpha]; norm_num
      rw [heq, Real.log_pow, Nat.cast_ofNat]
      linarith [log_two_gt_half]
    have hlog_d_lt : Real.log ((witnessSize : ℝ) * max (s : ℝ) 1 / delta) < 77 := by
      have hmax1 : max (s : ℝ) 1 = 1 := by dsimp [s]; norm_num
      have heq : (witnessSize : ℝ) * max (s : ℝ) 1 / delta = (2 : ℝ) ^ 77 := by
        rw [hmax1, hN_eq]; dsimp [delta]; norm_num
      rw [heq, Real.log_pow, Nat.cast_ofNat]
      linarith [log_two_lt_one]
    have hlog_d_pos : 0 < Real.log ((witnessSize : ℝ) * max (s : ℝ) 1 / delta) := by
      have hmax1 : max (s : ℝ) 1 = 1 := by dsimp [s]; norm_num
      have heq : (witnessSize : ℝ) * max (s : ℝ) 1 / delta = (2 : ℝ) ^ 77 := by
        rw [hmax1, hN_eq]; dsimp [delta]; norm_num
      rw [heq, Real.log_pow, Nat.cast_ofNat]
      linarith [log_two_gt_half]
    refine lt_min ?_ ?_
    · rw [lt_div_iff₀ (by positivity)]
      have h1 : (b : ℝ) * (128 * alpha *
          Real.log ((witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa))) < 1 * (128 * 4 * 69) := by
        dsimp [b, alpha]
        nlinarith
      linarith [show (1 : ℝ) * (128 * 4 * 69) < (witnessSize : ℝ) by rw [hN_eq]; norm_num]
    · rw [lt_div_iff₀ (by positivity)]
      have hpow3 : (Real.log ((witnessSize : ℝ) * max (s : ℝ) 1 / delta)) ^ 3 < (77 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hlog_d_lt hlog_d_pos.le (by norm_num)
      have h1 : (b : ℝ) * (500 *
          (Real.log ((witnessSize : ℝ) * max (s : ℝ) 1 / delta)) ^ 3) <
          1 * (500 * 77 ^ 3) := by
        dsimp [b]
        nlinarith
      linarith [show (1 : ℝ) * (500 * 77 ^ 3) < (witnessSize : ℝ) by rw [hN_eq]; norm_num]
  have hx0 : witnessX0 ∈ localNeighborhood P xStar (eps0 * eta) := by
    rw [mem_localNeighborhood_iff]
    have hnorm_x0 : ‖witnessX0‖ = ((2 : ℝ) ^ (85 : ℕ))⁻¹ := by
      have hsq : ‖witnessX0‖ ^ 2 = (((2 : ℝ) ^ (85 : ℕ))⁻¹) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [witnessX0]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hloc_le :
        P.localNorm xStar (witnessX0 - xStar) ≤ Real.sqrt 2 * ((2 : ℝ) ^ (85 : ℕ))⁻¹ := by
      have h1 := P.localNorm_le_sqrt_lam_mul_norm xStar (witnessX0 - xStar)
      simpa only [xStar, sub_zero, show P.lam = 2 from rfl, hnorm_x0] using h1
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hloc_lt : P.localNorm xStar (witnessX0 - xStar) < ((2 : ℝ) ^ (84 : ℕ))⁻¹ := by
      have h1 : Real.sqrt 2 * ((2 : ℝ) ^ (85 : ℕ))⁻¹ < 2 * ((2 : ℝ) ^ (85 : ℕ))⁻¹ :=
        mul_lt_mul_of_pos_right hsqrt2_lt (by positivity)
      exact hloc_le.trans_lt (h1.trans_eq (by norm_num))
    have hη_lb : (32 * (2 : ℝ)⁻¹) / (2 : ℝ) ^ 75 <
        (b : ℝ) * Real.sqrt alpha *
          (32 * Real.log ((witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa))) / (witnessSize : ℝ) := by
      have heq_arg : (witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa) = (2 : ℝ) ^ 69 := by
        rw [hN_eq, hκ]; dsimp [alpha]; norm_num
      rw [heq_arg, Real.log_pow, hsqrt4, hN_eq]
      dsimp [b]
      push_cast
      refine div_lt_div_of_pos_right ?_ (by positivity)
      linarith [log_two_gt_half]
    have heps_eta_lb : (P.mu ^ ((3 : ℝ) / 2) / P.L) * (eps0 * eta) > ((2 : ℝ) ^ (84 : ℕ))⁻¹ := by
      have hmu1 : P.mu ^ ((3 : ℝ) / 2) / P.L = 1 := by
        change (1 : ℝ) ^ ((3 : ℝ) / 2) / 1 = 1
        simp
      rw [hmu1, one_mul]
      dsimp [eps0]
      have h1 : (1 / 256 : ℝ) * ((32 * (2 : ℝ)⁻¹) / (2 : ℝ) ^ 75) < (1 / 256 : ℝ) * eta :=
        mul_lt_mul_of_pos_left hη_lb (by norm_num)
      have h2 : ((2 : ℝ) ^ (84 : ℕ))⁻¹ < (1 / 256 : ℝ) * ((32 * (2 : ℝ)⁻¹) / (2 : ℝ) ^ 75) := by
        norm_num
      exact h2.trans h1
    exact hloc_lt.trans heps_eta_lb
  have hn_thm5_s : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
      (Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 / delta)) ^ 7 <
      (witnessSize : ℝ) := by
    have hmax1 : max (s : ℝ) 1 = 1 := by dsimp [s]; norm_num
    simpa only [hmax1, mul_one] using hn_thm5
  have hb_thm5_s : (b : ℝ) < min
      ((witnessSize : ℝ) / (128 * alpha *
        Real.log ((witnessSize : ℝ) / (2 * alpha ^ 2 * P.kappa))))
      ((witnessSize : ℝ) / (500 * (Real.log ((witnessSize : ℝ) / delta)) ^ 3)) := by
    have hmax1 : max (s : ℝ) 1 = 1 := by dsimp [s]; norm_num
    simpa only [hmax1, mul_one] using hb_thm5
  have h5_final := theorem5_final_result P witnessOracle hxStar hb htMax_eq hH_all heps0 heps
    hδ0 hδ1 hn_thm5 hb_thm5 rfl hx0
  have h5_single := theorem5_single_epoch_strong P (eta := eta) hxStar hb htMax_eq
    (hH_all witnessX0 hx0) heps0 heps hδ0 hδ1 hn_thm5_s hb_thm5_s rfl hx0
  have h6_global := theorem6_global_convergence_strict P hxStar witnessX0_ne_zero hb hbn
    (hH_all witnessX0 hx0)
  exact ⟨witnessX0_ne_zero, witnessOracle_ne_hess 0, h5_final, h5_single, h6_global⟩

end NonvacuityInstance

end Papers.arxiv_2404_14758
