module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Antoine P. Leeman, Franca
   Hoffmann, "Convex Constrained Controller Synthesis for Evolution Equations",
   arXiv:2410.02658, https://arxiv.org/abs/2410.02658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Real 2D Fourier Basis Implementation and Quadratic Program Reduction

This module formalizes under standard Lean axioms the spatial kernel implementation, real 2D
Fourier basis expansion, exact convolution reduction, and finite-dimensional quadratic program
formulation for integral evolution equations with point-evaluated actuators.

## Main declarations

- `Papers.arxiv_2410_02658.Plane2`, `Papers.arxiv_2410_02658.cosineBumpKernel`,
  `Papers.arxiv_2410_02658.actuatorProfile`, and `Papers.arxiv_2410_02658.actuatorEval`:
  spatial plane $\mathbb{R}^2$, radial cosine-bump scattering kernel $a(z)$, translated actuator
  profiles $b(l, z)$, point evaluation, and disturbance-slice minimization
  (`disturbanceSliceMinimizer_minimizes_totalCost`).
- `Papers.arxiv_2410_02658.realFourierBasis2D`, `Papers.arxiv_2410_02658.fourierKappa`,
  `Papers.arxiv_2410_02658.IsActiveFourierMode`, and `Papers.arxiv_2410_02658.fourierCoeff2D`:
  real 2D Fourier basis $\varphi_{mni}$, multiplicity factor $\kappa_{mn} \in \{1, 2, 4\}$,
  active-mode predicate, and 2D Fourier coefficient functional.
- `Papers.arxiv_2410_02658.realFourierBasis2D_orthogonal`,
  `Papers.arxiv_2410_02658.realFourierBasis2D_sq_integral`,
  `Papers.arxiv_2410_02658.fourierCoeff2D_finiteSum`, and
  `Papers.arxiv_2410_02658.realFourierBasis2D_parseval_finiteSum`: 2D orthogonality, squared
  $L^2$ norms $\lambda_1 \lambda_2 / \kappa_{mn}$, coefficient recovery, and Parseval identity
  (alongside unit-norm `normalizedFourierBasis2D`).
- `Papers.arxiv_2410_02658.fourierConvMatrix`,
  `Papers.arxiv_2410_02658.fourierBasis_sub_sum_eq`, and
  `Papers.arxiv_2410_02658.fourierBasis_conv_integral_eq`: the $4 \times 4$ shift matrix
  $\bar{A}_{mn}$, exact shifted-basis expansion, and exact 2D convolution integral formula.
- `Papers.arxiv_2410_02658.fourierSLPConstraintSet`, `Papers.arxiv_2410_02658.fourierQPCost`,
  and `Papers.arxiv_2410_02658.fourierL2QPCost`: affine Fourier SLP constraints and convex /
  strictly convex finite-dimensional quadratic objectives.

## Source correspondence

- Section 4 (`Control Implementation`, `arxiv.tex` lines 389–421): integral dynamics, actuator
  point evaluation, and disturbance-separable quadratic cost.
- Appendix B (`Implementation Details`, `arxiv.tex` lines 641–784): real 2D Fourier basis and
  $\kappa_{mn}$ (lines 660–683), bump kernel $a$ and actuator profiles $b$ (lines 688–703),
  shifted-basis initial constraint (lines 711–739), $4 \times 4$ matrix $\bar{A}_{mn}$ and
  convolution recursion (lines 740–770), and quadratic program reduction (lines 771–784).

## Formalization Notes

- In `arXiv:2410.02658` (Appendix B, lines 752–754 and eq. (2) on line 769), the 2D convolution
  integral on $[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$ is written with
  prefactor $4 \lambda_1 \lambda_2 \bar{A}_{mn}[i,:] \alpha_{mn}^{(t)}(\tilde z)$. Since active
  modes satisfy $\|\varphi_{mnl}\|_{L^2}^2 = \lambda_1 \lambda_2 / \kappa_{mn}$ ($= \lambda_1
  \lambda_2 / 4$ for $m, n \ge 1$) and inactive modes vanish, the exact integral weights mode $l$
  by $\lambda_1 \lambda_2 / \kappa_{mn}$ when active and $0$ otherwise
  (`fourierBasis_conv_integral_eq`), giving $(\lambda_1 \lambda_2 / 4) \bar{A}_{mn}
  \alpha_{mn}^{(t)}$ for $m, n \ge 1$ (`fourierBasis_conv_integral_interior_eq`); see
  `fourierBasis_conv_integral_ne_paper_factor` ($1/4 \ne 4$ at $\lambda_1 = \lambda_2 = 1$).
- Appendix B line 717 repeats $\cos\cos$ in the displayed cosine subtraction formula instead of
  $\cos\cos + \sin\sin$ (with minor subscript slips in lines 725–730); $\bar{A}_{mn}$ in lines
  757–762 matches the exact $\cos\cos + \sin\sin$ expansion (`fourierBasis_sub_sum_eq`).
- Appendix B line 778 treats $\varphi_{mni}$ as unit-norm and places $R |\vartheta_u^{(t)}|^2$
  inside $\sum_{m,n,i}$; unit $L^2$ norm holds for `normalizedFourierBasis2D`, and both unweighted
  `fourierQPCost` and exact $L^2$-weighted `fourierL2QPCost` are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2410_02658

open scoped Matrix

/-! ### Planar domain, cosine bump scattering kernel, and actuator profiles -/

/-- Two-dimensional Euclidean spatial domain $\mathbb{R}^2$. -/
abbrev Plane2 : Type := EuclideanSpace ℝ (Fin 2)

@[simp]
private theorem plane2_vec_zero (z₁ z₂ : ℝ) : (!₂[z₁, z₂] : Plane2) 0 = z₁ := rfl

@[simp]
private theorem plane2_vec_one (z₁ z₂ : ℝ) : (!₂[z₁, z₂] : Plane2) 1 = z₂ := rfl

/-- Radial cosine-bump scattering kernel
$a(z) = \tfrac{1}{2} + \tfrac{1}{2}\cos(\pi \|z\|_2 / r)$ on $\|z\|_2 \le r$ and $0$ outside. -/
noncomputable def cosineBumpKernel (r : ℝ) (z : Plane2) : ℝ :=
  if ‖z‖ ≤ r then (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (Real.pi * ‖z‖ / r) else 0

theorem cosineBumpKernel_def (r : ℝ) (z : Plane2) :
    cosineBumpKernel r z =
      if ‖z‖ ≤ r then (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (Real.pi * ‖z‖ / r) else 0 := rfl

theorem cosineBumpKernel_of_norm_le {r : ℝ} {z : Plane2} (hz : ‖z‖ ≤ r) :
    cosineBumpKernel r z = (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (Real.pi * ‖z‖ / r) := by
  rw [cosineBumpKernel_def]; split_ifs; rfl

/-- Outside the closed ball of radius $r$, `cosineBumpKernel` vanishes identically. -/
theorem cosineBumpKernel_eq_zero_of_lt_norm {r : ℝ} {z : Plane2} (hz : r < ‖z‖) :
    cosineBumpKernel r z = 0 := by
  rw [cosineBumpKernel_def]
  split_ifs
  · linarith
  · rfl

/-- On the boundary sphere $\|z\|_2 = r$ ($r > 0$), `cosineBumpKernel` vanishes continuously. -/
theorem cosineBumpKernel_eq_zero_of_norm_eq {r : ℝ} {z : Plane2} (hr : 0 < r) (hz : ‖z‖ = r) :
    cosineBumpKernel r z = 0 := by
  rw [cosineBumpKernel_of_norm_le hz.le, hz, mul_div_cancel_right₀ _ hr.ne', Real.cos_pi]; ring

/-- At the origin, `cosineBumpKernel r 0 = 1` for $r \ge 0$. -/
theorem cosineBumpKernel_zero_of_nonneg {r : ℝ} (hr : 0 ≤ r) : cosineBumpKernel r 0 = 1 := by
  rw [cosineBumpKernel_of_norm_le (by simpa using hr)]; simp; ring

/-- `cosineBumpKernel` is radially symmetric and in particular even: $a(-z) = a(z)$. -/
@[simp, grind =]
theorem cosineBumpKernel_even (r : ℝ) (z : Plane2) :
    cosineBumpKernel r (-z) = cosineBumpKernel r z := by
  simp only [cosineBumpKernel_def, norm_neg]

/-- `cosineBumpKernel` is pointwise nonnegative everywhere on $\mathbb{R}^2$. -/
theorem cosineBumpKernel_nonneg (r : ℝ) (z : Plane2) : 0 ≤ cosineBumpKernel r z := by
  rw [cosineBumpKernel_def]
  split_ifs
  · linarith [Real.neg_one_le_cos (Real.pi * ‖z‖ / r)]
  · exact le_rfl

/-- `cosineBumpKernel` is bounded above by $1$ everywhere on $\mathbb{R}^2$. -/
theorem cosineBumpKernel_le_one (r : ℝ) (z : Plane2) : cosineBumpKernel r z ≤ 1 := by
  rw [cosineBumpKernel_def]
  split_ifs
  · linarith [Real.cos_le_one (Real.pi * ‖z‖ / r)]
  · norm_num

/-- The support of `cosineBumpKernel r` is contained in the closed ball of radius $r$ at $0$. -/
theorem support_cosineBumpKernel_subset (r : ℝ) :
    Function.support (cosineBumpKernel r) ⊆ Metric.closedBall 0 r := by
  intro z hz
  rw [Function.mem_support] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hz (cosineBumpKernel_eq_zero_of_lt_norm (lt_of_not_ge hlt))

/-- For $r > 0$, `cosineBumpKernel r` is continuous on the entire plane $\mathbb{R}^2$. -/
theorem continuous_cosineBumpKernel {r : ℝ} (hr : 0 < r) : Continuous (cosineBumpKernel r) := by
  refine Continuous.if_le (by fun_prop) continuous_const continuous_norm continuous_const
    fun z hz ↦ ?_
  rw [hz, mul_div_cancel_right₀ _ hr.ne', Real.cos_pi]; ring

/-- `cosineBumpKernel r` has compact topological support on $\mathbb{R}^2$. -/
theorem hasCompactSupport_cosineBumpKernel (r : ℝ) : HasCompactSupport (cosineBumpKernel r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane2) r)
    (support_cosineBumpKernel_subset r)

/-- Scalar spatial profile $b(l, z) = -a(z - u_{\mathrm{loc}}^{(l)})$ of the $l$-th actuator. -/
noncomputable def actuatorProfile {nu : ℕ} (r : ℝ) (uLoc : Fin nu → Plane2) (l : Fin nu)
    (z : Plane2) : ℝ :=
  -cosineBumpKernel r (z - uLoc l)

theorem actuatorProfile_def {nu : ℕ} (r : ℝ) (uLoc : Fin nu → Plane2) (l : Fin nu)
    (z : Plane2) :
    actuatorProfile r uLoc l z = -cosineBumpKernel r (z - uLoc l) := rfl

/-- Vector-valued actuator profile $b(z) \in \mathbb{R}^{n_u}$ collecting all $n_u$ actuators. -/
noncomputable def actuatorProfileVec {nu : ℕ} (r : ℝ) (uLoc : Fin nu → Plane2) (z : Plane2) :
    EuclideanSpace ℝ (Fin nu) :=
  WithLp.toLp 2 fun l ↦ actuatorProfile r uLoc l z

@[simp, grind =]
theorem actuatorProfileVec_apply {nu : ℕ} (r : ℝ) (uLoc : Fin nu → Plane2) (z : Plane2)
    (l : Fin nu) :
    actuatorProfileVec r uLoc z l = actuatorProfile r uLoc l z := rfl

/-- For $r > 0$, each actuator profile $z \mapsto b(l, z)$ is continuous on $\mathbb{R}^2$. -/
theorem continuous_actuatorProfile {nu : ℕ} {r : ℝ} (hr : 0 < r) (uLoc : Fin nu → Plane2)
    (l : Fin nu) :
    Continuous (actuatorProfile r uLoc l) :=
  ((continuous_cosineBumpKernel hr).comp (continuous_id.sub continuous_const)).neg

/-- For $r > 0$, the vector-valued actuator profile $z \mapsto b(z)$ is continuous. -/
theorem continuous_actuatorProfileVec {nu : ℕ} {r : ℝ} (hr : 0 < r) (uLoc : Fin nu → Plane2) :
    Continuous (actuatorProfileVec r uLoc) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ continuous_actuatorProfile hr uLoc l)

/-- Each actuator profile is supported inside the closed ball of radius $r$ around its center. -/
theorem support_actuatorProfile_subset {nu : ℕ} (r : ℝ) (uLoc : Fin nu → Plane2) (l : Fin nu) :
    Function.support (actuatorProfile r uLoc l) ⊆ Metric.closedBall (uLoc l) r := by
  intro z hz
  rw [Function.mem_support, actuatorProfile_def, neg_ne_zero] at hz
  simpa [Metric.mem_closedBall, dist_eq_norm] using
    support_cosineBumpKernel_subset r (Function.mem_support.mpr hz)

/-- Pointwise bounds $-1 \le b(l, z) \le 0$ for each actuator profile. -/
theorem actuatorProfile_nonpos {nu : ℕ} (r : ℝ) (uLoc : Fin nu → Plane2) (l : Fin nu)
    (z : Plane2) : actuatorProfile r uLoc l z ≤ 0 := by
  simpa [actuatorProfile_def] using cosineBumpKernel_nonneg r (z - uLoc l)

theorem neg_one_le_actuatorProfile {nu : ℕ} (r : ℝ) (uLoc : Fin nu → Plane2) (l : Fin nu)
    (z : Plane2) : -1 ≤ actuatorProfile r uLoc l z := by
  simpa [actuatorProfile_def] using cosineBumpKernel_le_one r (z - uLoc l)

/-- Point-evaluation operator $(T v)_l = v(\hat z^{(l)})$ at actuator locations. -/
def actuatorEval {nu : ℕ} (uLoc : Fin nu → Plane2) (v : Plane2 → ℝ) :
    EuclideanSpace ℝ (Fin nu) :=
  WithLp.toLp 2 fun l ↦ v (uLoc l)

theorem actuatorEval_def {nu : ℕ} (uLoc : Fin nu → Plane2) (v : Plane2 → ℝ) :
    actuatorEval uLoc v = WithLp.toLp 2 fun l ↦ v (uLoc l) := rfl

@[simp, grind =]
theorem actuatorEval_apply {nu : ℕ} (uLoc : Fin nu → Plane2) (v : Plane2 → ℝ) (l : Fin nu) :
    actuatorEval uLoc v l = v (uLoc l) := rfl

/-- Discrete-time integral evolution step
$x^{t+1}(z) = \int_\Omega a(z - z') x^t(z')\,\mathrm{d}z' + \sum_l b(l, z) u_l^t$. -/
noncomputable def integralDynamicsStep {nu : ℕ} (Ω : Set Plane2) (a : Plane2 → ℝ)
    (b : Fin nu → Plane2 → ℝ) (x : Plane2 → ℝ) (u : EuclideanSpace ℝ (Fin nu)) (z : Plane2) :
    ℝ :=
  (∫ z' in Ω, a (z - z') * x z') + ∑ l : Fin nu, b l z * u l

@[simp, grind =]
theorem integralDynamicsStep_apply {nu : ℕ} (Ω : Set Plane2) (a : Plane2 → ℝ)
    (b : Fin nu → Plane2 → ℝ) (x : Plane2 → ℝ) (u : EuclideanSpace ℝ (Fin nu)) (z : Plane2) :
    integralDynamicsStep Ω a b x u z =
      (∫ z' in Ω, a (z - z') * x z') + ∑ l : Fin nu, b l z * u l := rfl

/-- Closed-loop kernel evolution step for fixed disturbance location $\tilde z$:
$\vartheta_x^{t+1,\tau+1}(\tilde z, z) = \int_\Omega a(z - z') \vartheta_x^{t,\tau}(\tilde z, z')
\,\mathrm{d}z' + \sum_l b(l, z) \vartheta_u^{t,\tau}(\tilde z, \hat z^{(l)})$. -/
noncomputable def clmKernelStep {nu : ℕ} (Ω : Set Plane2) (a : Plane2 → ℝ)
    (b : Fin nu → Plane2 → ℝ) (uLoc : Fin nu → Plane2)
    (θx θu : Plane2 → Plane2 → ℝ) (zTilde z : Plane2) : ℝ :=
  integralDynamicsStep Ω a b (θx zTilde) (actuatorEval uLoc (θu zTilde)) z

@[simp, grind =]
theorem clmKernelStep_apply {nu : ℕ} (Ω : Set Plane2) (a : Plane2 → ℝ)
    (b : Fin nu → Plane2 → ℝ) (uLoc : Fin nu → Plane2)
    (θx θu : Plane2 → Plane2 → ℝ) (zTilde z : Plane2) :
    clmKernelStep Ω a b uLoc θx θu zTilde z =
      (∫ z' in Ω, a (z - z') * θx zTilde z') + ∑ l : Fin nu, b l z * θu zTilde (uLoc l) := rfl

/-- Pointwise disturbance-slice quadratic cost at fixed $\tilde z$:
$J_1(\vartheta(\tilde z, \cdot)) = \sum_\iota \bigl(Q \int_\Omega |\vartheta_x^\iota(\tilde z, z)|^2
\,\mathrm{d}z + R \|T_u \vartheta_u^\iota(\tilde z, \cdot)\|_2^2\bigr)$. -/
noncomputable def disturbanceSliceCost {ι : Type*} [Fintype ι] {nu : ℕ} (Ω : Set Plane2)
    (uLoc : Fin nu → Plane2) (Q R : ℝ) (θxSlice θuSlice : ι → Plane2 → ℝ) : ℝ :=
  ∑ idx : ι,
    (Q * (∫ z in Ω, (θxSlice idx z) ^ 2) + R * ‖actuatorEval uLoc (θuSlice idx)‖ ^ 2)

/-- Definitional unfolding of `disturbanceSliceCost`. -/
theorem disturbanceSliceCost_def {ι : Type*} [Fintype ι] {nu : ℕ} (Ω : Set Plane2)
    (uLoc : Fin nu → Plane2) (Q R : ℝ) (θxSlice θuSlice : ι → Plane2 → ℝ) :
    disturbanceSliceCost Ω uLoc Q R θxSlice θuSlice = ∑ idx : ι,
      (Q * (∫ z in Ω, (θxSlice idx z) ^ 2) + R * ‖actuatorEval uLoc (θuSlice idx)‖ ^ 2) := rfl

/-- Full integrated quadratic objective $J(\vartheta) = \int_\Omega J_1(\vartheta(\tilde z, \cdot))
\,\mathrm{d}\tilde z$ over disturbance locations $\tilde z \in \Omega$. -/
noncomputable def disturbanceTotalCost {ι : Type*} [Fintype ι] {nu : ℕ} (Ω : Set Plane2)
    (uLoc : Fin nu → Plane2) (Q R : ℝ) (θx θu : ι → Plane2 → Plane2 → ℝ) : ℝ :=
  ∫ zTilde in Ω,
    disturbanceSliceCost Ω uLoc Q R (fun idx ↦ θx idx zTilde) (fun idx ↦ θu idx zTilde)

/-- Definitional unfolding of `disturbanceTotalCost`. -/
theorem disturbanceTotalCost_def {ι : Type*} [Fintype ι] {nu : ℕ} (Ω : Set Plane2)
    (uLoc : Fin nu → Plane2) (Q R : ℝ) (θx θu : ι → Plane2 → Plane2 → ℝ) :
    disturbanceTotalCost Ω uLoc Q R θx θu = ∫ zTilde in Ω,
      disturbanceSliceCost Ω uLoc Q R (fun idx ↦ θx idx zTilde) (fun idx ↦ θu idx zTilde) := rfl

/-- Disturbance-separability: if $(\bar\vartheta_x(\tilde z, \cdot), \bar\vartheta_u(\tilde z,
\cdot))$ minimizes `disturbanceSliceCost` at every $\tilde z \in \Omega$ against an integrable
candidate $(\vartheta_x, \vartheta_u)$, then $(\bar\vartheta_x, \bar\vartheta_u)$ achieves no
larger total integrated objective `disturbanceTotalCost`. -/
theorem disturbanceSliceMinimizer_minimizes_totalCost {ι : Type*} [Fintype ι] {nu : ℕ}
    (Ω : Set Plane2) (hΩ : MeasurableSet Ω) (uLoc : Fin nu → Plane2) (Q R : ℝ)
    (θxBar θx θuBar θu : ι → Plane2 → Plane2 → ℝ)
    (hIntBar : MeasureTheory.IntegrableOn
      (fun zTilde ↦ disturbanceSliceCost Ω uLoc Q R
        (fun idx ↦ θxBar idx zTilde) (fun idx ↦ θuBar idx zTilde)) Ω)
    (hInt : MeasureTheory.IntegrableOn
      (fun zTilde ↦ disturbanceSliceCost Ω uLoc Q R
        (fun idx ↦ θx idx zTilde) (fun idx ↦ θu idx zTilde)) Ω)
    (hMin : ∀ zTilde ∈ Ω,
      disturbanceSliceCost Ω uLoc Q R (fun idx ↦ θxBar idx zTilde) (fun idx ↦ θuBar idx zTilde) ≤
        disturbanceSliceCost Ω uLoc Q R (fun idx ↦ θx idx zTilde) (fun idx ↦ θu idx zTilde)) :
    disturbanceTotalCost Ω uLoc Q R θxBar θuBar ≤ disturbanceTotalCost Ω uLoc Q R θx θu :=
  MeasureTheory.setIntegral_mono_on hIntBar hInt hΩ hMin

/-! ### Real 2D Fourier basis functions, normalization $\kappa_{mn}$, and Fourier coefficients -/

/-- Real two-dimensional Fourier basis functions $\varphi_{mni}(z)$ on
$[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$, indexed by $i \in \mathrm{Fin}\,4$
corresponding to $(\sin\sin, \cos\sin, \sin\cos, \cos\cos)$. -/
noncomputable def realFourierBasis2D (lam₁ lam₂ : ℝ) (m n : ℕ) (i : Fin 4) (z : Plane2) : ℝ :=
  match i with
  | ⟨0, _⟩ => Real.sin (2 * Real.pi * m * z 0 / lam₁) * Real.sin (2 * Real.pi * n * z 1 / lam₂)
  | ⟨1, _⟩ => Real.cos (2 * Real.pi * m * z 0 / lam₁) * Real.sin (2 * Real.pi * n * z 1 / lam₂)
  | ⟨2, _⟩ => Real.sin (2 * Real.pi * m * z 0 / lam₁) * Real.cos (2 * Real.pi * n * z 1 / lam₂)
  | ⟨3, _⟩ => Real.cos (2 * Real.pi * m * z 0 / lam₁) * Real.cos (2 * Real.pi * n * z 1 / lam₂)

theorem realFourierBasis2D_def (lam₁ lam₂ : ℝ) (m n : ℕ) (i : Fin 4) (z : Plane2) :
    realFourierBasis2D lam₁ lam₂ m n i z =
      match i with
      | ⟨0, _⟩ => Real.sin (2 * Real.pi * m * z 0 / lam₁) * Real.sin (2 * Real.pi * n * z 1 / lam₂)
      | ⟨1, _⟩ => Real.cos (2 * Real.pi * m * z 0 / lam₁) * Real.sin (2 * Real.pi * n * z 1 / lam₂)
      | ⟨2, _⟩ => Real.sin (2 * Real.pi * m * z 0 / lam₁) * Real.cos (2 * Real.pi * n * z 1 / lam₂)
      | ⟨3, _⟩ =>
        Real.cos (2 * Real.pi * m * z 0 / lam₁) * Real.cos (2 * Real.pi * n * z 1 / lam₂) := rfl

@[simp, grind =]
theorem realFourierBasis2D_zero (lam₁ lam₂ : ℝ) (m n : ℕ) (z : Plane2) :
    realFourierBasis2D lam₁ lam₂ m n 0 z =
      Real.sin (2 * Real.pi * m * z 0 / lam₁) * Real.sin (2 * Real.pi * n * z 1 / lam₂) := rfl

@[simp, grind =]
theorem realFourierBasis2D_one (lam₁ lam₂ : ℝ) (m n : ℕ) (z : Plane2) :
    realFourierBasis2D lam₁ lam₂ m n 1 z =
      Real.cos (2 * Real.pi * m * z 0 / lam₁) * Real.sin (2 * Real.pi * n * z 1 / lam₂) := rfl

@[simp, grind =]
theorem realFourierBasis2D_two (lam₁ lam₂ : ℝ) (m n : ℕ) (z : Plane2) :
    realFourierBasis2D lam₁ lam₂ m n 2 z =
      Real.sin (2 * Real.pi * m * z 0 / lam₁) * Real.cos (2 * Real.pi * n * z 1 / lam₂) := rfl

@[simp, grind =]
theorem realFourierBasis2D_three (lam₁ lam₂ : ℝ) (m n : ℕ) (z : Plane2) :
    realFourierBasis2D lam₁ lam₂ m n 3 z =
      Real.cos (2 * Real.pi * m * z 0 / lam₁) * Real.cos (2 * Real.pi * n * z 1 / lam₂) := rfl

private noncomputable def fourierFactorX (lam₁ : ℝ) (m : ℕ) (i : Fin 4) (z₁ : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ | ⟨2, _⟩ => Real.sin (2 * Real.pi * m * z₁ / lam₁)
  | ⟨1, _⟩ | ⟨3, _⟩ => Real.cos (2 * Real.pi * m * z₁ / lam₁)

private noncomputable def fourierFactorY (lam₂ : ℝ) (n : ℕ) (i : Fin 4) (z₂ : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ => Real.sin (2 * Real.pi * n * z₂ / lam₂)
  | ⟨2, _⟩ | ⟨3, _⟩ => Real.cos (2 * Real.pi * n * z₂ / lam₂)

private theorem realFourierBasis2D_eq_factors (lam₁ lam₂ : ℝ) (m n : ℕ) (i : Fin 4) (z : Plane2) :
    realFourierBasis2D lam₁ lam₂ m n i z =
      fourierFactorX lam₁ m i (z 0) * fourierFactorY lam₂ n i (z 1) := by
  fin_cases i <;> rfl

/-- Every real 2D Fourier basis function is continuous on $\mathbb{R}^2$. -/
theorem continuous_realFourierBasis2D (lam₁ lam₂ : ℝ) (m n : ℕ) (i : Fin 4) :
    Continuous (realFourierBasis2D lam₁ lam₂ m n i) := by
  have h0 : Continuous fun z : Plane2 ↦ z 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous fun z : Plane2 ↦ z 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hx : Continuous (fourierFactorX lam₁ m i) := by
    fin_cases i <;>
      first
      | change Continuous fun z₁ : ℝ ↦ Real.sin (2 * Real.pi * m * z₁ / lam₁); fun_prop
      | change Continuous fun z₁ : ℝ ↦ Real.cos (2 * Real.pi * m * z₁ / lam₁); fun_prop
  have hy : Continuous (fourierFactorY lam₂ n i) := by
    fin_cases i <;>
      first
      | change Continuous fun z₂ : ℝ ↦ Real.sin (2 * Real.pi * n * z₂ / lam₂); fun_prop
      | change Continuous fun z₂ : ℝ ↦ Real.cos (2 * Real.pi * n * z₂ / lam₂); fun_prop
  rw [funext (realFourierBasis2D_eq_factors lam₁ lam₂ m n i)]
  exact (hx.comp h0).mul (hy.comp h1)

/-- Pointwise bound $|\varphi_{mni}(z)| \le 1$ for all modes and spatial points. -/
theorem abs_realFourierBasis2D_le_one (lam₁ lam₂ : ℝ) (m n : ℕ) (i : Fin 4) (z : Plane2) :
    |realFourierBasis2D lam₁ lam₂ m n i z| ≤ 1 := by
  rw [realFourierBasis2D_eq_factors, abs_mul]
  have hx : |fourierFactorX lam₁ m i (z 0)| ≤ 1 := by
    fin_cases i <;> dsimp [fourierFactorX] <;>
      first | exact Real.abs_sin_le_one _ | exact Real.abs_cos_le_one _
  have hy : |fourierFactorY lam₂ n i (z 1)| ≤ 1 := by
    fin_cases i <;> dsimp [fourierFactorY] <;>
      first | exact Real.abs_sin_le_one _ | exact Real.abs_cos_le_one _
  nlinarith [abs_nonneg (fourierFactorX lam₁ m i (z 0)),
    abs_nonneg (fourierFactorY lam₂ n i (z 1))]

/-- Multiplicity normalization constant $\kappa_{mn}$: $1$ if $m = n = 0$, $2$ if exactly one of
$m, n$ is $0$, and $4$ if $m \ne 0$ and $n \ne 0$. -/
def fourierKappa (m n : ℕ) : ℝ :=
  if m = 0 ∧ n = 0 then 1 else if m = 0 ∨ n = 0 then 2 else 4

theorem fourierKappa_def (m n : ℕ) :
    fourierKappa m n = if m = 0 ∧ n = 0 then 1 else if m = 0 ∨ n = 0 then 2 else 4 := rfl

@[simp, grind =]
theorem fourierKappa_zero_zero : fourierKappa 0 0 = 1 := rfl

theorem fourierKappa_zero_left {n : ℕ} (hn : n ≠ 0) : fourierKappa 0 n = 2 := by
  simp [fourierKappa_def, hn]

theorem fourierKappa_zero_right {m : ℕ} (hm : m ≠ 0) : fourierKappa m 0 = 2 := by
  simp [fourierKappa_def, hm]

theorem fourierKappa_of_ne_zero {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : fourierKappa m n = 4 := by
  simp [fourierKappa_def, hm, hn]

theorem fourierKappa_pos (m n : ℕ) : 0 < fourierKappa m n := by
  rw [fourierKappa_def]; split_ifs <;> norm_num

theorem fourierKappa_ne_zero (m n : ℕ) : fourierKappa m n ≠ 0 :=
  (fourierKappa_pos m n).ne'

/-- Predicate characterizing real 2D Fourier modes $(m, n, i)$ that are not identically zero:
mode $0$ ($\sin\sin$) requires $m \ne 0 \land n \ne 0$, mode $1$ ($\cos\sin$) requires $n \ne 0$,
mode $2$ ($\sin\cos$) requires $m \ne 0$, and mode $3$ ($\cos\cos$) is active for all $m, n$. -/
def IsActiveFourierMode (m n : ℕ) (i : Fin 4) : Prop :=
  (i = 0 → m ≠ 0 ∧ n ≠ 0) ∧ (i = 1 → n ≠ 0) ∧ (i = 2 → m ≠ 0)

instance instDecidableIsActiveFourierMode (m n : ℕ) (i : Fin 4) :
    Decidable (IsActiveFourierMode m n i) :=
  inferInstanceAs (Decidable ((i = 0 → m ≠ 0 ∧ n ≠ 0) ∧ (i = 1 → n ≠ 0) ∧ (i = 2 → m ≠ 0)))

theorem isActiveFourierMode_def (m n : ℕ) (i : Fin 4) :
    IsActiveFourierMode m n i ↔
      (i = 0 → m ≠ 0 ∧ n ≠ 0) ∧ (i = 1 → n ≠ 0) ∧ (i = 2 → m ≠ 0) := Iff.rfl

@[simp, grind =]
theorem isActiveFourierMode_zero_iff (m n : ℕ) :
    IsActiveFourierMode m n 0 ↔ m ≠ 0 ∧ n ≠ 0 := by simp [IsActiveFourierMode]

@[simp, grind =]
theorem isActiveFourierMode_one_iff (m n : ℕ) :
    IsActiveFourierMode m n 1 ↔ n ≠ 0 := by simp [IsActiveFourierMode]

@[simp, grind =]
theorem isActiveFourierMode_two_iff (m n : ℕ) :
    IsActiveFourierMode m n 2 ↔ m ≠ 0 := by simp [IsActiveFourierMode]

@[simp]
theorem isActiveFourierMode_three (m n : ℕ) : IsActiveFourierMode m n 3 := by
  simp [IsActiveFourierMode]

/-- Every interior mode $m \ge 1, n \ge 1$ is active across all four trigonometric components. -/
theorem isActiveFourierMode_of_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (i : Fin 4) :
    IsActiveFourierMode m n i :=
  ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- Any inactive Fourier mode vanishes identically on $\mathbb{R}^2$. -/
theorem realFourierBasis2D_eq_zero_of_not_active {lam₁ lam₂ : ℝ} {m n : ℕ} {i : Fin 4}
    (h : ¬IsActiveFourierMode m n i) (z : Plane2) :
    realFourierBasis2D lam₁ lam₂ m n i z = 0 := by
  fin_cases i
  · dsimp at h ⊢
    rw [isActiveFourierMode_zero_iff, not_and_or, not_not, not_not] at h
    rcases h with rfl | rfl <;> simp
  · dsimp at h ⊢; rw [isActiveFourierMode_one_iff, not_not] at h; subst h; simp
  · dsimp at h ⊢; rw [isActiveFourierMode_two_iff, not_not] at h; subst h; simp
  · dsimp at h; exact absurd (isActiveFourierMode_three m n) h

/-- Two-dimensional real Fourier coefficient functional on
$[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$. -/
noncomputable def fourierCoeff2D (lam₁ lam₂ : ℝ) (f : Plane2 → ℝ) (m n : ℕ) (i : Fin 4) : ℝ :=
  (fourierKappa m n / (lam₁ * lam₂)) *
    ∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
      ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
        f !₂[z₁, z₂] * realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]

theorem fourierCoeff2D_def (lam₁ lam₂ : ℝ) (f : Plane2 → ℝ) (m n : ℕ) (i : Fin 4) :
    fourierCoeff2D lam₁ lam₂ f m n i =
      (fourierKappa m n / (lam₁ * lam₂)) *
        ∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
          ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
            f !₂[z₁, z₂] * realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂] := rfl

/-- On any inactive Fourier mode, `fourierCoeff2D` vanishes identically. -/
theorem fourierCoeff2D_eq_zero_of_not_active (lam₁ lam₂ : ℝ) (f : Plane2 → ℝ) {m n : ℕ}
    {i : Fin 4} (h : ¬IsActiveFourierMode m n i) :
    fourierCoeff2D lam₁ lam₂ f m n i = 0 := by
  simp [fourierCoeff2D_def, realFourierBasis2D_eq_zero_of_not_active h]

/-! ### 1D and 2D Fourier orthogonality, squared norms, and Parseval identities -/

private theorem integral_sin_linear_symm (ω a : ℝ) :
    (∫ x in (-a)..a, Real.sin (ω * x)) = 0 := by
  by_cases hω : ω = 0
  · simp [hω]
  · rw [intervalIntegral.integral_comp_mul_left _ hω, integral_sin, mul_neg, Real.cos_neg,
      sub_self, smul_zero]

private theorem integral_cos_int_period {L : ℝ} (hL : 0 < L) (k : ℤ) :
    (∫ x in (-L / 2)..(L / 2), Real.cos (2 * Real.pi * (k : ℝ) * x / L)) =
      if k = 0 then L else 0 := by
  by_cases hk : k = 0
  · subst hk; simp; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have hc : 2 * Real.pi * (k : ℝ) / L ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hk)) hL.ne'
    have hrew : (fun x : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * x / L)) =
        fun x : ℝ ↦ Real.cos ((2 * Real.pi * (k : ℝ) / L) * x) := by ext x; ring_nf
    rw [hrew, intervalIntegral.integral_comp_mul_left _ hc, integral_cos]
    have hb : (2 * Real.pi * (k : ℝ) / L) * (L / 2) = (k : ℝ) * Real.pi := by field_simp [hL.ne']
    have ha : (2 * Real.pi * (k : ℝ) / L) * (-L / 2) = -((k : ℝ) * Real.pi) := by
      field_simp [hL.ne']
    rw [hb, ha, Real.sin_neg, Real.sin_int_mul_pi, neg_zero, sub_self, smul_zero]

/-- One-dimensional sine-cosine orthogonality on $[-L/2, L/2]$. -/
theorem integral_sin_mul_cos_period (L : ℝ) (m m' : ℕ) :
    (∫ x in (-L / 2)..(L / 2),
      Real.sin (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * m' * x / L)) = 0 := by
  have hprod : (fun x : ℝ ↦
      Real.sin (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * m' * x / L)) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin ((2 * Real.pi * ((m : ℝ) + (m' : ℝ)) / L) * x) +
        (1 / 2 : ℝ) * Real.sin ((2 * Real.pi * ((m : ℝ) - (m' : ℝ)) / L) * x) := by
    ext x
    have h1 : (2 * Real.pi * ((m : ℝ) + (m' : ℝ)) / L) * x =
        2 * Real.pi * m * x / L + 2 * Real.pi * m' * x / L := by ring
    have h2 : (2 * Real.pi * ((m : ℝ) - (m' : ℝ)) / L) * x =
        2 * Real.pi * m * x / L - 2 * Real.pi * m' * x / L := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  rw [hprod, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show -L / 2 = -(L / 2) by ring, integral_sin_linear_symm, integral_sin_linear_symm]
  ring

/-- One-dimensional sine-sine orthogonality and squared norm on $[-L/2, L/2]$ ($L > 0$). -/
theorem integral_sin_mul_sin_period {L : ℝ} (hL : 0 < L) (m m' : ℕ) :
    (∫ x in (-L / 2)..(L / 2),
      Real.sin (2 * Real.pi * m * x / L) * Real.sin (2 * Real.pi * m' * x / L)) =
      if m = m' ∧ m ≠ 0 then L / 2 else 0 := by
  have hprod : (fun x : ℝ ↦
      Real.sin (2 * Real.pi * m * x / L) * Real.sin (2 * Real.pi * m' * x / L)) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x / L) -
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x / L) := by
    ext x
    rw [show 2 * Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x / L =
          2 * Real.pi * m * x / L - 2 * Real.pi * m' * x / L by push_cast; ring,
        show 2 * Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x / L =
          2 * Real.pi * m * x / L + 2 * Real.pi * m' * x / L by push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring
  rw [hprod, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_period hL, integral_cos_int_period hL]
  by_cases hm : m = m'
  · subst hm
    by_cases h0 : m = 0
    · subst h0; simp
    · have hsum : (m : ℤ) + (m : ℤ) ≠ 0 := by omega
      simp [h0, hsum]; ring
  · have hdiff : (m : ℤ) - (m' : ℤ) ≠ 0 := by omega
    have hsum : (m : ℤ) + (m' : ℤ) ≠ 0 := by omega
    simp [hm, hdiff, hsum]

/-- One-dimensional cosine-cosine orthogonality and squared norm on $[-L/2, L/2]$ ($L > 0$). -/
theorem integral_cos_mul_cos_period {L : ℝ} (hL : 0 < L) (m m' : ℕ) :
    (∫ x in (-L / 2)..(L / 2),
      Real.cos (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * m' * x / L)) =
      if m = m' then (if m = 0 then L else L / 2) else 0 := by
  have hprod : (fun x : ℝ ↦
      Real.cos (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * m' * x / L)) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x / L) +
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x / L) := by
    ext x
    rw [show 2 * Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x / L =
          2 * Real.pi * m * x / L - 2 * Real.pi * m' * x / L by push_cast; ring,
        show 2 * Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x / L =
          2 * Real.pi * m * x / L + 2 * Real.pi * m' * x / L by push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring
  rw [hprod, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_period hL, integral_cos_int_period hL]
  by_cases hm : m = m'
  · subst hm
    by_cases h0 : m = 0
    · subst h0; simp; ring
    · have hsum : (m : ℤ) + (m : ℤ) ≠ 0 := by omega
      simp [h0, hsum]; ring
  · have hdiff : (m : ℤ) - (m' : ℤ) ≠ 0 := by omega
    have hsum : (m : ℤ) + (m' : ℤ) ≠ 0 := by omega
    simp [hm, hdiff, hsum]

private theorem basis2D_mul_iteratedIntegral (lam₁ lam₂ : ℝ) (m n : ℕ) (i : Fin 4) (m' n' : ℕ)
    (i' : Fin 4) :
    (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
      ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
        realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂] *
          realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) =
      (∫ z₁ in (-lam₁ / 2)..(lam₁ / 2), fourierFactorX lam₁ m i z₁ * fourierFactorX lam₁ m' i' z₁) *
        (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
          fourierFactorY lam₂ n i z₂ * fourierFactorY lam₂ n' i' z₂) := by
  have hrew : ∀ z₁ z₂ : ℝ,
      realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂] *
          realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂] =
        (fourierFactorX lam₁ m i z₁ * fourierFactorX lam₁ m' i' z₁) *
          (fourierFactorY lam₂ n i z₂ * fourierFactorY lam₂ n' i' z₂) := by
    intro z₁ z₂
    rw [realFourierBasis2D_eq_factors, realFourierBasis2D_eq_factors, plane2_vec_zero,
      plane2_vec_one]
    ring
  simp_rw [hrew, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Exact 2D orthogonality of distinct real Fourier modes on
$[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$. -/
theorem realFourierBasis2D_orthogonal {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {m n : ℕ} {i : Fin 4} {m' n' : ℕ} {i' : Fin 4} (hne : (m, n, i) ≠ (m', n', i')) :
    (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
      ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
        realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂] *
          realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) = 0 := by
  rw [basis2D_mul_iteratedIntegral]
  have hcs_x : ∀ a b : ℕ, (∫ x in (-lam₁ / 2)..(lam₁ / 2),
      Real.cos (2 * Real.pi * a * x / lam₁) * Real.sin (2 * Real.pi * b * x / lam₁)) = 0 :=
    fun a b ↦ by simpa only [mul_comm] using integral_sin_mul_cos_period lam₁ b a
  have hcs_y : ∀ a b : ℕ, (∫ x in (-lam₂ / 2)..(lam₂ / 2),
      Real.cos (2 * Real.pi * a * x / lam₂) * Real.sin (2 * Real.pi * b * x / lam₂)) = 0 :=
    fun a b ↦ by simpa only [mul_comm] using integral_sin_mul_cos_period lam₂ b a
  by_cases hm : m ≠ m'
  · have hx0 : (∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
        fourierFactorX lam₁ m i z₁ * fourierFactorX lam₁ m' i' z₁) = 0 := by
      fin_cases i <;> fin_cases i' <;> dsimp [fourierFactorX] <;>
        simp [integral_sin_mul_sin_period hlam₁, integral_cos_mul_cos_period hlam₁,
          integral_sin_mul_cos_period, hcs_x, hm]
    rw [hx0, zero_mul]
  · push Not at hm; subst hm
    by_cases hn : n ≠ n'
    · have hy0 : (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
          fourierFactorY lam₂ n i z₂ * fourierFactorY lam₂ n' i' z₂) = 0 := by
        fin_cases i <;> fin_cases i' <;> dsimp [fourierFactorY] <;>
          simp [integral_sin_mul_sin_period hlam₂, integral_cos_mul_cos_period hlam₂,
            integral_sin_mul_cos_period, hcs_y, hn]
      rw [hy0, mul_zero]
    · push Not at hn; subst hn
      have hi : i ≠ i' := fun h ↦ hne (by simp [h])
      fin_cases i <;> fin_cases i' <;> (try exact absurd rfl hi) <;>
        dsimp [fourierFactorX, fourierFactorY] <;>
        simp [integral_sin_mul_cos_period, hcs_x, hcs_y]

/-- Exact squared $L^2$ integral of each real 2D Fourier basis function on
$[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$: equals
$\lambda_1 \lambda_2 / \kappa_{mn}$ on active modes and $0$ on inactive modes. -/
theorem realFourierBasis2D_sq_integral {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (m n : ℕ) (i : Fin 4) :
    (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
      ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
        (realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) ^ 2) =
      if IsActiveFourierMode m n i then lam₁ * lam₂ / fourierKappa m n else 0 := by
  simp_rw [sq]
  rw [basis2D_mul_iteratedIntegral]
  fin_cases i <;> dsimp [fourierFactorX, fourierFactorY] <;>
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;>
    simp [integral_sin_mul_sin_period hlam₁, integral_sin_mul_sin_period hlam₂,
      integral_cos_mul_cos_period hlam₁, integral_cos_mul_cos_period hlam₂,
      fourierKappa_def, hm, hn] <;> ring

theorem realFourierBasis2D_sq_integral_of_active {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) {m n : ℕ} {i : Fin 4} (hAct : IsActiveFourierMode m n i) :
    (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
      ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
        (realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) ^ 2) =
      lam₁ * lam₂ / fourierKappa m n := by
  rw [realFourierBasis2D_sq_integral hlam₁ hlam₂]; split_ifs; rfl

private theorem iteratedIntegral_finsetSum {ι : Type*} (s : Finset ι) (a₁ b₁ a₂ b₂ : ℝ)
    (F : ι → ℝ → ℝ → ℝ) (hF : ∀ idx ∈ s, Continuous fun p : ℝ × ℝ ↦ F idx p.1 p.2) :
    (∫ z₂ in a₂..b₂, ∫ z₁ in a₁..b₁, ∑ idx ∈ s, F idx z₁ z₂) =
      ∑ idx ∈ s, ∫ z₂ in a₂..b₂, ∫ z₁ in a₁..b₁, F idx z₁ z₂ := by
  have hInner : ∀ z₂ : ℝ,
      (∫ z₁ in a₁..b₁, ∑ idx ∈ s, F idx z₁ z₂) = ∑ idx ∈ s, ∫ z₁ in a₁..b₁, F idx z₁ z₂ :=
    fun z₂ ↦ intervalIntegral.integral_finsetSum fun idx hidx ↦
      ((hF idx hidx).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  simp_rw [hInner]
  refine intervalIntegral.integral_finsetSum fun idx hidx ↦ ?_
  have hUncurry : Continuous (Function.uncurry fun z₂ z₁ : ℝ ↦ F idx z₁ z₂) :=
    (hF idx hidx).comp (continuous_snd.prodMk continuous_fst)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hUncurry
    a₁ b₁).intervalIntegrable _ _

private theorem continuous_plane2_pair : Continuous fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact continuous_fst
  · exact continuous_snd

private def modeBox (k : ℕ) : Finset (ℕ × ℕ × Fin 4) :=
  Finset.range (k + 1) ×ˢ (Finset.range (k + 1) ×ˢ Finset.univ)

private theorem sum_modeBox {M : Type*} [AddCommMonoid M] (k : ℕ) (H : ℕ → ℕ → Fin 4 → M) :
    (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4, H m n i) =
      ∑ p ∈ modeBox k, H p.1 p.2.1 p.2.2 := by
  simp [modeBox, Finset.sum_product]

private theorem mem_modeBox_iff {k m n : ℕ} {i : Fin 4} :
    (m, n, i) ∈ modeBox k ↔ m ≤ k ∧ n ≤ k := by
  simp [modeBox]

private theorem finiteFourierSum_inner_integral {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (k : ℕ) (c : ℕ → ℕ → Fin 4 → ℝ) {m n : ℕ} {i : Fin 4}
    (hm : m ≤ k) (hn : n ≤ k) :
    (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
      ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
        (∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ i' : Fin 4,
          c m' n' i' * realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) *
          realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) =
      (if IsActiveFourierMode m n i then lam₁ * lam₂ / fourierKappa m n else 0) * c m n i := by
  have hExpand : ∀ z₁ z₂ : ℝ,
      (∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ i' : Fin 4,
          c m' n' i' * realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) *
        realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂] =
      ∑ q ∈ modeBox k,
        c q.1 q.2.1 q.2.2 *
          (realFourierBasis2D lam₁ lam₂ q.1 q.2.1 q.2.2 !₂[z₁, z₂] *
            realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) := by
    intro z₁ z₂
    rw [sum_modeBox, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hExpand]
  rw [iteratedIntegral_finsetSum]
  · rw [Finset.sum_eq_single (m, n, i)]
    · simp_rw [intervalIntegral.integral_const_mul, ← sq]
      rw [realFourierBasis2D_sq_integral hlam₁ hlam₂, mul_comm]
    · intro q _ hne
      simp_rw [intervalIntegral.integral_const_mul]
      have hne' : (q.1, q.2.1, q.2.2) ≠ (m, n, i) := by
        intro hEq; apply hne; rcases q with ⟨_, _, _⟩; exact hEq
      rw [realFourierBasis2D_orthogonal hlam₁ hlam₂ hne', mul_zero]
    · intro hNotMem
      exact absurd (mem_modeBox_iff.mpr ⟨hm, hn⟩) hNotMem
  · intro q _
    exact continuous_const.mul
      (((continuous_realFourierBasis2D lam₁ lam₂ q.1 q.2.1 q.2.2).comp continuous_plane2_pair).mul
        ((continuous_realFourierBasis2D lam₁ lam₂ m n i).comp continuous_plane2_pair))

/-- Exact Fourier coefficient recovery: for any finite real 2D Fourier expansion
$g(z) = \sum_{m,n \le k} \sum_i c_{mni} \varphi_{mni}(z)$ and any active mode $(m, n, i)$ with
$m \le k$ and $n \le k$, `fourierCoeff2D lam₁ lam₂ g m n i = c m n i`. -/
theorem fourierCoeff2D_finiteSum {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (k : ℕ)
    (c : ℕ → ℕ → Fin 4 → ℝ) {m n : ℕ} {i : Fin 4} (hm : m ≤ k) (hn : n ≤ k)
    (hAct : IsActiveFourierMode m n i) :
    fourierCoeff2D lam₁ lam₂
      (fun z ↦ ∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ i' : Fin 4,
        c m' n' i' * realFourierBasis2D lam₁ lam₂ m' n' i' z) m n i = c m n i := by
  rw [fourierCoeff2D_def, finiteFourierSum_inner_integral hlam₁ hlam₂ k c hm hn]
  split_ifs
  have hκ : fourierKappa m n ≠ 0 := fourierKappa_ne_zero m n
  have hlam : lam₁ * lam₂ ≠ 0 := mul_ne_zero hlam₁.ne' hlam₂.ne'
  field_simp [hκ, hlam]

/-- Uniqueness of active Fourier coefficients: if a finite Fourier sum vanishes on
$[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$, then every active coefficient
$c_{mni}$ ($m, n \le k$) is zero. -/
theorem eq_zero_of_finiteFourierSum_eq_zero {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (k : ℕ) (c : ℕ → ℕ → Fin 4 → ℝ)
    (hZero : ∀ z₁ ∈ Set.Icc (-lam₁ / 2) (lam₁ / 2), ∀ z₂ ∈ Set.Icc (-lam₂ / 2) (lam₂ / 2),
      (∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ i' : Fin 4,
        c m' n' i' * realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) = 0)
    {m n : ℕ} {i : Fin 4} (hm : m ≤ k) (hn : n ≤ k) (hAct : IsActiveFourierMode m n i) :
    c m n i = 0 := by
  rw [← fourierCoeff2D_finiteSum hlam₁ hlam₂ k c hm hn hAct, fourierCoeff2D_def]
  have hCongr₂ : Set.EqOn
      (fun z₂ : ℝ ↦ ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
        (∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ i' : Fin 4,
          c m' n' i' * realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) *
          realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂])
      (fun _ ↦ 0) (Set.uIcc (-lam₂ / 2) (lam₂ / 2)) := fun z₂ hz₂ ↦ by
    dsimp only
    rw [Set.uIcc_of_le (by linarith)] at hz₂
    have hCongr₁ : Set.EqOn
        (fun z₁ : ℝ ↦ (∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ i' : Fin 4,
            c m' n' i' * realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) *
          realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂])
        (fun _ ↦ 0) (Set.uIcc (-lam₁ / 2) (lam₁ / 2)) := fun z₁ hz₁ ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hz₁; simp [hZero z₁ hz₁ z₂ hz₂]
    rw [intervalIntegral.integral_congr hCongr₁, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hCongr₂, intervalIntegral.integral_zero, mul_zero]

/-- Exact quadratic $L^2$ Parseval energy identity for finite real 2D Fourier expansions on
$[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$. -/
theorem realFourierBasis2D_parseval_finiteSum {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (k : ℕ) (α : ℕ → ℕ → Fin 4 → ℝ) :
    (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
      ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
        (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
          α m n i * realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) ^ 2) =
      ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
        if IsActiveFourierMode m n i then (lam₁ * lam₂ / fourierKappa m n) * (α m n i) ^ 2
        else 0 := by
  have hExpand : ∀ z₁ z₂ : ℝ,
      (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
          α m n i * realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) ^ 2 =
      ∑ p ∈ modeBox k,
        α p.1 p.2.1 p.2.2 *
          ((∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ i' : Fin 4,
              α m' n' i' * realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) *
            realFourierBasis2D lam₁ lam₂ p.1 p.2.1 p.2.2 !₂[z₁, z₂]) := by
    intro z₁ z₂
    let S := ∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ i' : Fin 4,
      α m' n' i' * realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]
    have hbox : S = ∑ p ∈ modeBox k,
        α p.1 p.2.1 p.2.2 * realFourierBasis2D lam₁ lam₂ p.1 p.2.1 p.2.2 !₂[z₁, z₂] :=
      sum_modeBox k fun m n i ↦ α m n i * realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]
    calc S ^ 2 = S * S := sq S
      _ = S * ∑ p ∈ modeBox k,
            α p.1 p.2.1 p.2.2 * realFourierBasis2D lam₁ lam₂ p.1 p.2.1 p.2.2 !₂[z₁, z₂] := by
          conv_rhs => rw [← hbox]
      _ = ∑ p ∈ modeBox k, α p.1 p.2.1 p.2.2 *
            (S * realFourierBasis2D lam₁ lam₂ p.1 p.2.1 p.2.2 !₂[z₁, z₂]) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hExpand]
  rw [iteratedIntegral_finsetSum, sum_modeBox]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases mem_modeBox_iff.mp hp with ⟨hm, hn⟩
    simp_rw [intervalIntegral.integral_const_mul]
    rw [finiteFourierSum_inner_integral hlam₁ hlam₂ k α hm hn]
    split_ifs <;> ring
  · intro p _
    have hSumCont : Continuous fun x : ℝ × ℝ ↦
        ∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ i' : Fin 4,
          α m' n' i' * realFourierBasis2D lam₁ lam₂ m' n' i' !₂[x.1, x.2] :=
      continuous_finsetSum _ fun m' _ ↦ continuous_finsetSum _ fun n' _ ↦
        continuous_finsetSum _ fun i' _ ↦ continuous_const.mul
          ((continuous_realFourierBasis2D lam₁ lam₂ m' n' i').comp continuous_plane2_pair)
    exact continuous_const.mul
      (hSumCont.mul ((continuous_realFourierBasis2D lam₁ lam₂ p.1 p.2.1 p.2.2).comp
        continuous_plane2_pair))

/-- Orthonormalized real 2D Fourier basis function
$\tilde\varphi_{mni}(z) = \sqrt{\kappa_{mn} / (\lambda_1 \lambda_2)}\,\varphi_{mni}(z)$. -/
noncomputable def normalizedFourierBasis2D (lam₁ lam₂ : ℝ) (m n : ℕ) (i : Fin 4) (z : Plane2) :
    ℝ :=
  Real.sqrt (fourierKappa m n / (lam₁ * lam₂)) * realFourierBasis2D lam₁ lam₂ m n i z

theorem normalizedFourierBasis2D_def (lam₁ lam₂ : ℝ) (m n : ℕ) (i : Fin 4) (z : Plane2) :
    normalizedFourierBasis2D lam₁ lam₂ m n i z =
      Real.sqrt (fourierKappa m n / (lam₁ * lam₂)) * realFourierBasis2D lam₁ lam₂ m n i z := rfl

/-- Distinct normalized real 2D Fourier modes are orthogonal on
$[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$. -/
theorem normalizedFourierBasis2D_orthogonal {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {m n : ℕ} {i : Fin 4} {m' n' : ℕ} {i' : Fin 4} (hne : (m, n, i) ≠ (m', n', i')) :
    (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2), ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
      normalizedFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂] *
        normalizedFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) = 0 := by
  have hrew : ∀ z₁ z₂ : ℝ, normalizedFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂] *
      normalizedFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂] =
      (Real.sqrt (fourierKappa m n / (lam₁ * lam₂)) *
        Real.sqrt (fourierKappa m' n' / (lam₁ * lam₂))) *
        (realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂] *
          realFourierBasis2D lam₁ lam₂ m' n' i' !₂[z₁, z₂]) :=
    fun _ _ ↦ by simp only [normalizedFourierBasis2D_def]; ring
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  rw [realFourierBasis2D_orthogonal hlam₁ hlam₂ hne, mul_zero]

/-- Every active normalized real 2D Fourier mode has unit squared $L^2$ norm on
$[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$. -/
theorem normalizedFourierBasis2D_sq_integral {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (m n : ℕ) (i : Fin 4) :
    (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2), ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
      (normalizedFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) ^ 2) =
      if IsActiveFourierMode m n i then 1 else 0 := by
  have hPos : 0 ≤ fourierKappa m n / (lam₁ * lam₂) :=
    div_nonneg (fourierKappa_pos m n).le (mul_pos hlam₁ hlam₂).le
  simp_rw [show ∀ z₁ z₂ : ℝ, (normalizedFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) ^ 2 =
    (fourierKappa m n / (lam₁ * lam₂)) * (realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) ^ 2 from
    fun _ _ ↦ by rw [normalizedFourierBasis2D_def, mul_pow, Real.sq_sqrt hPos],
    intervalIntegral.integral_const_mul, realFourierBasis2D_sq_integral hlam₁ hlam₂]
  split_ifs
  · have hκ := fourierKappa_ne_zero m n
    have hlam := mul_ne_zero hlam₁.ne' hlam₂.ne'
    field_simp [hκ, hlam]
  · ring

/-- Unit-weight Parseval identity for finite expansions in the orthonormalized 2D Fourier basis. -/
theorem normalizedFourierBasis2D_parseval_finiteSum {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (k : ℕ) (α : ℕ → ℕ → Fin 4 → ℝ) :
    (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2), ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
      (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
        α m n i * normalizedFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) ^ 2) =
      ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
        if IsActiveFourierMode m n i then (α m n i) ^ 2 else 0 := by
  simp_rw [show ∀ z₁ z₂ : ℝ,
    (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
      α m n i * normalizedFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) =
    (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
      (α m n i * Real.sqrt (fourierKappa m n / (lam₁ * lam₂))) *
        realFourierBasis2D lam₁ lam₂ m n i !₂[z₁, z₂]) from
    fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [normalizedFourierBasis2D_def]; ring]
  rw [realFourierBasis2D_parseval_finiteSum hlam₁ hlam₂]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [mul_pow, Real.sq_sqrt (div_nonneg (fourierKappa_pos m n).le (mul_pos hlam₁ hlam₂).le)]
    have hκ := fourierKappa_ne_zero m n
    have hlam := mul_ne_zero hlam₁.ne' hlam₂.ne'
    field_simp [hκ, hlam]
  · rfl

/-! ### Exact $4 \times 4$ shift matrix $\bar{A}_{mn}$, convolution reduction, and erratum -/

/-- Exact $4 \times 4$ Fourier shift/convolution coupling matrix $\bar{A}_{mn}$ built from a mode
vector `aCoeff = ![a₁, a₂, a₃, a₄]`. -/
def fourierConvMatrix (aCoeff : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![aCoeff 3, aCoeff 2, aCoeff 1, aCoeff 0;
     -aCoeff 2, aCoeff 3, -aCoeff 0, aCoeff 1;
     -aCoeff 1, -aCoeff 0, aCoeff 3, aCoeff 2;
     aCoeff 0, -aCoeff 1, -aCoeff 2, aCoeff 3]

theorem fourierConvMatrix_def (aCoeff : Fin 4 → ℝ) :
    fourierConvMatrix aCoeff =
      !![aCoeff 3, aCoeff 2, aCoeff 1, aCoeff 0;
         -aCoeff 2, aCoeff 3, -aCoeff 0, aCoeff 1;
         -aCoeff 1, -aCoeff 0, aCoeff 3, aCoeff 2;
         aCoeff 0, -aCoeff 1, -aCoeff 2, aCoeff 3] := rfl

@[simp, grind =]
theorem fourierConvMatrix_zero : fourierConvMatrix 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fourierConvMatrix]

theorem fourierConvMatrix_add (a b : Fin 4 → ℝ) :
    fourierConvMatrix (a + b) = fourierConvMatrix a + fourierConvMatrix b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fourierConvMatrix] <;> ring

theorem fourierConvMatrix_smul (c : ℝ) (a : Fin 4 → ℝ) :
    fourierConvMatrix (c • a) = c • fourierConvMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fourierConvMatrix]

/-- For pure cosine-cosine unit mode `Pi.single 3 1`, `fourierConvMatrix` is the $4 \times 4$
identity matrix. -/
@[simp, grind =]
theorem fourierConvMatrix_single_three :
    fourierConvMatrix (Pi.single 3 (1 : ℝ)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fourierConvMatrix]

/-- Whenever the odd parity components $a_2, a_3$ vanish (`aCoeff 1 = 0` and `aCoeff 2 = 0`),
`fourierConvMatrix aCoeff` is symmetric. -/
theorem fourierConvMatrix_transpose_of_odd_eq_zero {aCoeff : Fin 4 → ℝ}
    (h1 : aCoeff 1 = 0) (h2 : aCoeff 2 = 0) :
    (fourierConvMatrix aCoeff)ᵀ = fourierConvMatrix aCoeff := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fourierConvMatrix, h1, h2]

/-- Exact trigonometric shift expansion: for all $\lambda_1, \lambda_2 \in \mathbb{R}$, $m, n \in
\mathbb{N}$, `aCoeff : Fin 4 → ℝ`, and $z, \tilde z \in \mathbb{R}^2$,
$\sum_j a_j \varphi_{mnj}(z - \tilde z) = \sum_i (\bar{A}_{mn} \varphi_{mn}(\tilde z))_i
\varphi_{mni}(z)$. -/
theorem fourierBasis_sub_sum_eq (lam₁ lam₂ : ℝ) (m n : ℕ) (aCoeff : Fin 4 → ℝ)
    (z zTilde : Plane2) :
    ∑ j : Fin 4, aCoeff j * realFourierBasis2D lam₁ lam₂ m n j (z - zTilde) =
      ∑ i : Fin 4,
        (fourierConvMatrix aCoeff *ᵥ fun l ↦ realFourierBasis2D lam₁ lam₂ m n l zTilde) i *
          realFourierBasis2D lam₁ lam₂ m n i z := by
  simp only [Fin.sum_univ_four, Matrix.mulVec, dotProduct]
  simp only [fourierConvMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, realFourierBasis2D_zero, realFourierBasis2D_one, realFourierBasis2D_two,
    realFourierBasis2D_three, PiLp.sub_apply]
  rw [show 2 * Real.pi * (m : ℝ) * (z 0 - zTilde 0) / lam₁ =
        2 * Real.pi * (m : ℝ) * z 0 / lam₁ - 2 * Real.pi * (m : ℝ) * zTilde 0 / lam₁ by ring,
      show 2 * Real.pi * (n : ℝ) * (z 1 - zTilde 1) / lam₂ =
        2 * Real.pi * (n : ℝ) * z 1 / lam₂ - 2 * Real.pi * (n : ℝ) * zTilde 1 / lam₂ by ring,
      Real.sin_sub, Real.sin_sub, Real.cos_sub, Real.cos_sub]
  ring

/-- Shifted Fourier coefficient vector $\hat{a}_{mn}(\tilde z) = \bar{A}_{mn}\,\varphi_{mn}(\tilde
z)$ representing $z \mapsto \sum_j a_{mnj} \varphi_{mnj}(z - \tilde z)$ in the $\varphi_{mni}(z)$
basis. -/
noncomputable def fourierShiftedCoeff (lam₁ lam₂ : ℝ) (aCoeff : Fin 4 → ℝ) (m n : ℕ)
    (zTilde : Plane2) : Fin 4 → ℝ :=
  fourierConvMatrix aCoeff *ᵥ fun l ↦ realFourierBasis2D lam₁ lam₂ m n l zTilde

@[simp, grind =]
theorem fourierShiftedCoeff_apply (lam₁ lam₂ : ℝ) (aCoeff : Fin 4 → ℝ) (m n : ℕ)
    (zTilde : Plane2) (i : Fin 4) :
    fourierShiftedCoeff lam₁ lam₂ aCoeff m n zTilde i =
      (fourierConvMatrix aCoeff *ᵥ fun l ↦ realFourierBasis2D lam₁ lam₂ m n l zTilde) i := rfl

/-- Exact 4-vector mode convolution operator mapping $\alpha_{mn}$ to the Fourier coefficients of
$\iint (\sum_j a_{mnj} \varphi_{mnj}(z - z')) (\sum_l \alpha_{mnl} \varphi_{mnl}(z'))\,\mathrm{d}z'$
on $[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$. -/
noncomputable def fourierConvStep (lam₁ lam₂ : ℝ) (aCoeff : Fin 4 → ℝ) (m n : ℕ)
    (αMode : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fourierConvMatrix aCoeff *ᵥ fun l ↦
    (if IsActiveFourierMode m n l then lam₁ * lam₂ / fourierKappa m n else 0) * αMode l

@[simp, grind =]
theorem fourierConvStep_apply (lam₁ lam₂ : ℝ) (aCoeff : Fin 4 → ℝ) (m n : ℕ)
    (αMode : Fin 4 → ℝ) (i : Fin 4) :
    fourierConvStep lam₁ lam₂ aCoeff m n αMode i =
      (fourierConvMatrix aCoeff *ᵥ fun l ↦
        (if IsActiveFourierMode m n l then lam₁ * lam₂ / fourierKappa m n else 0) * αMode l) i :=
  rfl

/-- On every interior mode $m \ge 1, n \ge 1$, `fourierConvStep` simplifies to
$(\lambda_1 \lambda_2 / 4) \cdot (\bar{A}_{mn} \alpha_{mn})$. -/
theorem fourierConvStep_of_pos (lam₁ lam₂ : ℝ) (aCoeff : Fin 4 → ℝ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (αMode : Fin 4 → ℝ) :
    fourierConvStep lam₁ lam₂ aCoeff m n αMode =
      (lam₁ * lam₂ / 4) • (fourierConvMatrix aCoeff *ᵥ αMode) := by
  have hvec : (fun l : Fin 4 ↦
      (if IsActiveFourierMode m n l then lam₁ * lam₂ / fourierKappa m n else 0) * αMode l) =
      (lam₁ * lam₂ / 4) • αMode := by
    ext l
    have hAct : IsActiveFourierMode m n l := isActiveFourierMode_of_pos hm hn l
    rw [fourierKappa_of_ne_zero (by omega) (by omega)]
    split_ifs
    rfl
  rw [fourierConvStep, hvec, Matrix.mulVec_smul]

/-- Exact 2D Fourier convolution integral theorem on
$[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$. -/
theorem fourierBasis_conv_integral_eq {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (k : ℕ) (a α : ℕ → ℕ → Fin 4 → ℝ) (z : Plane2) :
    (∫ z₂' in (-lam₂ / 2)..(lam₂ / 2),
      ∫ z₁' in (-lam₁ / 2)..(lam₁ / 2),
        (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ j : Fin 4,
          a m n j * realFourierBasis2D lam₁ lam₂ m n j (z - !₂[z₁', z₂'])) *
        (∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ j' : Fin 4,
          α m' n' j' * realFourierBasis2D lam₁ lam₂ m' n' j' !₂[z₁', z₂'])) =
      ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
        (fourierConvMatrix (a m n) *ᵥ fun l ↦
          (if IsActiveFourierMode m n l then lam₁ * lam₂ / fourierKappa m n else 0) * α m n l) i *
          realFourierBasis2D lam₁ lam₂ m n i z := by
  let g : ℝ → ℝ → ℝ := fun z₁' z₂' ↦ ∑ m' ∈ Finset.range (k + 1),
    ∑ n' ∈ Finset.range (k + 1), ∑ j' : Fin 4,
      α m' n' j' * realFourierBasis2D lam₁ lam₂ m' n' j' !₂[z₁', z₂']
  have hgCont : Continuous fun x : ℝ × ℝ ↦ g x.1 x.2 :=
    continuous_finsetSum _ fun m' _ ↦ continuous_finsetSum _ fun n' _ ↦
      continuous_finsetSum _ fun j' _ ↦ continuous_const.mul
        ((continuous_realFourierBasis2D lam₁ lam₂ m' n' j').comp continuous_plane2_pair)
  let F : (ℕ × ℕ × Fin 4) × Fin 4 → ℝ → ℝ → ℝ := fun pl z₁' z₂' ↦
    (fourierConvMatrix (a pl.1.1 pl.1.2.1) pl.1.2.2 pl.2 *
        realFourierBasis2D lam₁ lam₂ pl.1.1 pl.1.2.1 pl.1.2.2 z) *
      (g z₁' z₂' * realFourierBasis2D lam₁ lam₂ pl.1.1 pl.1.2.1 pl.2 !₂[z₁', z₂'])
  have hFlat : ∀ z₁' z₂' : ℝ,
      (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ j : Fin 4,
          a m n j * realFourierBasis2D lam₁ lam₂ m n j (z - !₂[z₁', z₂'])) * g z₁' z₂' =
      ∑ pl ∈ modeBox k ×ˢ (Finset.univ : Finset (Fin 4)), F pl z₁' z₂' := by
    intro z₁' z₂'
    have hShift :
        (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ j : Fin 4,
          a m n j * realFourierBasis2D lam₁ lam₂ m n j (z - !₂[z₁', z₂'])) =
        ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
          (fourierConvMatrix (a m n) *ᵥ fun l ↦
            realFourierBasis2D lam₁ lam₂ m n l !₂[z₁', z₂']) i *
            realFourierBasis2D lam₁ lam₂ m n i z :=
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
        fourierBasis_sub_sum_eq lam₁ lam₂ m n (a m n) z !₂[z₁', z₂']
    rw [hShift, sum_modeBox, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, F]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  change (∫ z₂' in (-lam₂ / 2)..(lam₂ / 2), ∫ z₁' in (-lam₁ / 2)..(lam₁ / 2), _ * g z₁' z₂') = _
  simp_rw [hFlat]
  rw [iteratedIntegral_finsetSum, Finset.sum_product, sum_modeBox]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases mem_modeBox_iff.mp hp with ⟨hm, hn⟩
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, F]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [intervalIntegral.integral_const_mul]
    rw [finiteFourierSum_inner_integral hlam₁ hlam₂ k α hm hn]; ring
  · intro pl _
    exact continuous_const.mul (hgCont.mul
      ((continuous_realFourierBasis2D lam₁ lam₂ pl.1.1 pl.1.2.1 pl.2).comp continuous_plane2_pair))

/-- Single-mode interior specialization ($m \ge 1, n \ge 1$): the 2D convolution integral of
$(\sum_j a_j \varphi_{mnj}(z - z')) (\sum_{j'} \alpha_{j'} \varphi_{mnj'}(z'))$ equals
$\sum_i \bigl((\lambda_1 \lambda_2 / 4) (\bar{A}_{mn} \alpha)_i\bigr) \varphi_{mni}(z)$. -/
theorem fourierBasis_conv_integral_interior_eq {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (aMode αMode : Fin 4 → ℝ)
    (z : Plane2) :
    (∫ z₂' in (-lam₂ / 2)..(lam₂ / 2),
      ∫ z₁' in (-lam₁ / 2)..(lam₁ / 2),
        (∑ j : Fin 4, aMode j * realFourierBasis2D lam₁ lam₂ m n j (z - !₂[z₁', z₂'])) *
        (∑ j' : Fin 4, αMode j' * realFourierBasis2D lam₁ lam₂ m n j' !₂[z₁', z₂'])) =
      ∑ i : Fin 4, ((lam₁ * lam₂ / 4) • (fourierConvMatrix aMode *ᵥ αMode)) i *
        realFourierBasis2D lam₁ lam₂ m n i z := by
  let k := max m n
  let extendMode (v : Fin 4 → ℝ) : ℕ → ℕ → Fin 4 → ℝ :=
    fun m' n' j ↦ if m' = m ∧ n' = n then v j else 0
  have hm_mem : m ∈ Finset.range (k + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left m n))
  have hn_mem : n ∈ Finset.range (k + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right m n))
  have hCollapse : ∀ (v : Fin 4 → ℝ) (z' : Plane2),
      (∑ m' ∈ Finset.range (k + 1), ∑ n' ∈ Finset.range (k + 1), ∑ j : Fin 4,
        extendMode v m' n' j * realFourierBasis2D lam₁ lam₂ m' n' j z') =
      ∑ j : Fin 4, v j * realFourierBasis2D lam₁ lam₂ m n j z' := fun v z' ↦ by
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single n]
      · simp [extendMode]
      · intro n' _ hn'; simp [extendMode, hn']
      · exact fun hNot ↦ absurd hn_mem hNot
    · exact fun m' _ hm' ↦ Finset.sum_eq_zero fun n' _ ↦ by simp [extendMode, hm']
    · exact fun hNot ↦ absurd hm_mem hNot
  simp_rw [← hCollapse aMode, ← hCollapse αMode]
  rw [fourierBasis_conv_integral_eq hlam₁ hlam₂ k (extendMode aMode) (extendMode αMode) z,
    Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single n]
    · rw [show extendMode aMode m n = aMode from funext fun j ↦ by simp [extendMode],
        show extendMode αMode m n = αMode from funext fun j ↦ by simp [extendMode],
        ← fourierConvStep, fourierConvStep_of_pos lam₁ lam₂ aMode hm hn αMode]
    · intro n' _ hn'
      rw [show extendMode αMode m n' = 0 from funext fun j ↦ by simp [extendMode, hn']]
      simp [Matrix.mulVec, dotProduct]
    · exact fun hNot ↦ absurd hn_mem hNot
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun n' _ ↦ ?_
    rw [show extendMode αMode m' n' = 0 from funext fun j ↦ by simp [extendMode, hm']]
    simp [Matrix.mulVec, dotProduct]
  · exact fun hNot ↦ absurd hm_mem hNot

/-- Source erratum witness: on $\lambda_1 = \lambda_2 = 1$, interior mode $m = n = 1$, pure
cosine-cosine coefficients $a_{11} = \alpha_{11} = e_4$, and $z = 0$, the exact convolution
integral equals $1/4$, whereas the unnormalized prefactor $4 \lambda_1 \lambda_2$ gives $4 \ne
1/4$. -/
theorem fourierBasis_conv_integral_ne_paper_factor :
    let aMode : Fin 4 → ℝ := Pi.single 3 1
    let αMode : Fin 4 → ℝ := Pi.single 3 1
    (∫ z₂' in (-(1 : ℝ) / 2)..((1 : ℝ) / 2),
      ∫ z₁' in (-(1 : ℝ) / 2)..((1 : ℝ) / 2),
        (∑ j : Fin 4, aMode j * realFourierBasis2D 1 1 1 1 j (0 - !₂[z₁', z₂'])) *
        (∑ j' : Fin 4, αMode j' * realFourierBasis2D 1 1 1 1 j' !₂[z₁', z₂'])) = 1 / 4 ∧
    (∑ i : Fin 4, (4 : ℝ) * 1 * 1 * (fourierConvMatrix aMode *ᵥ αMode) i *
        realFourierBasis2D 1 1 1 1 i 0) = 4 ∧ (1 / 4 : ℝ) ≠ 4 := by
  dsimp only
  have hExact := fourierBasis_conv_integral_interior_eq zero_lt_one zero_lt_one (le_refl 1)
    (le_refl 1) (Pi.single 3 1) (Pi.single 3 1) 0
  refine ⟨hExact.trans ?_, ?_, by norm_num⟩ <;>
    (rw [fourierConvMatrix_single_three, Matrix.one_mulVec]; simp [Fin.sum_univ_four])

/-! ### Finite-dimensional quadratic program constraints and convexity -/

/-- Trajectory of spatial Fourier state-response coefficients $\alpha^{(1)}, \dots, \alpha^{(T+1)}$
truncated at order $k$ across horizon $T + 1$. -/
abbrev FourierStateSeq (T k : ℕ) : Type :=
  Fin (T + 1) → Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ

/-- Trajectory of finite-dimensional actuator control vectors $\vartheta_u^{(0)}, \dots,
\vartheta_u^{(T)}$ in $\mathbb{R}^{n_u}$. -/
abbrev FourierControlSeq (T nu : ℕ) : Type :=
  Fin (T + 1) → EuclideanSpace ℝ (Fin nu)

/-- Joint optimization variable $(\alpha, \vartheta_u)$ of the truncated Fourier quadratic program.
-/
abbrev FourierQPVar (T k nu : ℕ) : Type :=
  FourierStateSeq T k × FourierControlSeq T nu

/-- Affine Fourier-coefficient system-level parameterization feasible set at fixed disturbance
location $\tilde z$:
- initial constraint $\alpha_{mni}^{(1)} = \hat{a}_{mni}(\tilde z) + \sum_l b_{mnil}
  \vartheta_u^{(0)}(\tilde z)_l$;
- recursive convolution constraint $\alpha_{mni}^{(t+2)} = (\mathrm{convStep}_{mn}
  \alpha_{mn}^{(t+1)})_i + \sum_l b_{mnil} \vartheta_u^{(t+1)}(\tilde z)_l$. -/
def fourierSLPConstraintSet {T k nu : ℕ} (lam₁ lam₂ : ℝ)
    (a : Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ)
    (b : Fin (k + 1) → Fin (k + 1) → Fin 4 → Fin nu → ℝ)
    (zTilde : Plane2) : Set (FourierQPVar T k nu) :=
  {x |
    (∀ (m n : Fin (k + 1)) (i : Fin 4),
      x.1 0 m n i =
        fourierShiftedCoeff lam₁ lam₂ (a m n) m.1 n.1 zTilde i +
          ∑ l : Fin nu, b m n i l * x.2 0 l) ∧
    (∀ (t : Fin T) (m n : Fin (k + 1)) (i : Fin 4),
      x.1 t.succ m n i =
        fourierConvStep lam₁ lam₂ (a m n) m.1 n.1 (x.1 t.castSucc m n) i +
          ∑ l : Fin nu, b m n i l * x.2 t.succ l)}

theorem mem_fourierSLPConstraintSet_iff {T k nu : ℕ} {lam₁ lam₂ : ℝ}
    {a : Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ}
    {b : Fin (k + 1) → Fin (k + 1) → Fin 4 → Fin nu → ℝ}
    {zTilde : Plane2} {x : FourierQPVar T k nu} :
    x ∈ fourierSLPConstraintSet lam₁ lam₂ a b zTilde ↔
      (∀ (m n : Fin (k + 1)) (i : Fin 4),
        x.1 0 m n i =
          fourierShiftedCoeff lam₁ lam₂ (a m n) m.1 n.1 zTilde i +
            ∑ l : Fin nu, b m n i l * x.2 0 l) ∧
      (∀ (t : Fin T) (m n : Fin (k + 1)) (i : Fin 4),
        x.1 t.succ m n i =
          fourierConvStep lam₁ lam₂ (a m n) m.1 n.1 (x.1 t.castSucc m n) i +
            ∑ l : Fin nu, b m n i l * x.2 t.succ l) := Iff.rfl

/-- Non-vacuity of the affine Fourier constraint set: `fourierSLPConstraintSet` is nonempty for all
dimensions, parameters, and disturbance locations. -/
theorem fourierSLPConstraintSet_nonempty {T k nu : ℕ} (lam₁ lam₂ : ℝ)
    (a : Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ)
    (b : Fin (k + 1) → Fin (k + 1) → Fin 4 → Fin nu → ℝ)
    (zTilde : Plane2) :
    (fourierSLPConstraintSet (T := T) lam₁ lam₂ a b zTilde).Nonempty := by
  induction T with
  | zero =>
    refine ⟨(fun _ m n i ↦
      fourierShiftedCoeff lam₁ lam₂ (a m n) m.1 n.1 zTilde i, 0), ?_⟩
    rw [mem_fourierSLPConstraintSet_iff]
    exact ⟨fun _ _ _ ↦ by simp, fun t ↦ Fin.elim0 t⟩
  | succ T' ih =>
    rcases ih with ⟨⟨αPrev, uPrev⟩, hPrev⟩
    rw [mem_fourierSLPConstraintSet_iff] at hPrev
    let uNext : FourierControlSeq (T' + 1) nu := Fin.snoc uPrev 0
    let αNext : FourierStateSeq (T' + 1) k :=
      Fin.snoc αPrev fun m n i ↦
        fourierConvStep lam₁ lam₂ (a m n) m.1 n.1 (αPrev (Fin.last T') m n) i
    refine ⟨(αNext, uNext), ?_⟩
    rw [mem_fourierSLPConstraintSet_iff]
    constructor
    · intro m n i
      have h0 : (0 : Fin (T' + 2)) = (0 : Fin (T' + 1)).castSucc := rfl
      simp only [αNext, uNext, h0, Fin.snoc_castSucc]
      exact hPrev.1 m n i
    · intro t m n i
      refine Fin.lastCases (by simp [αNext, uNext]) (fun s ↦ ?_) t
      have hs1 : s.castSucc.succ = s.succ.castSucc := rfl
      simp only [αNext, uNext, hs1, Fin.snoc_castSucc]
      exact hPrev.2 s m n i

private theorem fourierConvStep_linear_combo (lam₁ lam₂ : ℝ) (aCoeff : Fin 4 → ℝ) (m n : ℕ)
    (c₁ c₂ : ℝ) (α₁ α₂ : Fin 4 → ℝ) (i : Fin 4) :
    fourierConvStep lam₁ lam₂ aCoeff m n (fun l ↦ c₁ * α₁ l + c₂ * α₂ l) i =
      c₁ * fourierConvStep lam₁ lam₂ aCoeff m n α₁ i +
        c₂ * fourierConvStep lam₁ lam₂ aCoeff m n α₂ i := by
  simp only [fourierConvStep_apply, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The affine Fourier-coefficient SLP constraint set is convex over $\mathbb{R}$. -/
theorem convex_fourierSLPConstraintSet {T k nu : ℕ} (lam₁ lam₂ : ℝ)
    (a : Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ)
    (b : Fin (k + 1) → Fin (k + 1) → Fin 4 → Fin nu → ℝ)
    (zTilde : Plane2) :
    Convex ℝ (fourierSLPConstraintSet (T := T) lam₁ lam₂ a b zTilde) := by
  intro x hx y hy c₁ c₂ _ _ hc
  rw [mem_fourierSLPConstraintSet_iff] at hx hy ⊢
  have hActCombo : ∀ (u v : EuclideanSpace ℝ (Fin nu)) (m n : Fin (k + 1)) (i : Fin 4),
      (∑ l : Fin nu, b m n i l * (c₁ * u l + c₂ * v l)) =
        c₁ * (∑ l : Fin nu, b m n i l * u l) + c₂ * (∑ l : Fin nu, b m n i l * v l) := by
    intro u v m n i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · intro m n i
    change c₁ * x.1 0 m n i + c₂ * y.1 0 m n i =
      fourierShiftedCoeff lam₁ lam₂ (a m n) m.1 n.1 zTilde i +
        ∑ l : Fin nu, b m n i l * (c₁ * x.2 0 l + c₂ * y.2 0 l)
    rw [hx.1 m n i, hy.1 m n i, hActCombo]
    linear_combination fourierShiftedCoeff lam₁ lam₂ (a m n) m.1 n.1 zTilde i * hc
  · intro t m n i
    change c₁ * x.1 t.succ m n i + c₂ * y.1 t.succ m n i =
      fourierConvStep lam₁ lam₂ (a m n) m.1 n.1
        (fun l ↦ c₁ * x.1 t.castSucc m n l + c₂ * y.1 t.castSucc m n l) i +
        ∑ l : Fin nu, b m n i l * (c₁ * x.2 t.succ l + c₂ * y.2 t.succ l)
    rw [hx.2 t m n i, hy.2 t m n i, fourierConvStep_linear_combo, hActCombo]
    ring

/-- Finite-dimensional quadratic program objective over Fourier coefficients and control vectors:
$J(\alpha, \vartheta_u) = \sum_{t=0}^T \bigl(Q \sum_{m,n,i} (\alpha_{mni}^{(t)})^2 +
R \|\vartheta_u^{(t)}\|_2^2\bigr)$. -/
noncomputable def fourierQPCost {T k nu : ℕ} (Q R : ℝ) (x : FourierQPVar T k nu) : ℝ :=
  ∑ t : Fin (T + 1),
    (Q * (∑ m : Fin (k + 1), ∑ n : Fin (k + 1), ∑ i : Fin 4, (x.1 t m n i) ^ 2) +
      R * ‖x.2 t‖ ^ 2)

theorem fourierQPCost_def {T k nu : ℕ} (Q R : ℝ) (x : FourierQPVar T k nu) :
    fourierQPCost Q R x =
      ∑ t : Fin (T + 1),
        (Q * (∑ m : Fin (k + 1), ∑ n : Fin (k + 1), ∑ i : Fin 4, (x.1 t m n i) ^ 2) +
          R * ‖x.2 t‖ ^ 2) := rfl

/-- Exact $L^2$-integrated quadratic program objective in the unnormalized real Fourier basis:
$J_{L^2}(\alpha, \vartheta_u) = \sum_{t=0}^T \bigl(Q \iint |\sum_{m,n,i} \alpha_{mni}^{(t)}
\varphi_{mni}(z)|^2\,\mathrm{d}z + R \|\vartheta_u^{(t)}\|_2^2\bigr)$. -/
noncomputable def fourierL2QPCost {T k nu : ℕ} (lam₁ lam₂ Q R : ℝ)
    (x : FourierQPVar T k nu) : ℝ :=
  ∑ t : Fin (T + 1),
    (Q * (∫ z₂ in (-lam₂ / 2)..(lam₂ / 2),
        ∫ z₁ in (-lam₁ / 2)..(lam₁ / 2),
          (∑ m : Fin (k + 1), ∑ n : Fin (k + 1), ∑ i : Fin 4,
            x.1 t m n i * realFourierBasis2D lam₁ lam₂ m.1 n.1 i !₂[z₁, z₂]) ^ 2) +
      R * ‖x.2 t‖ ^ 2)

private noncomputable def weightedStateQPCost {T k nu : ℕ}
    (w : Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ) (Q R : ℝ) (x : FourierQPVar T k nu) : ℝ :=
  ∑ t : Fin (T + 1),
    (Q * (∑ m : Fin (k + 1), ∑ n : Fin (k + 1), ∑ i : Fin 4, w m n i * (x.1 t m n i) ^ 2) +
      R * ‖x.2 t‖ ^ 2)

private theorem fourierQPCost_eq_weighted {T k nu : ℕ} (Q R : ℝ) (x : FourierQPVar T k nu) :
    fourierQPCost Q R x = weightedStateQPCost (fun _ _ _ ↦ 1) Q R x := by
  simp [fourierQPCost_def, weightedStateQPCost]

/-- By Parseval's identity, `fourierL2QPCost` equals the exact $\lambda_1 \lambda_2 / \kappa_{mn}$
weighted finite-dimensional quadratic form. -/
theorem fourierL2QPCost_eq_weighted_sum {T k nu : ℕ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (Q R : ℝ) (x : FourierQPVar T k nu) :
    fourierL2QPCost lam₁ lam₂ Q R x =
      ∑ t : Fin (T + 1),
        (Q * (∑ m : Fin (k + 1), ∑ n : Fin (k + 1), ∑ i : Fin 4,
            if IsActiveFourierMode m.1 n.1 i then
              (lam₁ * lam₂ / fourierKappa m.1 n.1) * (x.1 t m n i) ^ 2
            else 0) +
          R * ‖x.2 t‖ ^ 2) := by
  unfold fourierL2QPCost
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let αExt : ℕ → ℕ → Fin 4 → ℝ := fun m n i ↦
    if hm : m < k + 1 then
      if hn : n < k + 1 then x.1 t ⟨m, hm⟩ ⟨n, hn⟩ i else 0
    else 0
  have hαExt : ∀ (m n : Fin (k + 1)) (i : Fin 4), αExt m.1 n.1 i = x.1 t m n i := fun m n i ↦ by
    dsimp [αExt]
    split_ifs with hm hn
    · rfl
    · exact absurd n.isLt hn
    · exact absurd m.isLt hm
  have hSumEq : ∀ z : Plane2,
      (∑ m : Fin (k + 1), ∑ n : Fin (k + 1), ∑ i : Fin 4,
        x.1 t m n i * realFourierBasis2D lam₁ lam₂ m.1 n.1 i z) =
      (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), ∑ i : Fin 4,
        αExt m n i * realFourierBasis2D lam₁ lam₂ m n i z) := fun z ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hαExt]
  simp_rw [hSumEq]
  rw [realFourierBasis2D_parseval_finiteSum hlam₁ hlam₂ k αExt]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hαExt]

private theorem sq_combo_gap {a b u v : ℝ} (hab : a + b = 1) :
    a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb; ring

private theorem weightedStateQPCost_combo_gap {T k nu : ℕ}
    (w : Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ) (Q R : ℝ) {a b : ℝ} (hab : a + b = 1)
    (x y : FourierQPVar T k nu) :
    a * weightedStateQPCost w Q R x + b * weightedStateQPCost w Q R y -
        weightedStateQPCost w Q R (a • x + b • y) =
      a * b * weightedStateQPCost w Q R (x - y) := by
  simp only [weightedStateQPCost]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hControl : a * ‖x.2 t‖ ^ 2 + b * ‖y.2 t‖ ^ 2 - ‖a • x.2 t + b • y.2 t‖ ^ 2 =
      a * b * ‖x.2 t - y.2 t‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ sq_combo_gap hab
  have hState :
      a * (∑ m, ∑ n, ∑ i, w m n i * (x.1 t m n i) ^ 2) +
        b * (∑ m, ∑ n, ∑ i, w m n i * (y.1 t m n i) ^ 2) -
        (∑ m, ∑ n, ∑ i, w m n i * (a * x.1 t m n i + b * y.1 t m n i) ^ 2) =
      a * b * (∑ m, ∑ n, ∑ i, w m n i * (x.1 t m n i - y.1 t m n i) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun i _ ↦ by
        linear_combination w m n i * sq_combo_gap hab (u := x.1 t m n i) (v := y.1 t m n i)
  change a * (Q * _ + R * ‖x.2 t‖ ^ 2) + b * (Q * _ + R * ‖y.2 t‖ ^ 2) -
      (Q * (∑ m, ∑ n, ∑ i, w m n i * (a * x.1 t m n i + b * y.1 t m n i) ^ 2) +
        R * ‖a • x.2 t + b • y.2 t‖ ^ 2) =
    a * b * (Q * _ + R * ‖x.2 t - y.2 t‖ ^ 2)
  linear_combination Q * hState + R * hControl

/-- Exact Jensen quadratic gap identity for `fourierQPCost`: for $a + b = 1$,
$a J(x) + b J(y) - J(a x + b y) = a b J(x - y)$. -/
theorem fourierQPCost_combo_gap {T k nu : ℕ} (Q R : ℝ) {a b : ℝ} (hab : a + b = 1)
    (x y : FourierQPVar T k nu) :
    a * fourierQPCost Q R x + b * fourierQPCost Q R y - fourierQPCost Q R (a • x + b • y) =
      a * b * fourierQPCost Q R (x - y) := by
  simp only [fourierQPCost_eq_weighted]
  exact weightedStateQPCost_combo_gap (fun _ _ _ ↦ 1) Q R hab x y

/-- Nonnegativity of `fourierQPCost Q R` whenever $Q \ge 0$ and $R \ge 0$. -/
theorem fourierQPCost_nonneg {T k nu : ℕ} {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (x : FourierQPVar T k nu) :
    0 ≤ fourierQPCost Q R x :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg
    (mul_nonneg hQ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hR (sq_nonneg _))

/-- Strict positivity of `fourierQPCost Q R z` for any nonzero `z` when $Q > 0$ and $R > 0$. -/
theorem fourierQPCost_pos_of_ne_zero {T k nu : ℕ} {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R)
    {z : FourierQPVar T k nu} (hz : z ≠ 0) :
    0 < fourierQPCost Q R z := by
  by_contra hNotPos
  have hZero := le_antisymm (le_of_not_gt hNotPos) (fourierQPCost_nonneg hQ.le hR.le z)
  apply hz
  have hTermZero : ∀ t : Fin (T + 1),
      Q * (∑ m : Fin (k + 1), ∑ n : Fin (k + 1), ∑ i : Fin 4, (z.1 t m n i) ^ 2) +
        R * ‖z.2 t‖ ^ 2 = 0 := fun t ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg
      (mul_nonneg hQ.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hR.le (sq_nonneg _))).mp hZero t (Finset.mem_univ t)
  refine Prod.ext (funext fun t ↦ funext fun m ↦ funext fun n ↦ funext fun i ↦ ?_)
    (funext fun t ↦ ?_)
  · have ht := hTermZero t
    have hQSum : ∑ m', ∑ n', ∑ i', (z.1 t m' n' i') ^ 2 = 0 :=
      (mul_eq_zero.mp (by
        nlinarith [mul_nonneg hR.le (sq_nonneg ‖z.2 t‖),
          Finset.sum_nonneg fun m' (_ : m' ∈ Finset.univ) ↦
            Finset.sum_nonneg fun n' (_ : n' ∈ Finset.univ) ↦
              Finset.sum_nonneg fun i' (_ : i' ∈ Finset.univ) ↦ sq_nonneg (z.1 t m' n' i')] :
        Q * ∑ m', ∑ n', ∑ i', (z.1 t m' n' i') ^ 2 = 0)).resolve_left hQ.ne'
    have hm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hQSum m
      (Finset.mem_univ m)
    have hn := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hm n (Finset.mem_univ n)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hn i
      (Finset.mem_univ i))
  · have ht := hTermZero t
    have hNonneg1 : 0 ≤ Q * ∑ m', ∑ n', ∑ i', (z.1 t m' n' i') ^ 2 :=
      mul_nonneg hQ.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by nlinarith [sq_nonneg ‖z.2 t‖] : R * ‖z.2 t‖ ^ 2 = 0)).resolve_left
        hR.ne'))

/-- For $Q \ge 0$ and $R \ge 0$, `fourierQPCost Q R` is convex on `FourierQPVar T k nu`. -/
theorem convexOn_fourierQPCost {T k nu : ℕ} {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    ConvexOn ℝ Set.univ (fourierQPCost (T := T) (k := k) (nu := nu) Q R) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hGap := fourierQPCost_combo_gap Q R hab x y
  have hNonneg := mul_nonneg (mul_nonneg ha hb) (fourierQPCost_nonneg hQ hR (x - y))
  simp only [smul_eq_mul]; linarith

/-- For $Q \ge 0$ and $R \ge 0$, `fourierQPCost Q R` is convex on the affine SLP constraint set. -/
theorem convexOn_fourierQPCost_constraintSet {T k nu : ℕ} {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (lam₁ lam₂ : ℝ) (a : Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ)
    (b : Fin (k + 1) → Fin (k + 1) → Fin 4 → Fin nu → ℝ) (zTilde : Plane2) :
    ConvexOn ℝ (fourierSLPConstraintSet (T := T) lam₁ lam₂ a b zTilde) (fourierQPCost Q R) :=
  (convexOn_fourierQPCost hQ hR).subset (Set.subset_univ _)
    (convex_fourierSLPConstraintSet lam₁ lam₂ a b zTilde)

/-- For $Q > 0$ and $R > 0$, `fourierQPCost Q R` is strictly convex on `FourierQPVar T k nu`. -/
theorem strictConvexOn_fourierQPCost {T k nu : ℕ} {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    StrictConvexOn ℝ Set.univ (fourierQPCost (T := T) (k := k) (nu := nu) Q R) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hGap := fourierQPCost_combo_gap Q R hab x y
  have hPos := mul_pos (mul_pos ha hb)
    (fourierQPCost_pos_of_ne_zero hQ hR (sub_ne_zero.mpr hxy))
  simp only [smul_eq_mul]; linarith

/-- For $Q > 0$ and $R > 0$, `fourierQPCost Q R` is strictly convex on the affine SLP set. -/
theorem strictConvexOn_fourierQPCost_constraintSet {T k nu : ℕ} {Q R : ℝ} (hQ : 0 < Q)
    (hR : 0 < R) (lam₁ lam₂ : ℝ) (a : Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ)
    (b : Fin (k + 1) → Fin (k + 1) → Fin 4 → Fin nu → ℝ) (zTilde : Plane2) :
    StrictConvexOn ℝ (fourierSLPConstraintSet (T := T) lam₁ lam₂ a b zTilde)
      (fourierQPCost Q R) :=
  (strictConvexOn_fourierQPCost hQ hR).subset (Set.subset_univ _)
    (convex_fourierSLPConstraintSet lam₁ lam₂ a b zTilde)

/-- For $\lambda_1, \lambda_2 > 0$ and $Q, R \ge 0$, `fourierL2QPCost lam₁ lam₂ Q R` is convex. -/
theorem convexOn_fourierL2QPCost {T k nu : ℕ} {lam₁ lam₂ Q R : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    ConvexOn ℝ Set.univ (fourierL2QPCost (T := T) (k := k) (nu := nu) lam₁ lam₂ Q R) := by
  let w : Fin (k + 1) → Fin (k + 1) → Fin 4 → ℝ := fun m n i ↦
    if IsActiveFourierMode m.1 n.1 i then lam₁ * lam₂ / fourierKappa m.1 n.1 else 0
  have hEq : fourierL2QPCost (T := T) (k := k) (nu := nu) lam₁ lam₂ Q R =
      weightedStateQPCost w Q R := by
    ext x
    rw [fourierL2QPCost_eq_weighted_sum hlam₁ hlam₂, weightedStateQPCost]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 2
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; split_ifs <;> ring
  rw [hEq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hGap := weightedStateQPCost_combo_gap w Q R hab x y
  have hwNonneg : ∀ m n i, 0 ≤ w m n i := fun m n i ↦ by
    dsimp [w]; split_ifs
    · exact div_nonneg (mul_pos hlam₁ hlam₂).le (fourierKappa_pos m.1 n.1).le
    · exact le_rfl
  have hNonneg : 0 ≤ a * b * weightedStateQPCost w Q R (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (Finset.sum_nonneg fun _ _ ↦ add_nonneg
      (mul_nonneg hQ (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hwNonneg m n i) (sq_nonneg _)))
      (mul_nonneg hR (sq_nonneg _)))
  simp only [smul_eq_mul]; linarith

end Papers.arxiv_2410_02658
