module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Solvability
   of a class of systems of quadratic integral equations", arXiv:2403.07119,
   https://arxiv.org/abs/2403.07119v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_07119/README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineAlgebra
public import PaperLib.Analysis.Sobolev.RealLineMultiplier
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2403_07119.C1Ball

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Functional Setup, Assumptions, and Auxiliary Operator for Quadratic Integral Systems

This module formalizes the Sobolev functional spaces, norms, closed balls $B_\rho$, $I$, and
$D_M$, standing assumptions (Assumptions 1.1 and 1.2), constant $Q$, $W^{1,\infty}(\mathbb{R})$
multiplier example, composition operator $y \mapsto g_m(u_0(y) + v(y))$, auxiliary contraction
operator $\tau_g$, and pointwise equivalence between the quadratic integral system and its
perturbative fixed-point formulation from Section 1 of Yuming Chen and Vitali Vougalter,
*"Solvability of a class of systems of quadratic integral equations"* (`arXiv:2403.07119v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_07119.H1Vec`, `Papers.arxiv_2403_07119.norm_h1Vec_sq`,
  `Papers.arxiv_2403_07119.h1VecEval`,
  `Papers.arxiv_2403_07119.norm_h1VecEval_le_inv_sqrt_two_mul_norm`: the vector Sobolev space
  $H^1(\mathbb{R}, \mathbb{R}^N)$, its canonical continuous representative, and the vector Agmon
  bound.
- `Papers.arxiv_2403_07119.h1VecClosedBall`, `Papers.arxiv_2403_07119.baseEuclidBallRadius`,
  `Papers.arxiv_2403_07119.baseEuclidBall`,
  `Papers.arxiv_2403_07119.h1VecEval_add_mem_baseEuclidBall`: the closed Sobolev ball $B_\rho$
  and closed Euclidean ball $I$.
- `Papers.arxiv_2403_07119.Assumption1_1`, `Papers.arxiv_2403_07119.constQ`,
  `Papers.arxiv_2403_07119.constQ_pos_of_assumption1_1`,
  `Papers.arxiv_2403_07119.assumption1_1_of_w1InftyMul`,
  `Papers.arxiv_2403_07119.Assumption1_2`,
  `Papers.arxiv_2403_07119.pos_M_of_assumption1_2`: Assumptions 1.1 and 1.2, $Q > 0$, and the
  $W^{1,\infty}(\mathbb{R})$ multiplication operator instantiation.
- `Papers.arxiv_2403_07119.compLp2`, `Papers.arxiv_2403_07119.norm_compLp2_le`: the
  $L^2(\mathbb{R})$ composition $y \mapsto g_m(u_0(y) + v(y))$.
- `Papers.arxiv_2403_07119.tauOp`, `Papers.arxiv_2403_07119.h1VecEval_tauOp_of_mem`,
  `Papers.arxiv_2403_07119.IsPerturbativeSolutionPointwise`,
  `Papers.arxiv_2403_07119.IsQuadraticSystemSolutionPointwise`,
  `Papers.arxiv_2403_07119.isPerturbativeSolutionPointwise_iff_fixedPoint_tauOp`,
  `Papers.arxiv_2403_07119.isQuadraticSystemSolutionPointwise_add_iff_isPerturbativeSolution`:
  the auxiliary operator $\tau_g$ and pointwise equivalence of the perturbative and original
  quadratic integral systems.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`arXiv:2403.07119v1`):
- `\label{p}` (lines 70–73): `Papers.arxiv_2403_07119.IsQuadraticSystemSolutionPointwise`.
- `\label{vf}`, `\label{nvf2}`
  (lines 77–84, 151–172): `Papers.arxiv_2403_07119.H1Vec`,
  `Papers.arxiv_2403_07119.norm_h1Vec_sq`, `Papers.arxiv_2403_07119.h1VecEval`.
- Assumption 1.1 (lines 136–144): `Papers.arxiv_2403_07119.Assumption1_1`.
- `\label{11}` and `\label{Q}` (lines 175–184): `TauCeti.W1p.w1SumNorm`,
  `Papers.arxiv_2403_07119.constQ`, `Papers.arxiv_2403_07119.constQ_pos_of_assumption1_1`.
- `\label{T}` (lines 187–195): `Papers.arxiv_2403_07119.assumption1_1_of_w1InftyMul`.
- `\label{e}` (lines 201–204): `Papers.arxiv_2403_07119.norm_h1VecEval_le_inv_sqrt_two_mul_norm`.
- `\label{r}`, `\label{pert}` (lines 236–252):
  `Papers.arxiv_2403_07119.IsPerturbativeSolutionPointwise`,
  `Papers.arxiv_2403_07119.isQuadraticSystemSolutionPointwise_add_iff_isPerturbativeSolution`.
- `\label{b}` (lines 258–260): `Papers.arxiv_2403_07119.h1VecClosedBall`.
- `\label{aux}` (lines 265–268, 312–313): `Papers.arxiv_2403_07119.tauOp`,
  `Papers.arxiv_2403_07119.h1VecEval_tauOp_of_mem`,
  `Papers.arxiv_2403_07119.isPerturbativeSolutionPointwise_iff_fixedPoint_tauOp`.
- `\label{i}` (lines 274–277): `Papers.arxiv_2403_07119.baseEuclidBallRadius`,
  `Papers.arxiv_2403_07119.baseEuclidBall`,
  `Papers.arxiv_2403_07119.h1VecEval_add_mem_baseEuclidBall`.
- Assumption 1.2 (lines 304–308): `Papers.arxiv_2403_07119.Assumption1_2`,
  `Papers.arxiv_2403_07119.pos_M_of_assumption1_2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2403_07119

open TauCeti TauCeti.W1p

local instance instFactOneLeNNRealTwoSetup : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeENNRealTwoSetup : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Vector Sobolev space $H^1(\mathbb{R}, \mathbb{R}^N)$ and continuous representative -/

section VectorSobolev

/-- The vector Sobolev space $H^1(\mathbb{R}, \mathbb{R}^N) = (H^1(\mathbb{R}))^N$ equipped with
the Euclidean product norm
$\|u\|_{H^1(\mathbb{R}, \mathbb{R}^N)} = \bigl(\sum_{m=1}^N
\|u_m\|_{H^1(\mathbb{R})}^2\bigr)^{1/2}$. -/
abbrev H1Vec (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ W1p (volume : Measure ℝ) ⊤ 2)

variable {N : ℕ}

/-- Exact expansion of the squared $H^1(\mathbb{R}, \mathbb{R}^N)$ norm into the sum of squared
$L^2(\mathbb{R})$ norms of the components and their weak derivatives. -/
theorem norm_h1Vec_sq (u : H1Vec N) :
    ‖u‖ ^ 2 = (∑ m : Fin N, ‖h1ValueL (u m)‖ ^ 2) + ∑ m : Fin N, ‖h1DerivL (u m)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, norm_h1ValueL, norm_h1DerivL]

/-- Each component $u_m \in H^1(\mathbb{R})$ has norm bounded by
$\|u\|_{H^1(\mathbb{R}, \mathbb{R}^N)}$. -/
theorem norm_comp_le_norm_h1Vec (u : H1Vec N) (m : Fin N) :
    ‖u m‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u m

/-- Canonical continuous vector representative $x \mapsto (\tilde{u}_1(x), \dots, \tilde{u}_N(x))
\in \mathbb{R}^N$ of $u \in H^1(\mathbb{R}, \mathbb{R}^N)$. -/
@[expose] def h1VecEval (u : H1Vec N) (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun m : Fin N ↦ realLineEval (u m) x

/-- Componentwise evaluation of `h1VecEval`. -/
@[simp, grind =]
theorem h1VecEval_apply (u : H1Vec N) (x : ℝ) (m : Fin N) :
    h1VecEval u x m = realLineEval (u m) x :=
  rfl

/-- Continuity of `h1VecEval u` on $\mathbb{R}$. -/
theorem continuous_h1VecEval (u : H1Vec N) : Continuous (h1VecEval u) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp
    (continuous_pi fun m ↦ continuous_realLineEval (u m))

/-- Injectivity of the continuous representative map `h1VecEval`. -/
theorem h1VecEval_injective {N : ℕ} : Function.Injective (h1VecEval (N := N)) := by
  intro u v huv
  refine PiLp.ext fun m ↦ ?_
  exact realLineEval_injective (funext fun x ↦
    congrFun (congrArg WithLp.ofLp (congrFun huv x)) m)

/-- Pointwise evaluation of the zero vector function vanishes everywhere. -/
@[simp, grind =]
theorem h1VecEval_zero (x : ℝ) : h1VecEval (0 : H1Vec N) x = 0 := by
  ext m
  simp

/-- Pointwise evaluation is additive on $H^1(\mathbb{R}, \mathbb{R}^N)$. -/
@[simp, grind =]
theorem h1VecEval_add (u v : H1Vec N) (x : ℝ) :
    h1VecEval (u + v) x = h1VecEval u x + h1VecEval v x := by
  ext m
  exact realLineEval_add (u m) (v m) x

/-- Pointwise evaluation preserves differences on $H^1(\mathbb{R}, \mathbb{R}^N)$. -/
@[simp, grind =]
theorem h1VecEval_sub (u v : H1Vec N) (x : ℝ) :
    h1VecEval (u - v) x = h1VecEval u x - h1VecEval v x := by
  ext m
  exact realLineEval_sub (u m) (v m) x

/-- Vector Agmon--Sobolev inequality: for every $u \in H^1(\mathbb{R}, \mathbb{R}^N)$ and every
$x \in \mathbb{R}$,
$|u(x)|_{\mathbb{R}^N} \le \frac{1}{\sqrt{2}} \|u\|_{H^1(\mathbb{R}, \mathbb{R}^N)}$. -/
theorem norm_h1VecEval_le_inv_sqrt_two_mul_norm (u : H1Vec N) (x : ℝ) :
    ‖h1VecEval u x‖ ≤ (Real.sqrt 2)⁻¹ * ‖u‖ := by
  have hsq : ‖h1VecEval u x‖ ^ 2 ≤ ((Real.sqrt 2)⁻¹ * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, inv_pow,
      Real.sq_sqrt (by norm_num), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Real.norm_eq_abs]
    have hm := abs_realLineEval_le_inv_sqrt_two_mul_norm (u m) x
    have hmsq : |realLineEval (u m) x| ^ 2 ≤ ((Real.sqrt 2)⁻¹ * ‖u m‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)] at hmsq
    exact hmsq
  have hrhs_nn : 0 ≤ (Real.sqrt 2)⁻¹ * ‖u‖ :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)) (norm_nonneg u)
  nlinarith [norm_nonneg (h1VecEval u x), hrhs_nn]

end VectorSobolev

/-! ### 2. Closed Sobolev ball $B_\rho$ and closed Euclidean ball $I$ -/

section Balls

variable {N : ℕ}

/-- The closed ball
$B_\rho := \{u \in H^1(\mathbb{R}, \mathbb{R}^N) :
\|u\|_{H^1(\mathbb{R}, \mathbb{R}^N)} \le \rho\}$. -/
def h1VecClosedBall (N : ℕ) (ρ : ℝ) : Set (H1Vec N) :=
  Metric.closedBall (0 : H1Vec N) ρ

/-- Membership characterization for $B_\rho$. -/
theorem mem_h1VecClosedBall_iff {u : H1Vec N} {ρ : ℝ} :
    u ∈ h1VecClosedBall N ρ ↔ ‖u‖ ≤ ρ := by
  simp [h1VecClosedBall]

/-- The closed ball $B_\rho$ is complete in the Banach space $H^1(\mathbb{R}, \mathbb{R}^N)$. -/
theorem isComplete_h1VecClosedBall (N : ℕ) (ρ : ℝ) :
    IsComplete (h1VecClosedBall N ρ) :=
  Metric.isClosed_closedBall.isComplete

/-- The origin belongs to $B_\rho$ whenever $0 \le \rho$. -/
theorem zero_mem_h1VecClosedBall {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : H1Vec N) ∈ h1VecClosedBall N ρ :=
  Metric.mem_closedBall_self hρ

/-- The radius $R_0 := \frac{1}{\sqrt{2}}(\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)$ of the
closed Euclidean ball $I \subseteq \mathbb{R}^N$. -/
@[expose] def baseEuclidBallRadius (u₀ : H1Vec N) : ℝ :=
  (Real.sqrt 2)⁻¹ * (‖u₀‖ + 1)

/-- Definitional unfolding of `baseEuclidBallRadius`. -/
theorem baseEuclidBallRadius_def (u₀ : H1Vec N) :
    baseEuclidBallRadius u₀ = (Real.sqrt 2)⁻¹ * (‖u₀‖ + 1) :=
  rfl

/-- The radius $R_0$ of the ball $I$ is strictly positive. -/
theorem baseEuclidBallRadius_pos (u₀ : H1Vec N) : 0 < baseEuclidBallRadius u₀ := by
  unfold baseEuclidBallRadius
  positivity

/-- The closed Euclidean ball
$I := \{z \in \mathbb{R}^N :
|z|_{\mathbb{R}^N} \le \frac{1}{\sqrt{2}}(\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)\}$. -/
@[expose] def baseEuclidBall (u₀ : H1Vec N) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (baseEuclidBallRadius u₀)

/-- Definitional unfolding of `baseEuclidBall`. -/
theorem baseEuclidBall_def (u₀ : H1Vec N) :
    baseEuclidBall u₀ =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (baseEuclidBallRadius u₀) :=
  rfl

/-- The closed ball $I \subseteq \mathbb{R}^N$ is compact. -/
theorem isCompact_baseEuclidBall (u₀ : H1Vec N) : IsCompact (baseEuclidBall u₀) :=
  isCompact_closedBall _ _

/-- The closed ball $I \subseteq \mathbb{R}^N$ satisfies `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_baseEuclidBall (u₀ : H1Vec N) : UniqueDiffOn ℝ (baseEuclidBall u₀) :=
  uniqueDiffOn_closedBall_zero (baseEuclidBallRadius_pos u₀)

/-- For every $v \in B_\rho$ with $\rho \le 1$ and every $x \in \mathbb{R}$, the pointwise sum
$u_0(x) + v(x)$ lies in the closed Euclidean ball $I$. -/
theorem h1VecEval_add_mem_baseEuclidBall (u₀ v : H1Vec N) {ρ : ℝ}
    (hv : v ∈ h1VecClosedBall N ρ) (hρ : ρ ≤ 1) (x : ℝ) :
    h1VecEval (u₀ + v) x ∈ baseEuclidBall u₀ := by
  rw [baseEuclidBall_def, Metric.mem_closedBall, dist_zero_right]
  have hv_le : ‖v‖ ≤ 1 := (mem_h1VecClosedBall_iff.mp hv).trans hρ
  have hnorm_sum : ‖u₀‖ + ‖v‖ ≤ ‖u₀‖ + 1 := add_le_add_right hv_le ‖u₀‖
  calc ‖h1VecEval (u₀ + v) x‖
      ≤ (Real.sqrt 2)⁻¹ * ‖u₀ + v‖ := norm_h1VecEval_le_inv_sqrt_two_mul_norm (u₀ + v) x
    _ ≤ (Real.sqrt 2)⁻¹ * (‖u₀‖ + ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le u₀ v) (inv_nonneg.mpr (Real.sqrt_nonneg 2))
    _ ≤ (Real.sqrt 2)⁻¹ * (‖u₀‖ + 1) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (Real.sqrt_nonneg 2))
    _ = baseEuclidBallRadius u₀ := rfl

end Balls

/-! ### 3. Standing Assumptions (Assumptions 1.1 and 1.2) and constant $Q$ -/

section Assumptions

variable {N : ℕ}

/-- **Assumption 1.1**:
1. For $1 \le m \le N$, the kernels $K_m \in W^{1,1}(\mathbb{R})$ do not vanish identically on
   $\mathbb{R}$.
2. The base functions $u_{0, m} \in H^1(\mathbb{R})$ are nontrivial for at least one
   $1 \le m \le N$.
3. The bounded linear operators $T_m \colon H^1(\mathbb{R}) \to H^1(\mathbb{R})$ satisfy
   $0 < \|T_m\| < \infty$. -/
structure Assumption1_1 (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1)
    (u₀ : H1Vec N)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)) : Prop where
  /-- Each kernel $K_m \in W^{1,1}(\mathbb{R})$ does not vanish identically on $\mathbb{R}$. -/
  kernel_ne_zero : ∀ m : Fin N, K m ≠ 0
  /-- At least one component $u_{0, m} \in H^1(\mathbb{R})$ is nontrivial. -/
  exists_base_ne_zero : ∃ m : Fin N, u₀ m ≠ 0
  /-- Each bounded linear operator $T_m$ has strictly positive operator norm. -/
  opNorm_pos : ∀ m : Fin N, 0 < ‖T m‖

/-- Under Assumption 1.1, the base vector function $u_0 \in H^1(\mathbb{R}, \mathbb{R}^N)$ is
nonzero. -/
theorem base_ne_zero_of_assumption1_1
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    (h : Assumption1_1 N K u₀ T) : u₀ ≠ 0 := by
  intro h0
  rcases h.exists_base_ne_zero with ⟨m, hm⟩
  exact hm (by simp [h0])

/-- Under Assumption 1.1, $\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} > 0$. -/
theorem norm_base_pos_of_assumption1_1
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    (h : Assumption1_1 N K u₀ T) : 0 < ‖u₀‖ :=
  norm_pos_iff.mpr (base_ne_zero_of_assumption1_1 h)

/-- The combined kernel-and-operator constant
$Q := \sqrt{\sum_{m=1}^N \|T_m\|^2 \|K_m\|_{W^{1,1}(\mathbb{R})}^2}$. -/
@[expose] def constQ (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)) : ℝ :=
  Real.sqrt (∑ m : Fin N, ‖T m‖ ^ 2 * (w1SumNorm (K m)) ^ 2)

/-- Unfolding identity for `constQ`. -/
theorem constQ_def (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)) :
    constQ N K T = Real.sqrt (∑ m : Fin N, ‖T m‖ ^ 2 * (w1SumNorm (K m)) ^ 2) :=
  rfl

/-- Under Assumption 1.1, $0 < Q < \infty$. -/
theorem constQ_pos_of_assumption1_1
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    (h : Assumption1_1 N K u₀ T) : 0 < constQ N K T := by
  rcases h.exists_base_ne_zero with ⟨m₀, _⟩
  rw [constQ, Real.sqrt_pos]
  have hm₀_pos : 0 < ‖T m₀‖ ^ 2 * (w1SumNorm (K m₀)) ^ 2 := by
    have hT := h.opNorm_pos m₀
    have hK := (w1SumNorm_pos_iff (K m₀)).mpr (h.kernel_ne_zero m₀)
    positivity
  exact lt_of_lt_of_le hm₀_pos
    (Finset.single_le_sum (f := fun m : Fin N ↦ ‖T m‖ ^ 2 * (w1SumNorm (K m)) ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ m₀))

/-- Multiplication operators $T_m \phi = V_m \phi$ with nontrivial potentials
$V_m \in W^{1,\infty}(\mathbb{R})$ satisfy Assumption 1.1. -/
theorem assumption1_1_of_w1InftyMul
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {V : Fin N → W1p (volume : Measure ℝ) ⊤ ⊤}
    (hK : ∀ m : Fin N, K m ≠ 0) (hu₀ : ∃ m : Fin N, u₀ m ≠ 0)
    (hV : ∀ m : Fin N, V m ≠ 0) :
    Assumption1_1 N K u₀ (fun m ↦ w1InftyMulH1L (V m)) where
  kernel_ne_zero := hK
  exists_base_ne_zero := hu₀
  opNorm_pos := fun m ↦ norm_pos_iff.mpr (w1InftyMulH1L_ne_zero_of_ne_zero (hV m))

/-- **Assumption 1.2**:
1. For $1 \le m \le N$, $g_m \colon \mathbb{R}^N \to \mathbb{R}$ satisfies $g_m(0) = 0$.
2. $g|_I \in D_M$, i.e., each $g_m$ is $C^1$ on the closed ball $I$ and
   $\|g\|_{C^1(I, \mathbb{R}^N)} \le M$.
3. $g$ does not vanish identically in the ball $I$. -/
structure Assumption1_2 (N : ℕ) (u₀ : H1Vec N) (M : ℝ)
    (g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) : Prop where
  /-- Each nonlinearity vanishes at the origin: $g_m(0) = 0$. -/
  map_zero : ∀ m : Fin N, g 0 m = 0
  /-- The restriction $g|_I$ lies in the closed ball $D_M$. -/
  mem_ball : g ∈ c1VecClosedBall (baseEuclidBall u₀) M
  /-- The vector field $g$ does not vanish identically on the ball $I$. -/
  exists_ne_zero : ∃ m : Fin N, ∃ z ∈ baseEuclidBall u₀, g z m ≠ 0

/-- Under Assumption 1.2, the ball radius $M$ satisfies $0 < M$. -/
theorem pos_M_of_assumption1_2 {u₀ : H1Vec N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} (h : Assumption1_2 N u₀ M g) :
    0 < M :=
  pos_of_mem_c1VecClosedBall_of_exists_ne_zero (isCompact_baseEuclidBall u₀)
    h.mem_ball h.exists_ne_zero

end Assumptions

/-! ### 4. Composition $y \mapsto g_m(u_0(y) + v(y))$ in $L^2(\mathbb{R})$ -/

section Composition

variable {N : ℕ}

/-- For $v \in B_\rho$ ($\rho \le 1$) and $g$ satisfying Assumption 1.2, the composition
$y \mapsto g_m(u_0(y) + v(y))$ belongs to $L^2(\mathbb{R})$. -/
theorem memLp_comp_h1VecEval_add (u₀ v : H1Vec N) {ρ M : ℝ}
    (hv : v ∈ h1VecClosedBall N ρ) (hρ : ρ ≤ 1)
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} (hg : Assumption1_2 N u₀ M g)
    (m : Fin N) :
    MemLp (fun y : ℝ ↦ g (h1VecEval (u₀ + v) y) m) 2 (volume : Measure ℝ) := by
  have hM_nn : 0 ≤ M := (pos_M_of_assumption1_2 hg).le
  have hball := (mem_c1VecClosedBall_iff.mp hg.mem_ball).1 m
  have hcont : Continuous (fun y : ℝ ↦ g (h1VecEval (u₀ + v) y) m) :=
    hball.continuousOn.comp_continuous (continuous_h1VecEval (u₀ + v))
      (h1VecEval_add_mem_baseEuclidBall u₀ v hv hρ)
  have hpt : ∀ y : ℝ, |g (h1VecEval (u₀ + v) y) m| ^ 2 ≤
      M ^ 2 * ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2 := by
    intro y
    have hsub := abs_comp_le_of_mem_c1VecClosedBall (baseEuclidBallRadius_pos u₀)
      hg.mem_ball (hg.map_zero m) (h1VecEval_add_mem_baseEuclidBall u₀ v hv hρ y)
    have hsq : |g (h1VecEval (u₀ + v) y) m| ^ 2 ≤ (M * ‖h1VecEval (u₀ + v) y‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsub 2
    rw [mul_pow, PiLp.norm_sq_eq_of_L2] at hsq
    simpa only [Real.norm_eq_abs, h1VecEval_apply] using hsq
  have hk_int : ∀ k : Fin N, Integrable (fun y : ℝ ↦ |realLineEval ((u₀ + v) k) y| ^ 2) volume := by
    intro k
    have hmem_val : MemLp (W1p.value ((u₀ + v) k) : ℝ → ℝ) 2 volume :=
      (Lp.memLp _).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
    have hae_sq : (fun y : ℝ ↦ ‖W1p.value ((u₀ + v) k) y‖ ^ 2) =ᵐ[volume]
        fun y : ℝ ↦ |realLineEval ((u₀ + v) k) y| ^ 2 := by
      filter_upwards [value_ae_eq_realLineEval ((u₀ + v) k)] with y hy
      rw [hy, Real.norm_eq_abs]
    exact (hmem_val.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
      (by simpa using hae_sq)
  have hsum_int : Integrable
      (fun y : ℝ ↦ M ^ 2 * ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2) volume :=
    Integrable.const_mul (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hk_int k) (M ^ 2)
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 ?_
  refine hsum_int.mono' (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact hpt y

/-- The $L^2(\mathbb{R})$ equivalence class of $y \mapsto g_m(u_0(y) + v(y))$. -/
def compLp2 (u₀ v : H1Vec N) {ρ M : ℝ}
    (hv : v ∈ h1VecClosedBall N ρ) (hρ : ρ ≤ 1)
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} (hg : Assumption1_2 N u₀ M g)
    (m : Fin N) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_comp_h1VecEval_add u₀ v hv hρ hg m).toLp _

/-- Almost-everywhere pointwise representation of `compLp2`. -/
theorem compLp2_ae_eq (u₀ v : H1Vec N) {ρ M : ℝ}
    (hv : v ∈ h1VecClosedBall N ρ) (hρ : ρ ≤ 1)
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} (hg : Assumption1_2 N u₀ M g)
    (m : Fin N) :
    (compLp2 u₀ v hv hρ hg m : ℝ → ℝ) =ᵐ[volume]
      fun y : ℝ ↦ g (h1VecEval (u₀ + v) y) m :=
  (memLp_comp_h1VecEval_add u₀ v hv hρ hg m).coeFn_toLp

/-- Upper bound
$\|g_m(u_0 + v)\|_{L^2(\mathbb{R})} \le M (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)$
for $v \in B_\rho$ ($\rho \le 1$). -/
theorem norm_compLp2_le (u₀ v : H1Vec N) {ρ M : ℝ}
    (hv : v ∈ h1VecClosedBall N ρ) (hρ : ρ ≤ 1)
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} (hg : Assumption1_2 N u₀ M g)
    (m : Fin N) :
    ‖compLp2 u₀ v hv hρ hg m‖ ≤ M * (‖u₀‖ + 1) := by
  have hM_nn : 0 ≤ M := (pos_M_of_assumption1_2 hg).le
  have hv_le : ‖v‖ ≤ 1 := (mem_h1VecClosedBall_iff.mp hv).trans hρ
  have hsq : ‖compLp2 u₀ v hv hρ hg m‖ ^ 2 ≤ (M * (‖u₀‖ + 1)) ^ 2 := by
    rw [compLp2, MemLp.norm_toLp_sq]
    have hpt : ∀ y : ℝ, |g (h1VecEval (u₀ + v) y) m| ^ 2 ≤
        M ^ 2 * ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2 := by
      intro y
      have hsub := abs_comp_le_of_mem_c1VecClosedBall (baseEuclidBallRadius_pos u₀)
        hg.mem_ball (hg.map_zero m) (h1VecEval_add_mem_baseEuclidBall u₀ v hv hρ y)
      have hsq' : |g (h1VecEval (u₀ + v) y) m| ^ 2 ≤ (M * ‖h1VecEval (u₀ + v) y‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsub 2
      rw [mul_pow, PiLp.norm_sq_eq_of_L2] at hsq'
      simpa only [Real.norm_eq_abs, h1VecEval_apply] using hsq'
    have hcomp_int : Integrable (fun y : ℝ ↦ |g (h1VecEval (u₀ + v) y) m| ^ 2) volume := by
      simpa [Real.norm_eq_abs] using
        (memLp_comp_h1VecEval_add u₀ v hv hρ hg m).integrable_norm_rpow
          (by norm_num) ENNReal.ofNat_ne_top
    have hk_int : ∀ k : Fin N,
        Integrable (fun y : ℝ ↦ |realLineEval ((u₀ + v) k) y| ^ 2) volume := by
      intro k
      have hmem_val : MemLp (W1p.value ((u₀ + v) k) : ℝ → ℝ) 2 volume :=
        (Lp.memLp _).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
      have hae_sq : (fun y : ℝ ↦ ‖W1p.value ((u₀ + v) k) y‖ ^ 2) =ᵐ[volume]
          fun y : ℝ ↦ |realLineEval ((u₀ + v) k) y| ^ 2 := by
        filter_upwards [value_ae_eq_realLineEval ((u₀ + v) k)] with y hy
        rw [hy, Real.norm_eq_abs]
      exact (hmem_val.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
        (by simpa using hae_sq)
    have hsum_int : Integrable
        (fun y : ℝ ↦ M ^ 2 * ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2) volume :=
      Integrable.const_mul (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hk_int k) (M ^ 2)
    have hint_le : (∫ y : ℝ, |g (h1VecEval (u₀ + v) y) m| ^ 2) ≤
        M ^ 2 * ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 := by
      calc ∫ y : ℝ, |g (h1VecEval (u₀ + v) y) m| ^ 2
          ≤ ∫ y : ℝ, M ^ 2 * ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2 :=
              integral_mono hcomp_int hsum_int hpt
        _ = M ^ 2 * ∫ y : ℝ, ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2 :=
              MeasureTheory.integral_const_mul _ _
        _ = M ^ 2 * ∑ k : Fin N, ∫ y : ℝ, |realLineEval ((u₀ + v) k) y| ^ 2 := by
              rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hk_int k]
        _ = M ^ 2 * ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 := by
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hval_sq := W1p.integral_value_sq_eq_norm_value_sq ((u₀ + v) k)
              have htop : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
                rw [Opens.coe_top, Measure.restrict_univ]
              have hval_sq' : ∫ x : ℝ, (W1p.value ((u₀ + v) k) : ℝ → ℝ) x ^ 2 =
                  ‖h1ValueL ((u₀ + v) k)‖ ^ 2 := by
                rw [← norm_h1ValueL ((u₀ + v) k)] at hval_sq
                simpa [htop] using hval_sq
              rw [← hval_sq']
              refine integral_congr_ae ?_
              filter_upwards [value_ae_eq_realLineEval ((u₀ + v) k)] with y hy
              rw [hy, sq_abs]
    have hnorm_sum : ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 ≤ (‖u₀‖ + 1) ^ 2 := by
      have h1 : ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 ≤ ‖u₀ + v‖ ^ 2 := by
        rw [norm_h1Vec_sq]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2 : ‖u₀ + v‖ ≤ ‖u₀‖ + 1 :=
        (norm_add_le u₀ v).trans (add_le_add_right hv_le ‖u₀‖)
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    calc ∫ y : ℝ, |g (h1VecEval (u₀ + v) y) m| ^ 2
        ≤ M ^ 2 * ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 := hint_le
      _ ≤ M ^ 2 * (‖u₀‖ + 1) ^ 2 := mul_le_mul_of_nonneg_left hnorm_sum (sq_nonneg M)
      _ = (M * (‖u₀‖ + 1)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ M * (‖u₀‖ + 1) := mul_nonneg hM_nn (by positivity)
  nlinarith [norm_nonneg (compLp2 u₀ v hv hρ hg m), hrhs_nn]

end Composition

/-! ### 5. Auxiliary operator $\tau_g$ and pointwise integral system equivalences -/

section AuxiliaryOperator

variable {N : ℕ}

/-- The auxiliary operator $\tau_g \colon H^1(\mathbb{R}, \mathbb{R}^N) \to
H^1(\mathbb{R}, \mathbb{R}^N)$ defined on $v \in B_\rho$ ($\rho \le 1$) componentwise by
$(\tau_g v)_m := [T_m(u_{0, m} + v_m)] \, (K_m * g_m(u_0 + v))$. -/
def tauOp (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1) (u₀ : H1Vec N)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2))
    (g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) (ρ M : ℝ) (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) (v : H1Vec N) : H1Vec N :=
  @dite _ (v ∈ h1VecClosedBall N ρ) (Classical.propDecidable _)
    (fun hv ↦ WithLp.toLp 2 fun m : Fin N ↦
      W1p.mulL (p := (2 : ℝ≥0)) (by simp) (T m (u₀ m + v m))
        (w11ConvH1L (K m) (compLp2 u₀ v hv hρ hg m)))
    (fun _ ↦ 0)

/-- Evaluation of $\tau_g v$ at $v \in B_\rho$. -/
@[simp, grind =]
theorem tauOp_apply_of_mem
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) {v : H1Vec N} (hv : v ∈ h1VecClosedBall N ρ)
    (m : Fin N) :
    tauOp N K u₀ T g ρ M hρ hg v m =
      W1p.mulL (p := (2 : ℝ≥0)) (by simp) (T m (u₀ m + v m))
        (w11ConvH1L (K m) (compLp2 u₀ v hv hρ hg m)) := by
  simp [tauOp, hv]

/-- Pointwise everywhere representation of the canonical continuous representative of
$(\tau_g v)_m$ for $v \in B_\rho$ ($\rho \le 1$):
$\widetilde{(\tau_g v)_m}(x) = \widetilde{[T_m(u_{0,m} + v_m)]}(x) \int_{-\infty}^{\infty}
K_m(x - y) g_m(u_0(y) + v(y))\,dy$. -/
theorem h1VecEval_tauOp_of_mem
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) {v : H1Vec N} (hv : v ∈ h1VecClosedBall N ρ)
    (m : Fin N) (x : ℝ) :
    realLineEval (tauOp N K u₀ T g ρ M hρ hg v m) x =
      realLineEval (T m (u₀ m + v m)) x *
        ∫ y : ℝ, W1p.value (K m) (x - y) * g (h1VecEval (u₀ + v) y) m := by
  let u' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := T m (u₀ m + v m)
  let w' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) :=
    w11ConvH1L (K m) (compLp2 u₀ v hv hρ hg m)
  rw [tauOp_apply_of_mem hρ hg hv m, W1p.mulL_apply (by simp) u' w',
    realLineEval_mul u' w' x]
  dsimp only [u', w']
  rw [realLineEval_w11ConvH1L]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [compLp2_ae_eq u₀ v hv hρ hg m] with y hy
  rw [hy]

/-- Pointwise everywhere formulation of the perturbative system of quadratic integral equations
(\ref{pert}): for all $1 \le m \le N$ and all $x \in \mathbb{R}$,
$u_{p, m}(x) = [T_m(u_{0, m}(x) + u_{p, m}(x))] \int_{-\infty}^{\infty} K_m(x - y)
g_m(u_0(y) + u_p(y))\,dy$. -/
@[expose] def IsPerturbativeSolutionPointwise (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1)
    (u₀ : H1Vec N)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2))
    (g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) (u_p : H1Vec N) : Prop :=
  ∀ m : Fin N, ∀ x : ℝ,
    realLineEval (u_p m) x =
      realLineEval (T m (u₀ m + u_p m)) x *
        ∫ y : ℝ, W1p.value (K m) (x - y) * g (h1VecEval (u₀ + u_p) y) m

/-- Pointwise everywhere formulation of the original system of quadratic integral equations
(\ref{p}): for all $1 \le m \le N$ and all $x \in \mathbb{R}$,
$u_m(x) = u_{0, m}(x) + [T_m u_m(x)] \int_{-\infty}^{\infty} K_m(x - y) g_m(u(y))\,dy$. -/
@[expose] def IsQuadraticSystemSolutionPointwise (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1)
    (u₀ : H1Vec N)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2))
    (g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) (u : H1Vec N) : Prop :=
  ∀ m : Fin N, ∀ x : ℝ,
    realLineEval (u m) x =
      realLineEval (u₀ m) x +
        realLineEval (T m (u m)) x *
          ∫ y : ℝ, W1p.value (K m) (x - y) * g (h1VecEval u y) m

/-- For $u_p \in B_\rho$ ($\rho \le 1$), $u_p$ solves the perturbative system (\ref{pert})
pointwise everywhere on $\mathbb{R}$ if and only if $u_p$ is a fixed point of $\tau_g$ in
$H^1(\mathbb{R}, \mathbb{R}^N)$. -/
theorem isPerturbativeSolutionPointwise_iff_fixedPoint_tauOp
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) {u_p : H1Vec N} (hu_p : u_p ∈ h1VecClosedBall N ρ) :
    IsPerturbativeSolutionPointwise N K u₀ T g u_p ↔
      tauOp N K u₀ T g ρ M hρ hg u_p = u_p := by
  constructor
  · intro hpt
    refine PiLp.ext fun m ↦ ?_
    refine realLineEval_injective (funext fun x ↦ ?_)
    have hev := h1VecEval_tauOp_of_mem (K := K) (T := T) hρ hg hu_p m x
    exact hev.trans (hpt m x).symm
  · intro hfix m x
    have hcomp : tauOp N K u₀ T g ρ M hρ hg u_p m = u_p m := congrFun (congrArg WithLp.ofLp hfix) m
    have hev := h1VecEval_tauOp_of_mem (K := K) (T := T) hρ hg hu_p m x
    rw [hcomp] at hev
    exact hev

/-- Under the decomposition $u = u_0 + u_p$, $u$ solves the original system (\ref{p}) pointwise
everywhere on $\mathbb{R}$ if and only if $u_p$ solves the perturbative system (\ref{pert})
pointwise everywhere on $\mathbb{R}$. -/
theorem isQuadraticSystemSolutionPointwise_add_iff_isPerturbativeSolution
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} (u_p : H1Vec N) :
    IsQuadraticSystemSolutionPointwise N K u₀ T g (u₀ + u_p) ↔
      IsPerturbativeSolutionPointwise N K u₀ T g u_p := by
  constructor
  · intro h m x
    have hmx := h m x
    simp only [PiLp.add_apply, realLineEval_add] at hmx
    linarith
  · intro h m x
    have hmx := h m x
    simp only [PiLp.add_apply, realLineEval_add]
    linarith

end AuxiliaryOperator

end Papers.arxiv_2403_07119
