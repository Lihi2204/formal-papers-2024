module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basil M. Idrees, Shivangi Dubey Sharma,
   Ketan Rajawat, "Analysis of Decentralized Stochastic Successive Convex Approximation for
   composite non-convex problems", arXiv:2405.07100 (v2), https://arxiv.org/abs/2405.07100.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07100.Network
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Synthetic Three-Node Non-Convex Stochastic Example

This module formalizes the three-node synthetic decentralized stochastic non-convex optimization
problem from Section IV of Idrees, Sharma, and Rajawat (`arXiv:2405.07100v2`, lines 600–656),
establishing its analytic, probabilistic, convexity, and network-spectral properties under
standard Lean axioms:

1. **Piecewise-polynomial local stochastic objectives**: the three local cost functions
   `syntheticLocalCost i x ξ` ($i \in \mathrm{Fin}\,3$), branch evaluation lemmas on $|x| \le 10$,
   $x > 10$, and $x < -10$, and exact boundary behavior at $x = \pm 10$. Node $1$
   (`syntheticLocalCost 1`) is globally continuous and $C^{1,1}$ across both transitions
   ($3600$ with slope $1620$ at $x = 10$; $5600$ with slope $-2220$ at $x = -10$); node $0$
   matches both value ($10080$) and slope ($4248$) at $x = 10$ and matches slope ($-3112$) with
   a constant offset of $640$ ($6720$ vs. $6080$) at $x = -10$; and node $2$ has jumps at
   $x = \pm 10$.
2. **Expectation, unbiasedness, and unit gradient variance under $\mathcal{N}(0, 1)$**: using
   Mathlib's standard Gaussian measure `ProbabilityTheory.gaussianReal 0 1`, we prove that
   `syntheticExpectedLocal i x` equals `syntheticLocalCost i x 0`, that the stochastic derivative
   is unbiased on the smooth locus (everywhere on $\mathbb{R}$ for node $1$, on $x \ne -10$ for
   node $0$, and on $|x| \ne 10$ for all nodes), and that each local gradient has exact variance
   $1$ (so $\bar{\sigma}^2 = \sum_{i=0}^2 \sigma_i^2 = 3$).
3. **Global $C^{1,1}$ smoothness, boundedness below, coercivity, and strict non-convexity**:
   node $1$ has globally $652$-Lipschitz derivative on $\mathbb{R}$; the expected local objectives
   of nodes $0$ and $1$, the global sum `syntheticGlobalSum`, and the normalized global objective
   `syntheticGlobalAvg` are bounded below and coercive on $\mathbb{R}$; all expected local and
   global objectives fail convexity on $[-9/4, 9/4]$, $[-4, 4]$, and $\mathbb{R}$; and the box
   constraint `syntheticConstraint x = |x| - 9/4` is convex with compact feasible set $[-9/4, 9/4]$.
4. **Three-node communication topologies**: the fully connected graph `completeGraph3` with lazy
   consensus matrix `completeWeight3` ($\lambda_W = 1/2$) and the three-node path tree
   `treeGraph3` with Metropolis–Hastings matrix `treeWeight3` ($\lambda_W = 2/3$), proving
   connectivity, the tree property, double stochasticity, exact graph support, consensus
   contraction in $\ell^2$, sharpness of $2/3$ on $(1, 0, -1)$, and $1/2 < 2/3$.

## Main declarations

- `syntheticLocalCost`, `syntheticExpectedLocal`, `syntheticGlobalSum`, `syntheticGlobalAvg`,
  `syntheticConstraint`: the Section IV objective, expected objective, and box constraint.
- `syntheticLocalDeriv`, `hasDerivAt_syntheticLocalCost_one`,
  `lipschitzWith_deriv_syntheticLocalCost_one`, `integral_deriv_syntheticLocalCost_one`,
  `variance_deriv_syntheticLocalCost_one`, `sum_variance_deriv_syntheticLocalCost_of_abs_ne`:
  global $C^{1,1}$ smoothness ($L = 652$), unbiasedness, and unit variance under
  `ProbabilityTheory.gaussianReal 0 1`.
- `bddBelow_syntheticGlobalSum`, `bddBelow_syntheticGlobalAvg`,
  `not_convexOn_syntheticExpectedLocal_one_four`, `not_convexOn_syntheticGlobalSum_four`,
  `convexOn_syntheticConstraint`: boundedness below, coercivity, non-convexity, and convex box
  constraint.
- `completeGraph3`, `treeGraph3`, `completeWeight3`, `treeWeight3`,
  `consensusResidualSq_completeWeight3`, `consensusResidualSq_treeWeight3_le`,
  `consensusResidualSq_treeWeight3_sharp`, `completeContraction_lt_treeContraction`:
  three-node network topologies, double stochasticity, and consensus contraction comparison.

## Source correspondence

- `arxiv_v4.tex`, Section IV (`\label{resultss}`, lines 600–656),
  Assumptions `\label{assm:below}`–`\label{assm:condn_on_graph}` (lines 262–300), and Lemma
  `\label{lem:basic_decentralized_result}` (lines 351–361).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07100

open Filter Matrix MeasureTheory ProbabilityTheory Topology

private lemma not_abs_le_of_gt_ten {x : ℝ} (hx : 10 < x) : ¬ |x| ≤ 10 :=
  fun h => by linarith [(abs_le.mp h).2]

private lemma not_abs_le_of_lt_neg_ten {x : ℝ} (hx : x < -10) : ¬ |x| ≤ 10 :=
  fun h => by linarith [(abs_le.mp h).1]

private lemma lt_neg_ten_of_not_abs_le_of_not_gt {x : ℝ} (h1 : ¬ |x| ≤ 10) (h2 : ¬ 10 < x) :
    x < -10 := by
  rcases lt_or_ge x (-10) with h | h
  · exact h
  · exact absurd (abs_le.mpr ⟨h, not_lt.mp h2⟩) h1

/-! ### 1. Piecewise-polynomial local stochastic objectives -/

/-- Local stochastic cost $f_i(x, \xi)$ for node $i \in \mathrm{Fin}\,3$ at iterate $x$ and
noise realization $\xi \in \mathbb{R}$. -/
noncomputable def syntheticLocalCost (i : Fin 3) (x ξ : ℝ) : ℝ :=
  match i with
  | 0 =>
      if |x| ≤ 10 then (x ^ 3 - 16 * x) * (x + 2) + ξ * x
      else if 10 < x then 4248 * x - 32400 + ξ * x
      else -3112 * x - 25040 + ξ * x
  | 1 =>
      if |x| ≤ 10 then ((1 / 2 : ℝ) * x ^ 3 + x ^ 2) * (x - 4) + ξ * x
      else if 10 < x then 1620 * x - 12600 + ξ * x
      else -2220 * x - 16600 + ξ * x
  | 2 =>
      if |x| ≤ 10 then (x ^ 3 - 16 * x) * (x + 2) + ξ * x
      else if 10 < x then 288 * x - 2016 + ξ * x
      else 228 * x - 2624 + ξ * x

/-- Definitional unfolding of `syntheticLocalCost` across the three nodes. -/
theorem syntheticLocalCost_def (i : Fin 3) (x ξ : ℝ) :
    syntheticLocalCost i x ξ =
      match i with
      | 0 =>
          if |x| ≤ 10 then (x ^ 3 - 16 * x) * (x + 2) + ξ * x
          else if 10 < x then 4248 * x - 32400 + ξ * x
          else -3112 * x - 25040 + ξ * x
      | 1 =>
          if |x| ≤ 10 then ((1 / 2 : ℝ) * x ^ 3 + x ^ 2) * (x - 4) + ξ * x
          else if 10 < x then 1620 * x - 12600 + ξ * x
          else -2220 * x - 16600 + ξ * x
      | 2 =>
          if |x| ≤ 10 then (x ^ 3 - 16 * x) * (x + 2) + ξ * x
          else if 10 < x then 288 * x - 2016 + ξ * x
          else 228 * x - 2624 + ξ * x :=
  rfl

/-- Additive separation of the Gaussian noise perturbation $\xi x$ in `syntheticLocalCost`. -/
theorem syntheticLocalCost_eq_zero_add (i : Fin 3) (x ξ : ℝ) :
    syntheticLocalCost i x ξ = syntheticLocalCost i x 0 + ξ * x := by
  fin_cases i <;> simp only [syntheticLocalCost] <;> split_ifs <;> ring

@[simp]
theorem syntheticLocalCost_zero_of_abs_le {x : ℝ} (hx : |x| ≤ 10) (ξ : ℝ) :
    syntheticLocalCost 0 x ξ = (x ^ 3 - 16 * x) * (x + 2) + ξ * x := by
  simp [syntheticLocalCost, hx]

@[simp]
theorem syntheticLocalCost_zero_of_gt {x : ℝ} (hx : 10 < x) (ξ : ℝ) :
    syntheticLocalCost 0 x ξ = 4248 * x - 32400 + ξ * x := by
  simp [syntheticLocalCost, not_abs_le_of_gt_ten hx, hx]

@[simp]
theorem syntheticLocalCost_zero_of_lt {x : ℝ} (hx : x < -10) (ξ : ℝ) :
    syntheticLocalCost 0 x ξ = -3112 * x - 25040 + ξ * x := by
  have h2 : ¬ 10 < x := by linarith
  simp [syntheticLocalCost, not_abs_le_of_lt_neg_ten hx, h2]

@[simp]
theorem syntheticLocalCost_one_of_abs_le {x : ℝ} (hx : |x| ≤ 10) (ξ : ℝ) :
    syntheticLocalCost 1 x ξ = ((1 / 2 : ℝ) * x ^ 3 + x ^ 2) * (x - 4) + ξ * x := by
  simp [syntheticLocalCost, hx]

@[simp]
theorem syntheticLocalCost_one_of_gt {x : ℝ} (hx : 10 < x) (ξ : ℝ) :
    syntheticLocalCost 1 x ξ = 1620 * x - 12600 + ξ * x := by
  simp [syntheticLocalCost, not_abs_le_of_gt_ten hx, hx]

@[simp]
theorem syntheticLocalCost_one_of_lt {x : ℝ} (hx : x < -10) (ξ : ℝ) :
    syntheticLocalCost 1 x ξ = -2220 * x - 16600 + ξ * x := by
  have h2 : ¬ 10 < x := by linarith
  simp [syntheticLocalCost, not_abs_le_of_lt_neg_ten hx, h2]

@[simp]
theorem syntheticLocalCost_two_of_abs_le {x : ℝ} (hx : |x| ≤ 10) (ξ : ℝ) :
    syntheticLocalCost 2 x ξ = (x ^ 3 - 16 * x) * (x + 2) + ξ * x := by
  simp [syntheticLocalCost, hx]

@[simp]
theorem syntheticLocalCost_two_of_gt {x : ℝ} (hx : 10 < x) (ξ : ℝ) :
    syntheticLocalCost 2 x ξ = 288 * x - 2016 + ξ * x := by
  simp [syntheticLocalCost, not_abs_le_of_gt_ten hx, hx]

@[simp]
theorem syntheticLocalCost_two_of_lt {x : ℝ} (hx : x < -10) (ξ : ℝ) :
    syntheticLocalCost 2 x ξ = 228 * x - 2624 + ξ * x := by
  have h2 : ¬ 10 < x := by linarith
  simp [syntheticLocalCost, not_abs_le_of_lt_neg_ten hx, h2]

/-- At $x = 10$, both the middle and upper formulas for node $0$ evaluate to $10080 + 10 \xi$. -/
theorem syntheticLocalCost_zero_at_ten (ξ : ℝ) :
    syntheticLocalCost 0 10 ξ = 10080 + 10 * ξ ∧
      4248 * (10 : ℝ) - 32400 + ξ * 10 = 10080 + 10 * ξ := by
  rw [syntheticLocalCost_zero_of_abs_le (by norm_num)]
  constructor <;> ring

/-- At $x = -10$, node $0$ evaluates to $6720 - 10 \xi$ while the lower affine branch evaluates to
$6080 - 10 \xi$ (a constant offset of $640$), even though the one-sided slopes match at
$-3112 + \xi$. -/
theorem syntheticLocalCost_zero_neg_ten_offset (ξ : ℝ) :
    syntheticLocalCost 0 (-10) ξ = 6720 - 10 * ξ ∧
      -3112 * (-10 : ℝ) - 25040 + ξ * (-10) = 6080 - 10 * ξ ∧
      syntheticLocalCost 0 (-10) ξ - (-3112 * (-10 : ℝ) - 25040 + ξ * (-10)) = 640 ∧
      (4 * (-10 : ℝ) ^ 3 + 6 * (-10 : ℝ) ^ 2 - 32 * (-10 : ℝ) - 32 + ξ) = -3112 + ξ := by
  rw [syntheticLocalCost_zero_of_abs_le (by norm_num)]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- At $x = 10$, both the middle and upper formulas for node $1$ evaluate to $3600 + 10 \xi$. -/
theorem syntheticLocalCost_one_at_ten (ξ : ℝ) :
    syntheticLocalCost 1 10 ξ = 3600 + 10 * ξ ∧
      1620 * (10 : ℝ) - 12600 + ξ * 10 = 3600 + 10 * ξ := by
  rw [syntheticLocalCost_one_of_abs_le (by norm_num)]
  constructor <;> ring

/-- At $x = -10$, both the middle and lower formulas for node $1$ evaluate to $5600 - 10 \xi$. -/
theorem syntheticLocalCost_one_at_neg_ten (ξ : ℝ) :
    syntheticLocalCost 1 (-10) ξ = 5600 - 10 * ξ ∧
      -2220 * (-10 : ℝ) - 16600 + ξ * (-10) = 5600 - 10 * ξ := by
  rw [syntheticLocalCost_one_of_abs_le (by norm_num)]
  constructor <;> ring

/-- Boundary evaluation of node $2$ at $x = 10$ ($10080$ vs. $864$) and $x = -10$
($6720$ vs. $-4904$). -/
theorem syntheticLocalCost_two_boundary_offsets (ξ : ℝ) :
    syntheticLocalCost 2 10 ξ = 10080 + 10 * ξ ∧
      288 * (10 : ℝ) - 2016 + ξ * 10 = 864 + 10 * ξ ∧
      syntheticLocalCost 2 (-10) ξ = 6720 - 10 * ξ ∧
      228 * (-10 : ℝ) - 2624 + ξ * (-10) = -4904 - 10 * ξ := by
  rw [syntheticLocalCost_two_of_abs_le (by norm_num),
    syntheticLocalCost_two_of_abs_le (by norm_num)]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### 2. Expected objectives under $\mathcal{N}(0, 1)$ and the box constraint -/

/-- Expected local objective $u_i(x) = \mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}[f_i(x, \xi)]$ for
node $i \in \mathrm{Fin}\,3$. -/
noncomputable def syntheticExpectedLocal (i : Fin 3) (x : ℝ) : ℝ :=
  ∫ ξ, syntheticLocalCost i x ξ ∂(gaussianReal 0 1)

/-- Definitional unfolding of `syntheticExpectedLocal`. -/
theorem syntheticExpectedLocal_def (i : Fin 3) (x : ℝ) :
    syntheticExpectedLocal i x = ∫ ξ, syntheticLocalCost i x ξ ∂(gaussianReal 0 1) :=
  rfl

/-- Each stochastic local cost $f_i(x, \cdot)$ is integrable against the standard Gaussian law
`gaussianReal 0 1`. -/
theorem integrable_syntheticLocalCost (i : Fin 3) (x : ℝ) :
    Integrable (fun ξ => syntheticLocalCost i x ξ) (gaussianReal 0 1) := by
  have hid : Integrable (fun ξ : ℝ => ξ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hlin : Integrable (fun ξ => syntheticLocalCost i x 0 + ξ * x) (gaussianReal 0 1) :=
    (integrable_const (syntheticLocalCost i x 0)).add (hid.mul_const x)
  exact hlin.congr (Filter.Eventually.of_forall fun ξ =>
    (syntheticLocalCost_eq_zero_add i x ξ).symm)

/-- Because $\mathbb{E}[\xi] = 0$ for $\xi \sim \mathcal{N}(0, 1)$, the expected local objective
equals its deterministic specialization at $\xi = 0$. -/
@[simp]
theorem syntheticExpectedLocal_eq (i : Fin 3) (x : ℝ) :
    syntheticExpectedLocal i x = syntheticLocalCost i x 0 := by
  rw [syntheticExpectedLocal_def]
  have hcon : (fun ξ => syntheticLocalCost i x ξ) =
      fun ξ => syntheticLocalCost i x 0 + ξ * x :=
    funext (syntheticLocalCost_eq_zero_add i x)
  rw [hcon]
  have hid : Integrable (fun ξ : ℝ => ξ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  rw [integral_add (integrable_const _) (hid.mul_const x), integral_const, integral_mul_const]
  simp

/-- Unnormalized global objective $\sum_{i=0}^2 \mathbb{E}[f_i(x, \xi_i)]$. -/
noncomputable def syntheticGlobalSum (x : ℝ) : ℝ :=
  ∑ i : Fin 3, syntheticExpectedLocal i x

/-- Definitional unfolding of `syntheticGlobalSum`. -/
theorem syntheticGlobalSum_def (x : ℝ) :
    syntheticGlobalSum x = ∑ i : Fin 3, syntheticExpectedLocal i x :=
  rfl

/-- Integral representation of `syntheticGlobalSum` directly in terms of `gaussianReal 0 1`. -/
theorem syntheticGlobalSum_eq_integral (x : ℝ) :
    syntheticGlobalSum x = ∑ i : Fin 3, ∫ ξ, syntheticLocalCost i x ξ ∂(gaussianReal 0 1) :=
  rfl

/-- Normalized global objective $\frac{1}{3} \sum_{i=0}^2 \mathbb{E}[f_i(x, \xi_i)]$. -/
noncomputable def syntheticGlobalAvg (x : ℝ) : ℝ :=
  (1 / 3 : ℝ) * syntheticGlobalSum x

/-- Definitional unfolding of `syntheticGlobalAvg`. -/
theorem syntheticGlobalAvg_def (x : ℝ) :
    syntheticGlobalAvg x = (1 / 3 : ℝ) * syntheticGlobalSum x :=
  rfl

/-- Closed-form polynomial formula for `syntheticGlobalSum` on $|x| \le 10$. -/
theorem syntheticGlobalSum_of_abs_le {x : ℝ} (hx : |x| ≤ 10) :
    syntheticGlobalSum x = (5 / 2 : ℝ) * x ^ 4 + 3 * x ^ 3 - 36 * x ^ 2 - 64 * x := by
  rw [syntheticGlobalSum_def, Fin.sum_univ_three]
  simp only [Fin.isValue, syntheticExpectedLocal_eq,
    syntheticLocalCost_zero_of_abs_le hx, syntheticLocalCost_one_of_abs_le hx,
    syntheticLocalCost_two_of_abs_le hx]
  ring

/-- Closed-form affine formula for `syntheticGlobalSum` on $x > 10$. -/
theorem syntheticGlobalSum_of_gt {x : ℝ} (hx : 10 < x) :
    syntheticGlobalSum x = 6156 * x - 47016 := by
  rw [syntheticGlobalSum_def, Fin.sum_univ_three]
  simp only [Fin.isValue, syntheticExpectedLocal_eq,
    syntheticLocalCost_zero_of_gt hx, syntheticLocalCost_one_of_gt hx,
    syntheticLocalCost_two_of_gt hx]
  ring

/-- Closed-form affine formula for `syntheticGlobalSum` on $x < -10$. -/
theorem syntheticGlobalSum_of_lt {x : ℝ} (hx : x < -10) :
    syntheticGlobalSum x = -5104 * x - 44264 := by
  rw [syntheticGlobalSum_def, Fin.sum_univ_three]
  simp only [Fin.isValue, syntheticExpectedLocal_eq,
    syntheticLocalCost_zero_of_lt hx, syntheticLocalCost_one_of_lt hx,
    syntheticLocalCost_two_of_lt hx]
  ring

/-- Global box constraint function $g(x) = |x| - 9/4$ defining the constraint $|x| \le 2.25$. -/
noncomputable def syntheticConstraint (x : ℝ) : ℝ :=
  |x| - (9 / 4 : ℝ)

/-- Definitional unfolding of `syntheticConstraint`. -/
theorem syntheticConstraint_def (x : ℝ) : syntheticConstraint x = |x| - (9 / 4 : ℝ) :=
  rfl

/-- The box constraint function $g(x) = |x| - 9/4$ is globally convex on $\mathbb{R}$. -/
theorem convexOn_syntheticConstraint : ConvexOn ℝ Set.univ syntheticConstraint := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [syntheticConstraint, smul_eq_mul]
  have htri : |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  nlinarith

/-- Characterization of the constraint $g(x) \le 0$ as the closed interval $[-9/4, 9/4]$. -/
theorem syntheticConstraint_nonpos_iff (x : ℝ) :
    syntheticConstraint x ≤ 0 ↔ x ∈ Set.Icc (-(9 / 4 : ℝ)) (9 / 4) := by
  simp [syntheticConstraint, abs_le]

/-- The feasible set $\{x \in \mathbb{R} \mid g(x) \le 0\}$ equals $[-9/4, 9/4]$. -/
theorem setOf_syntheticConstraint_nonpos :
    {x : ℝ | syntheticConstraint x ≤ 0} = Set.Icc (-(9 / 4 : ℝ)) (9 / 4) := by
  ext x; exact syntheticConstraint_nonpos_iff x

/-- The feasible set $\{x \mid g(x) \le 0\}$ is convex. -/
theorem convex_syntheticFeasibleSet : Convex ℝ {x : ℝ | syntheticConstraint x ≤ 0} := by
  rw [setOf_syntheticConstraint_nonpos]
  exact convex_Icc _ _

/-- The feasible set $\{x \mid g(x) \le 0\}$ is compact. -/
theorem isCompact_syntheticFeasibleSet : IsCompact {x : ℝ | syntheticConstraint x ≤ 0} := by
  rw [setOf_syntheticConstraint_nonpos]
  exact isCompact_Icc

/-- The origin $0$ used for initialization lies in the feasible set $\{x \mid g(x) \le 0\}$. -/
theorem zero_mem_syntheticFeasibleSet : (0 : ℝ) ∈ {x : ℝ | syntheticConstraint x ≤ 0} := by
  rw [setOf_syntheticConstraint_nonpos]
  constructor <;> norm_num

/-! ### 3. Stochastic derivatives, unbiasedness, unit variance, and $C^{1,1}$ smoothness -/

/-- Exact piecewise derivative of the deterministic local objective $u_i(x)$ on its smooth
locus ($|x| \ne 10$, and everywhere on $\mathbb{R}$ for $i = 1$). -/
noncomputable def syntheticLocalDeriv (i : Fin 3) (x : ℝ) : ℝ :=
  match i with
  | 0 =>
      if |x| ≤ 10 then 4 * x ^ 3 + 6 * x ^ 2 - 32 * x - 32
      else if 10 < x then 4248
      else -3112
  | 1 =>
      if |x| ≤ 10 then 2 * x ^ 3 - 3 * x ^ 2 - 8 * x
      else if 10 < x then 1620
      else -2220
  | 2 =>
      if |x| ≤ 10 then 4 * x ^ 3 + 6 * x ^ 2 - 32 * x - 32
      else if 10 < x then 288
      else 228

/-- Definitional unfolding of `syntheticLocalDeriv`. -/
theorem syntheticLocalDeriv_def (i : Fin 3) (x : ℝ) :
    syntheticLocalDeriv i x =
      match i with
      | 0 =>
          if |x| ≤ 10 then 4 * x ^ 3 + 6 * x ^ 2 - 32 * x - 32
          else if 10 < x then 4248
          else -3112
      | 1 =>
          if |x| ≤ 10 then 2 * x ^ 3 - 3 * x ^ 2 - 8 * x
          else if 10 < x then 1620
          else -2220
      | 2 =>
          if |x| ≤ 10 then 4 * x ^ 3 + 6 * x ^ 2 - 32 * x - 32
          else if 10 < x then 288
          else 228 :=
  rfl

@[simp]
theorem syntheticLocalDeriv_one_of_abs_le {x : ℝ} (hx : |x| ≤ 10) :
    syntheticLocalDeriv 1 x = 2 * x ^ 3 - 3 * x ^ 2 - 8 * x := by
  simp [syntheticLocalDeriv, hx]

@[simp]
theorem syntheticLocalDeriv_one_of_gt {x : ℝ} (hx : 10 < x) :
    syntheticLocalDeriv 1 x = 1620 := by
  simp [syntheticLocalDeriv, not_abs_le_of_gt_ten hx, hx]

@[simp]
theorem syntheticLocalDeriv_one_of_lt {x : ℝ} (hx : x < -10) :
    syntheticLocalDeriv 1 x = -2220 := by
  have h2 : ¬ 10 < x := by linarith
  simp [syntheticLocalDeriv, not_abs_le_of_lt_neg_ten hx, h2]

private theorem hasDerivAt_poly0_add (x ξ : ℝ) :
    HasDerivAt (fun t : ℝ => (t ^ 3 - 16 * t) * (t + 2) + ξ * t)
      (4 * x ^ 3 + 6 * x ^ 2 - 32 * x - 32 + ξ) x := by
  have hpow3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h16 : HasDerivAt (fun t : ℝ => 16 * t) 16 x := by
    simpa using (hasDerivAt_id x).const_mul 16
  have h2 : HasDerivAt (fun t : ℝ => t + 2) 1 x := (hasDerivAt_id x).add_const 2
  have hnoise : HasDerivAt (fun t : ℝ => ξ * t) ξ x := by
    simpa using (hasDerivAt_id x).const_mul ξ
  convert ((hpow3.sub h16).mul h2).add hnoise using 1
  dsimp
  ring

private theorem hasDerivAt_poly1_add (x ξ : ℝ) :
    HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ) * t ^ 3 + t ^ 2) * (t - 4) + ξ * t)
      (2 * x ^ 3 - 3 * x ^ 2 - 8 * x + ξ) x := by
  have hpow3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 3) ((3 / 2 : ℝ) * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul (1 / 2 : ℝ) using 1
    norm_num
    ring
  have hpow2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun t : ℝ => t - 4) 1 x := (hasDerivAt_id x).sub_const 4
  have hnoise : HasDerivAt (fun t : ℝ => ξ * t) ξ x := by
    simpa using (hasDerivAt_id x).const_mul ξ
  convert ((hpow3.add hpow2).mul h2).add hnoise using 1
  dsimp
  ring

private theorem hasDerivAt_affine_add (a b x ξ : ℝ) :
    HasDerivAt (fun t : ℝ => a * t - b + ξ * t) (a + ξ) x := by
  have ha : HasDerivAt (fun t : ℝ => a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hnoise : HasDerivAt (fun t : ℝ => ξ * t) ξ x := by
    simpa using (hasDerivAt_id x).const_mul ξ
  exact (ha.sub_const b).add hnoise

private lemma icc_mem_nhdsWithin_Iic_ten :
    Set.Icc (-10 : ℝ) 10 ∈ 𝓝[Set.Iic 10] 10 := by
  refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Iic 10)
    (isOpen_Ioi.mem_nhds (by norm_num : (-10 : ℝ) < 10))) ?_
  rintro t ⟨ht1, ht2⟩
  exact ⟨le_of_lt ht2, ht1⟩

private lemma icc_mem_nhdsWithin_Ici_neg_ten :
    Set.Icc (-10 : ℝ) 10 ∈ 𝓝[Set.Ici (-10)] (-10) := by
  refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici (-10))
    (isOpen_Iio.mem_nhds (by norm_num : (-10 : ℝ) < 10))) ?_
  rintro t ⟨ht1, ht2⟩
  exact ⟨ht1, le_of_lt ht2⟩

/-- Node $1$'s stochastic objective $f_2(\cdot, \xi)$ is globally differentiable on $\mathbb{R}$
with derivative `syntheticLocalDeriv 1 x + ξ`. -/
theorem hasDerivAt_syntheticLocalCost_one (x ξ : ℝ) :
    HasDerivAt (fun t => syntheticLocalCost 1 t ξ) (syntheticLocalDeriv 1 x + ξ) x := by
  rcases lt_trichotomy x 10 with hx_lt10 | rfl | hx_gt10
  · rcases lt_trichotomy x (-10) with hx_lt_neg | rfl | hx_gt_neg
    · rw [syntheticLocalDeriv_one_of_lt hx_lt_neg]
      have hev : (fun t => syntheticLocalCost 1 t ξ) =ᶠ[𝓝 x]
          (fun t => -2220 * t - 16600 + ξ * t) := by
        filter_upwards [isOpen_Iio.mem_nhds hx_lt_neg] with t ht
        exact syntheticLocalCost_one_of_lt ht ξ
      exact (hasDerivAt_affine_add (-2220) 16600 x ξ).congr_of_eventuallyEq hev
    · rw [syntheticLocalDeriv_one_of_abs_le (by norm_num)]
      rw [show 2 * (-10 : ℝ) ^ 3 - 3 * (-10 : ℝ) ^ 2 - 8 * (-10 : ℝ) + ξ = -2220 + ξ by ring]
      have hleft : HasDerivWithinAt (fun t => syntheticLocalCost 1 t ξ) (-2220 + ξ)
          (Set.Iic (-10)) (-10) := by
        refine (hasDerivAt_affine_add (-2220) 16600 (-10) ξ).hasDerivWithinAt.congr_of_mem
          (fun t ht => ?_) (Set.mem_Iic.mpr le_rfl)
        rcases eq_or_lt_of_le (Set.mem_Iic.mp ht) with rfl | hlt
        · rw [syntheticLocalCost_one_of_abs_le (by norm_num)]; ring
        · exact syntheticLocalCost_one_of_lt hlt ξ
      have hright : HasDerivWithinAt (fun t => syntheticLocalCost 1 t ξ) (-2220 + ξ)
          (Set.Ici (-10)) (-10) := by
        have heq : (fun t => syntheticLocalCost 1 t ξ) =ᶠ[𝓝[Set.Ici (-10)] (-10)]
            (fun t => ((1 / 2 : ℝ) * t ^ 3 + t ^ 2) * (t - 4) + ξ * t) := by
          filter_upwards [icc_mem_nhdsWithin_Ici_neg_ten] with t ht
          exact syntheticLocalCost_one_of_abs_le (abs_le.mpr ht) ξ
        have hd0 := (hasDerivAt_poly1_add (-10) ξ).hasDerivWithinAt (s := Set.Ici (-10))
        rw [show 2 * (-10 : ℝ) ^ 3 - 3 * (-10 : ℝ) ^ 2 - 8 * (-10 : ℝ) + ξ =
            -2220 + ξ by ring] at hd0
        exact hd0.congr_of_eventuallyEq_of_mem heq (Set.mem_Ici.mpr le_rfl)
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have habs : |x| ≤ 10 := abs_le.mpr ⟨le_of_lt hx_gt_neg, le_of_lt hx_lt10⟩
      rw [syntheticLocalDeriv_one_of_abs_le habs]
      have hev : (fun t => syntheticLocalCost 1 t ξ) =ᶠ[𝓝 x]
          (fun t => ((1 / 2 : ℝ) * t ^ 3 + t ^ 2) * (t - 4) + ξ * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx_gt_neg, hx_lt10⟩] with t ht
        exact syntheticLocalCost_one_of_abs_le (abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩) ξ
      exact (hasDerivAt_poly1_add x ξ).congr_of_eventuallyEq hev
  · rw [syntheticLocalDeriv_one_of_abs_le (by norm_num)]
    rw [show 2 * (10 : ℝ) ^ 3 - 3 * (10 : ℝ) ^ 2 - 8 * (10 : ℝ) + ξ = 1620 + ξ by ring]
    have hleft : HasDerivWithinAt (fun t => syntheticLocalCost 1 t ξ) (1620 + ξ)
        (Set.Iic 10) 10 := by
      have heq : (fun t => syntheticLocalCost 1 t ξ) =ᶠ[𝓝[Set.Iic 10] 10]
          (fun t => ((1 / 2 : ℝ) * t ^ 3 + t ^ 2) * (t - 4) + ξ * t) := by
        filter_upwards [icc_mem_nhdsWithin_Iic_ten] with t ht
        exact syntheticLocalCost_one_of_abs_le (abs_le.mpr ht) ξ
      have hd0 := (hasDerivAt_poly1_add 10 ξ).hasDerivWithinAt (s := Set.Iic 10)
      rw [show 2 * (10 : ℝ) ^ 3 - 3 * (10 : ℝ) ^ 2 - 8 * (10 : ℝ) + ξ =
          1620 + ξ by ring] at hd0
      exact hd0.congr_of_eventuallyEq_of_mem heq (Set.mem_Iic.mpr le_rfl)
    have hright : HasDerivWithinAt (fun t => syntheticLocalCost 1 t ξ) (1620 + ξ)
        (Set.Ici 10) 10 := by
      refine (hasDerivAt_affine_add 1620 12600 10 ξ).hasDerivWithinAt.congr_of_mem
        (fun t ht => ?_) (Set.mem_Ici.mpr le_rfl)
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
      · rw [syntheticLocalCost_one_of_abs_le (by norm_num)]; ring
      · exact syntheticLocalCost_one_of_gt hgt ξ
    have hunion := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [syntheticLocalDeriv_one_of_gt hx_gt10]
    have hev : (fun t => syntheticLocalCost 1 t ξ) =ᶠ[𝓝 x]
        (fun t => 1620 * t - 12600 + ξ * t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_gt10] with t ht
      exact syntheticLocalCost_one_of_gt ht ξ
    exact (hasDerivAt_affine_add 1620 12600 x ξ).congr_of_eventuallyEq hev

/-- Node $1$'s stochastic objective $f_2(\cdot, \xi)$ is globally differentiable on $\mathbb{R}$. -/
theorem differentiable_syntheticLocalCost_one (ξ : ℝ) :
    Differentiable ℝ (fun t => syntheticLocalCost 1 t ξ) :=
  fun x => (hasDerivAt_syntheticLocalCost_one x ξ).differentiableAt

/-- Node $1$'s stochastic objective $f_2(\cdot, \xi)$ is globally continuous on $\mathbb{R}$. -/
theorem continuous_syntheticLocalCost_one (ξ : ℝ) :
    Continuous (fun t => syntheticLocalCost 1 t ξ) :=
  (differentiable_syntheticLocalCost_one ξ).continuous

/-- Node $1$'s expected objective $u_2$ is globally differentiable on $\mathbb{R}$. -/
theorem differentiable_syntheticExpectedLocal_one :
    Differentiable ℝ (syntheticExpectedLocal 1) := by
  have hfun : syntheticExpectedLocal 1 = fun t => syntheticLocalCost 1 t 0 :=
    funext (syntheticExpectedLocal_eq 1)
  rw [hfun]
  exact differentiable_syntheticLocalCost_one 0

/-- Exact formula for the derivative of $f_2(\cdot, \xi)$ everywhere on $\mathbb{R}$. -/
theorem deriv_syntheticLocalCost_one (x ξ : ℝ) :
    deriv (fun t => syntheticLocalCost 1 t ξ) x = syntheticLocalDeriv 1 x + ξ :=
  (hasDerivAt_syntheticLocalCost_one x ξ).deriv

/-- Exact formula for the derivative of $u_2 = \mathbb{E}[f_2(\cdot, \xi)]$ everywhere on
$\mathbb{R}$. -/
theorem deriv_syntheticExpectedLocal_one (x : ℝ) :
    deriv (syntheticExpectedLocal 1) x = syntheticLocalDeriv 1 x := by
  have hfun : syntheticExpectedLocal 1 = fun t => syntheticLocalCost 1 t 0 :=
    funext (syntheticExpectedLocal_eq 1)
  rw [hfun, deriv_syntheticLocalCost_one, add_zero]

/-- Node $0$'s stochastic objective $f_1(\cdot, \xi)$ is differentiable at every $x \ne -10$
(including at $x = 10$). -/
theorem hasDerivAt_syntheticLocalCost_zero {x : ℝ} (hx : x ≠ -10) (ξ : ℝ) :
    HasDerivAt (fun t => syntheticLocalCost 0 t ξ) (syntheticLocalDeriv 0 x + ξ) x := by
  rcases lt_trichotomy x 10 with hx_lt10 | rfl | hx_gt10
  · rcases lt_trichotomy x (-10) with hx_lt_neg | h_eq_neg | hx_gt_neg
    · have h2 : ¬ 10 < x := by linarith
      simp only [syntheticLocalDeriv, not_abs_le_of_lt_neg_ten hx_lt_neg, h2, ↓reduceIte]
      have hev : (fun t => syntheticLocalCost 0 t ξ) =ᶠ[𝓝 x]
          (fun t => -3112 * t - 25040 + ξ * t) := by
        filter_upwards [isOpen_Iio.mem_nhds hx_lt_neg] with t ht
        exact syntheticLocalCost_zero_of_lt ht ξ
      exact (hasDerivAt_affine_add (-3112) 25040 x ξ).congr_of_eventuallyEq hev
    · exact absurd h_eq_neg hx
    · have habs : |x| ≤ 10 := abs_le.mpr ⟨le_of_lt hx_gt_neg, le_of_lt hx_lt10⟩
      simp only [syntheticLocalDeriv, habs, ↓reduceIte]
      have hev : (fun t => syntheticLocalCost 0 t ξ) =ᶠ[𝓝 x]
          (fun t => (t ^ 3 - 16 * t) * (t + 2) + ξ * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx_gt_neg, hx_lt10⟩] with t ht
        exact syntheticLocalCost_zero_of_abs_le (abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩) ξ
      exact (hasDerivAt_poly0_add x ξ).congr_of_eventuallyEq hev
  · simp only [syntheticLocalDeriv, show |(10 : ℝ)| ≤ 10 by norm_num, ↓reduceIte]
    rw [show 4 * (10 : ℝ) ^ 3 + 6 * (10 : ℝ) ^ 2 - 32 * (10 : ℝ) - 32 + ξ = 4248 + ξ by ring]
    have hleft : HasDerivWithinAt (fun t => syntheticLocalCost 0 t ξ) (4248 + ξ)
        (Set.Iic 10) 10 := by
      have heq : (fun t => syntheticLocalCost 0 t ξ) =ᶠ[𝓝[Set.Iic 10] 10]
          (fun t => (t ^ 3 - 16 * t) * (t + 2) + ξ * t) := by
        filter_upwards [icc_mem_nhdsWithin_Iic_ten] with t ht
        exact syntheticLocalCost_zero_of_abs_le (abs_le.mpr ht) ξ
      have hd0 := (hasDerivAt_poly0_add 10 ξ).hasDerivWithinAt (s := Set.Iic 10)
      rw [show 4 * (10 : ℝ) ^ 3 + 6 * (10 : ℝ) ^ 2 - 32 * (10 : ℝ) - 32 + ξ =
          4248 + ξ by ring] at hd0
      exact hd0.congr_of_eventuallyEq_of_mem heq (Set.mem_Iic.mpr le_rfl)
    have hright : HasDerivWithinAt (fun t => syntheticLocalCost 0 t ξ) (4248 + ξ)
        (Set.Ici 10) 10 := by
      refine (hasDerivAt_affine_add 4248 32400 10 ξ).hasDerivWithinAt.congr_of_mem
        (fun t ht => ?_) (Set.mem_Ici.mpr le_rfl)
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
      · rw [syntheticLocalCost_zero_of_abs_le (by norm_num)]; ring
      · exact syntheticLocalCost_zero_of_gt hgt ξ
    have hunion := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · simp only [syntheticLocalDeriv, not_abs_le_of_gt_ten hx_gt10, hx_gt10, ↓reduceIte]
    have hev : (fun t => syntheticLocalCost 0 t ξ) =ᶠ[𝓝 x]
        (fun t => 4248 * t - 32400 + ξ * t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_gt10] with t ht
      exact syntheticLocalCost_zero_of_gt ht ξ
    exact (hasDerivAt_affine_add 4248 32400 x ξ).congr_of_eventuallyEq hev

/-- Every local stochastic cost $f_i(\cdot, \xi)$ is differentiable on the smooth locus
$|x| \ne 10$ with derivative `syntheticLocalDeriv i x + ξ`. -/
theorem hasDerivAt_syntheticLocalCost {i : Fin 3} {x : ℝ} (hx : |x| ≠ 10) (ξ : ℝ) :
    HasDerivAt (fun t => syntheticLocalCost i t ξ) (syntheticLocalDeriv i x + ξ) x := by
  fin_cases i
  · exact hasDerivAt_syntheticLocalCost_zero (fun h => hx (by simp [h])) ξ
  · exact hasDerivAt_syntheticLocalCost_one x ξ
  · have hcases : x < -10 ∨ (-10 < x ∧ x < 10) ∨ 10 < x := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact Or.inr (Or.inl (abs_lt.mp hlt))
      · rcases lt_abs.mp hgt with hpos | hneg
        · exact Or.inr (Or.inr hpos)
        · exact Or.inl (by linarith)
    rcases hcases with hlt | ⟨h1, h2⟩ | hgt
    · have hnot2 : ¬ 10 < x := by linarith
      simp only [syntheticLocalDeriv, not_abs_le_of_lt_neg_ten hlt, hnot2, ↓reduceIte]
      have hev : (fun t => syntheticLocalCost 2 t ξ) =ᶠ[𝓝 x]
          (fun t => 228 * t - 2624 + ξ * t) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
        exact syntheticLocalCost_two_of_lt ht ξ
      exact (hasDerivAt_affine_add 228 2624 x ξ).congr_of_eventuallyEq hev
    · have habs : |x| ≤ 10 := abs_le.mpr ⟨le_of_lt h1, le_of_lt h2⟩
      simp only [syntheticLocalDeriv, habs, ↓reduceIte]
      have hev : (fun t => syntheticLocalCost 2 t ξ) =ᶠ[𝓝 x]
          (fun t => (t ^ 3 - 16 * t) * (t + 2) + ξ * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with t ht
        exact syntheticLocalCost_two_of_abs_le (abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩) ξ
      exact (hasDerivAt_poly0_add x ξ).congr_of_eventuallyEq hev
    · simp only [syntheticLocalDeriv, not_abs_le_of_gt_ten hgt, hgt, ↓reduceIte]
      have hev : (fun t => syntheticLocalCost 2 t ξ) =ᶠ[𝓝 x]
          (fun t => 288 * t - 2016 + ξ * t) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
        exact syntheticLocalCost_two_of_gt ht ξ
      exact (hasDerivAt_affine_add 288 2016 x ξ).congr_of_eventuallyEq hev

/-- Derivative evaluation on the smooth locus $|x| \ne 10$ for all nodes $i \in \mathrm{Fin}\,3$. -/
theorem deriv_syntheticLocalCost_of_abs_ne {i : Fin 3} {x : ℝ} (hx : |x| ≠ 10) (ξ : ℝ) :
    deriv (fun t => syntheticLocalCost i t ξ) x = syntheticLocalDeriv i x + ξ :=
  (hasDerivAt_syntheticLocalCost hx ξ).deriv

/-- Derivative evaluation of $u_i$ on the smooth locus $|x| \ne 10$ for all nodes
$i \in \mathrm{Fin}\,3$. -/
theorem deriv_syntheticExpectedLocal_of_abs_ne {i : Fin 3} {x : ℝ} (hx : |x| ≠ 10) :
    deriv (syntheticExpectedLocal i) x = syntheticLocalDeriv i x := by
  have hfun : syntheticExpectedLocal i = fun t => syntheticLocalCost i t 0 :=
    funext (syntheticExpectedLocal_eq i)
  rw [hfun, deriv_syntheticLocalCost_of_abs_ne hx 0, add_zero]

/-- Second moment of the standard Gaussian distribution $\mathcal{N}(0, 1)$ is $1$. -/
theorem integral_sq_id_gaussianReal :
    ∫ ξ : ℝ, ξ ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

/-- Expectation of the piecewise gradient formula `syntheticLocalDeriv i x + ξ` equals
`syntheticLocalDeriv i x` for all $x \in \mathbb{R}$. -/
theorem integral_syntheticLocalDeriv_add (i : Fin 3) (x : ℝ) :
    ∫ ξ, (syntheticLocalDeriv i x + ξ) ∂(gaussianReal 0 1) = syntheticLocalDeriv i x := by
  have hid : Integrable (fun ξ : ℝ => ξ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  rw [integral_add (integrable_const _) hid, integral_const, integral_id_gaussianReal]
  simp

/-- Unbiasedness of the stochastic derivative for node $1$ everywhere on $\mathbb{R}$. -/
theorem integral_deriv_syntheticLocalCost_one (x : ℝ) :
    ∫ ξ, deriv (fun t => syntheticLocalCost 1 t ξ) x ∂(gaussianReal 0 1) =
      deriv (syntheticExpectedLocal 1) x := by
  simp_rw [deriv_syntheticLocalCost_one, deriv_syntheticExpectedLocal_one]
  exact integral_syntheticLocalDeriv_add 1 x

/-- Unbiasedness of the stochastic derivative for node $0$ at every $x \ne -10$. -/
theorem integral_deriv_syntheticLocalCost_zero {x : ℝ} (hx : x ≠ -10) :
    ∫ ξ, deriv (fun t => syntheticLocalCost 0 t ξ) x ∂(gaussianReal 0 1) =
      deriv (syntheticExpectedLocal 0) x := by
  have hfun : syntheticExpectedLocal 0 = fun t => syntheticLocalCost 0 t 0 :=
    funext (syntheticExpectedLocal_eq 0)
  have hd0 : deriv (syntheticExpectedLocal 0) x = syntheticLocalDeriv 0 x := by
    rw [hfun, (hasDerivAt_syntheticLocalCost_zero hx 0).deriv, add_zero]
  simp_rw [fun ξ => (hasDerivAt_syntheticLocalCost_zero hx ξ).deriv, hd0]
  exact integral_syntheticLocalDeriv_add 0 x

/-- Unbiasedness of the stochastic derivative on the smooth locus $|x| \ne 10$ for all nodes
$i \in \mathrm{Fin}\,3$. -/
theorem integral_deriv_syntheticLocalCost_of_abs_ne {i : Fin 3} {x : ℝ} (hx : |x| ≠ 10) :
    ∫ ξ, deriv (fun t => syntheticLocalCost i t ξ) x ∂(gaussianReal 0 1) =
      deriv (syntheticExpectedLocal i) x := by
  simp_rw [deriv_syntheticLocalCost_of_abs_ne hx, deriv_syntheticExpectedLocal_of_abs_ne hx]
  exact integral_syntheticLocalDeriv_add i x

/-- Exact unit gradient variance ($\sigma_2^2 = 1$) of node $1$'s stochastic derivative
everywhere on $\mathbb{R}$. -/
theorem variance_deriv_syntheticLocalCost_one (x : ℝ) :
    ∫ ξ, (deriv (fun t => syntheticLocalCost 1 t ξ) x -
      deriv (fun t => syntheticLocalCost 1 t 0) x) ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simp_rw [deriv_syntheticLocalCost_one]
  simpa using integral_sq_id_gaussianReal

/-- Exact unit gradient variance ($\sigma_1^2 = 1$) of node $0$'s stochastic derivative at every
$x \ne -10$. -/
theorem variance_deriv_syntheticLocalCost_zero {x : ℝ} (hx : x ≠ -10) :
    ∫ ξ, (deriv (fun t => syntheticLocalCost 0 t ξ) x -
      deriv (fun t => syntheticLocalCost 0 t 0) x) ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simp_rw [fun ξ => (hasDerivAt_syntheticLocalCost_zero hx ξ).deriv]
  simpa using integral_sq_id_gaussianReal

/-- Exact unit gradient variance ($\sigma_i^2 = 1$) of every node's stochastic derivative on the
smooth locus $|x| \ne 10$. -/
theorem variance_deriv_syntheticLocalCost_of_abs_ne {i : Fin 3} {x : ℝ} (hx : |x| ≠ 10) :
    ∫ ξ, (deriv (fun t => syntheticLocalCost i t ξ) x -
      deriv (fun t => syntheticLocalCost i t 0) x) ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simp_rw [deriv_syntheticLocalCost_of_abs_ne hx]
  simpa using integral_sq_id_gaussianReal

/-- Total gradient variance $\bar{\sigma}^2 = \sum_{i=0}^2 \sigma_i^2 = 3$ on the smooth locus
$|x| \ne 10$. -/
theorem sum_variance_deriv_syntheticLocalCost_of_abs_ne {x : ℝ} (hx : |x| ≠ 10) :
    ∑ i : Fin 3, ∫ ξ, (deriv (fun t => syntheticLocalCost i t ξ) x -
      deriv (fun t => syntheticLocalCost i t 0) x) ^ 2 ∂(gaussianReal 0 1) = 3 := by
  simp_rw [variance_deriv_syntheticLocalCost_of_abs_ne hx]
  norm_num

/-- Exact unit variance ($\sigma_i^2 = 1$) for the piecewise gradient formula everywhere on
$\mathbb{R}$. -/
theorem variance_syntheticLocalDeriv_add (i : Fin 3) (x : ℝ) :
    ∫ ξ, ((syntheticLocalDeriv i x + ξ) - syntheticLocalDeriv i x) ^ 2 ∂(gaussianReal 0 1) =
      1 := by
  simpa using integral_sq_id_gaussianReal

/-- Total gradient variance $\bar{\sigma}^2 = 3$ for the piecewise gradient formula everywhere on
$\mathbb{R}$. -/
theorem sum_variance_syntheticLocalDeriv_add (x : ℝ) :
    ∑ i : Fin 3, ∫ ξ, ((syntheticLocalDeriv i x + ξ) -
      syntheticLocalDeriv i x) ^ 2 ∂(gaussianReal 0 1) = 3 := by
  simp_rw [variance_syntheticLocalDeriv_add]
  norm_num

private noncomputable def clampTen (x : ℝ) : ℝ := max (-10) (min 10 x)

private lemma clampTen_mem_Icc (x : ℝ) : clampTen x ∈ Set.Icc (-10 : ℝ) 10 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma abs_clampTen_sub_le (x y : ℝ) : |clampTen x - clampTen y| ≤ |x - y| := by
  simp only [clampTen]
  have h1 : |min (10 : ℝ) x - min 10 y| ≤ |x - y| := by
    rcases le_total x 10 with hx | hx <;> rcases le_total y 10 with hy | hy
    · simp [min_eq_right hx, min_eq_right hy]
    · simp only [min_eq_right hx, min_eq_left hy]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp only [min_eq_left hx, min_eq_right hy]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp [min_eq_left hx, min_eq_left hy]
  have h2 : |max (-10 : ℝ) (min 10 x) - max (-10 : ℝ) (min 10 y)| ≤
      |min 10 x - min 10 y| := by
    rcases le_total (-10 : ℝ) (min 10 x) with hx | hx <;>
      rcases le_total (-10 : ℝ) (min 10 y) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · simp only [max_eq_right hx, max_eq_left hy]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp only [max_eq_left hx, max_eq_right hy]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp [max_eq_left hx, max_eq_left hy]
  exact le_trans h2 h1

private lemma syntheticLocalDeriv_one_eq_clamp (x : ℝ) :
    syntheticLocalDeriv 1 x =
      2 * (clampTen x) ^ 3 - 3 * (clampTen x) ^ 2 - 8 * (clampTen x) := by
  by_cases hx : |x| ≤ 10
  · rcases abs_le.mp hx with ⟨h1, h2⟩
    rw [syntheticLocalDeriv_one_of_abs_le hx,
      show clampTen x = x by simp [clampTen, min_eq_right h2, max_eq_right h1]]
  · by_cases hgt : 10 < x
    · rw [syntheticLocalDeriv_one_of_gt hgt,
        show clampTen x = 10 by simp [clampTen, min_eq_left (le_of_lt hgt)]]
      norm_num
    · have hlt : x < -10 := lt_neg_ten_of_not_abs_le_of_not_gt hx hgt
      have hclamp : clampTen x = -10 := by
        simp [clampTen, min_eq_right (by linarith : x ≤ 10), max_eq_left (le_of_lt hlt)]
      rw [syntheticLocalDeriv_one_of_lt hlt, hclamp]
      norm_num

/-- Global $652$-Lipschitz derivative bound for $f_2(\cdot, \xi)$ across all $x, y, \xi \in
\mathbb{R}$. -/
theorem abs_deriv_syntheticLocalCost_one_sub_le (x y ξ : ℝ) :
    |deriv (fun t => syntheticLocalCost 1 t ξ) x -
        deriv (fun t => syntheticLocalCost 1 t ξ) y| ≤ 652 * |x - y| := by
  rw [deriv_syntheticLocalCost_one, deriv_syntheticLocalCost_one]
  rw [show (syntheticLocalDeriv 1 x + ξ) - (syntheticLocalDeriv 1 y + ξ) =
      syntheticLocalDeriv 1 x - syntheticLocalDeriv 1 y by ring]
  rw [syntheticLocalDeriv_one_eq_clamp x, syntheticLocalDeriv_one_eq_clamp y]
  set u := clampTen x
  set v := clampTen y
  have hu : -10 ≤ u ∧ u ≤ 10 := clampTen_mem_Icc x
  have hv : -10 ≤ v ∧ v ≤ 10 := clampTen_mem_Icc y
  rw [show (2 * u ^ 3 - 3 * u ^ 2 - 8 * u) - (2 * v ^ 3 - 3 * v ^ 2 - 8 * v) =
      (u - v) * (2 * (u ^ 2 + u * v + v ^ 2) - 3 * (u + v) - 8) by ring, abs_mul]
  have hupper : 2 * (u ^ 2 + u * v + v ^ 2) - 3 * (u + v) - 8 ≤ 652 := by
    have hu2 : u ^ 2 ≤ 100 := by nlinarith
    have hv2 : v ^ 2 ≤ 100 := by nlinarith
    have huv : u * v ≤ 100 := by nlinarith
    linarith
  have hlower : -652 ≤ 2 * (u ^ 2 + u * v + v ^ 2) - 3 * (u + v) - 8 := by
    nlinarith [sq_nonneg (u - v), sq_nonneg (u + v - 1)]
  have hmid : |2 * (u ^ 2 + u * v + v ^ 2) - 3 * (u + v) - 8| ≤ 652 :=
    abs_le.mpr ⟨hlower, hupper⟩
  calc |u - v| * |2 * (u ^ 2 + u * v + v ^ 2) - 3 * (u + v) - 8|
      ≤ |u - v| * 652 := mul_le_mul_of_nonneg_left hmid (abs_nonneg _)
    _ = 652 * |u - v| := mul_comm _ _
    _ ≤ 652 * |x - y| := mul_le_mul_of_nonneg_left (abs_clampTen_sub_le x y) (by norm_num)

/-- Node $1$'s stochastic gradient is globally `652`-Lipschitz on $\mathbb{R}$ for every
noise realization $\xi$. -/
theorem lipschitzWith_deriv_syntheticLocalCost_one (ξ : ℝ) :
    LipschitzWith 652 (fun x => deriv (fun t => syntheticLocalCost 1 t ξ) x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [Real.dist_eq] using abs_deriv_syntheticLocalCost_one_sub_le x y ξ

/-- Node $1$'s expected gradient $\nabla u_2$ is globally `652`-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_deriv_syntheticExpectedLocal_one :
    LipschitzWith 652 (deriv (syntheticExpectedLocal 1)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hfun : syntheticExpectedLocal 1 = fun t => syntheticLocalCost 1 t 0 :=
    funext (syntheticExpectedLocal_eq 1)
  rw [hfun]
  simpa [Real.dist_eq] using abs_deriv_syntheticLocalCost_one_sub_le x y 0

/-! ### 4. Boundedness below, coercivity, and strict non-convexity -/

/-- Explicit global lower bound $-130 \le u_1(x)$ on $\mathbb{R}$. -/
theorem neg_130_le_syntheticExpectedLocal_zero (x : ℝ) :
    -130 ≤ syntheticExpectedLocal 0 x := by
  rw [syntheticExpectedLocal_eq]
  by_cases hx : |x| ≤ 10
  · rw [syntheticLocalCost_zero_of_abs_le hx, zero_mul, add_zero]
    nlinarith [sq_nonneg (x ^ 2 + x - 9), sq_nonneg (x - 7)]
  · by_cases hgt : 10 < x
    · rw [syntheticLocalCost_zero_of_gt hgt, zero_mul, add_zero]; linarith
    · have hlt := lt_neg_ten_of_not_abs_le_of_not_gt hx hgt
      rw [syntheticLocalCost_zero_of_lt hlt, zero_mul, add_zero]; linarith

/-- Node $0$'s expected objective $u_1$ is bounded below on $\mathbb{R}$. -/
theorem bddBelow_syntheticExpectedLocal_zero :
    BddBelow (Set.range (syntheticExpectedLocal 0)) :=
  ⟨-130, Set.forall_mem_range.mpr neg_130_le_syntheticExpectedLocal_zero⟩

/-- Explicit global lower bound $-450 \le u_2(x)$ on $\mathbb{R}$. -/
theorem neg_450_le_syntheticExpectedLocal_one (x : ℝ) :
    -450 ≤ syntheticExpectedLocal 1 x := by
  rw [syntheticExpectedLocal_eq]
  by_cases hx : |x| ≤ 10
  · rw [syntheticLocalCost_one_of_abs_le hx, zero_mul, add_zero]
    rcases abs_le.mp hx with ⟨h1, h2⟩
    have hx2 : x ^ 2 ≤ 100 := by nlinarith
    nlinarith [sq_nonneg (x ^ 2 - x)]
  · by_cases hgt : 10 < x
    · rw [syntheticLocalCost_one_of_gt hgt, zero_mul, add_zero]; linarith
    · have hlt := lt_neg_ten_of_not_abs_le_of_not_gt hx hgt
      rw [syntheticLocalCost_one_of_lt hlt, zero_mul, add_zero]; linarith

/-- Node $1$'s expected objective $u_2$ is bounded below on $\mathbb{R}$. -/
theorem bddBelow_syntheticExpectedLocal_one :
    BddBelow (Set.range (syntheticExpectedLocal 1)) :=
  ⟨-450, Set.forall_mem_range.mpr neg_450_le_syntheticExpectedLocal_one⟩

/-- For any noise realization $\xi \in [-1620, 2220]$, the stochastic sample $f_2(\cdot, \xi)$ is
bounded below on $\mathbb{R}$. -/
theorem bddBelow_syntheticLocalCost_one_of_mem {ξ : ℝ} (hξ : -1620 ≤ ξ ∧ ξ ≤ 2220) :
    BddBelow (Set.range fun x => syntheticLocalCost 1 x ξ) := by
  refine ⟨-22650, Set.forall_mem_range.mpr fun x => ?_⟩
  by_cases hx : |x| ≤ 10
  · rw [syntheticLocalCost_one_of_abs_le hx]
    rcases abs_le.mp hx with ⟨h1, h2⟩
    have hx2 : x ^ 2 ≤ 100 := by nlinarith
    have hpoly : -450 ≤ ((1 / 2 : ℝ) * x ^ 3 + x ^ 2) * (x - 4) := by
      nlinarith [sq_nonneg (x ^ 2 - x)]
    have hnoise : -22200 ≤ ξ * x := by nlinarith
    linarith
  · by_cases hgt : 10 < x
    · rw [syntheticLocalCost_one_of_gt hgt]; nlinarith [hξ.1]
    · have hlt := lt_neg_ten_of_not_abs_le_of_not_gt hx hgt
      rw [syntheticLocalCost_one_of_lt hlt]; nlinarith [hξ.2]

/-- Explicit global lower bound $-710 \le \sum_{i=0}^2 u_i(x)$ on $\mathbb{R}$. -/
theorem neg_710_le_syntheticGlobalSum (x : ℝ) : -710 ≤ syntheticGlobalSum x := by
  by_cases hx : |x| ≤ 10
  · rw [syntheticGlobalSum_def, Fin.sum_univ_three]
    simp only [Fin.isValue, syntheticExpectedLocal_eq,
      syntheticLocalCost_zero_of_abs_le hx, syntheticLocalCost_one_of_abs_le hx,
      syntheticLocalCost_two_of_abs_le hx, zero_mul, add_zero]
    rcases abs_le.mp hx with ⟨h1, h2⟩
    have hx2 : x ^ 2 ≤ 100 := by nlinarith
    nlinarith [sq_nonneg (x ^ 2 + x - 9), sq_nonneg (x - 7), sq_nonneg (x ^ 2 - x)]
  · by_cases hgt : 10 < x
    · rw [syntheticGlobalSum_of_gt hgt]; linarith
    · have hlt := lt_neg_ten_of_not_abs_le_of_not_gt hx hgt
      rw [syntheticGlobalSum_of_lt hlt]; linarith

/-- The unnormalized global objective $\sum_{i=0}^2 \mathbb{E}[f_i(x, \xi_i)]$ is bounded below
on $\mathbb{R}$. -/
theorem bddBelow_syntheticGlobalSum : BddBelow (Set.range syntheticGlobalSum) :=
  ⟨-710, Set.forall_mem_range.mpr neg_710_le_syntheticGlobalSum⟩

/-- The normalized global objective $\frac{1}{3} \sum_{i=0}^2 \mathbb{E}[f_i(x, \xi_i)]$ is
bounded below on $\mathbb{R}$. -/
theorem bddBelow_syntheticGlobalAvg : BddBelow (Set.range syntheticGlobalAvg) := by
  refine ⟨-(710 / 3 : ℝ), Set.forall_mem_range.mpr fun x => ?_⟩
  rw [syntheticGlobalAvg_def]
  linarith [neg_710_le_syntheticGlobalSum x]

/-- Coercivity of $u_2$ as $x \to +\infty$. -/
theorem tendsto_syntheticExpectedLocal_one_atTop :
    Tendsto (syntheticExpectedLocal 1) atTop atTop := by
  have hev : (fun x => (1620 : ℝ) * x - 12600) =ᶠ[atTop] syntheticExpectedLocal 1 := by
    filter_upwards [eventually_gt_atTop (10 : ℝ)] with x hx
    rw [syntheticExpectedLocal_eq, syntheticLocalCost_one_of_gt hx, zero_mul, add_zero]
  exact Tendsto.congr' hev
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1620)).atTop_add tendsto_const_nhds)

/-- Coercivity of $u_2$ as $x \to -\infty$. -/
theorem tendsto_syntheticExpectedLocal_one_atBot :
    Tendsto (syntheticExpectedLocal 1) atBot atTop := by
  have hev : (fun x => (-2220 : ℝ) * x - 16600) =ᶠ[atBot] syntheticExpectedLocal 1 := by
    filter_upwards [eventually_lt_atBot (-10 : ℝ)] with x hx
    rw [syntheticExpectedLocal_eq, syntheticLocalCost_one_of_lt hx, zero_mul, add_zero]
  refine Tendsto.congr' hev ?_
  have hneg : Tendsto (fun x : ℝ => (-2220 : ℝ) * x) atBot atTop := by
    simpa [neg_mul] using
      (tendsto_neg_atBot_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2220))
  exact hneg.atTop_add tendsto_const_nhds

/-- Coercivity of the global sum objective as $x \to +\infty$. -/
theorem tendsto_syntheticGlobalSum_atTop :
    Tendsto syntheticGlobalSum atTop atTop := by
  have hev : (fun x => (6156 : ℝ) * x - 47016) =ᶠ[atTop] syntheticGlobalSum := by
    filter_upwards [eventually_gt_atTop (10 : ℝ)] with x hx
    exact (syntheticGlobalSum_of_gt hx).symm
  exact Tendsto.congr' hev
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 6156)).atTop_add tendsto_const_nhds)

/-- Coercivity of the global sum objective as $x \to -\infty$. -/
theorem tendsto_syntheticGlobalSum_atBot :
    Tendsto syntheticGlobalSum atBot atTop := by
  have hev : (fun x => (-5104 : ℝ) * x - 44264) =ᶠ[atBot] syntheticGlobalSum := by
    filter_upwards [eventually_lt_atBot (-10 : ℝ)] with x hx
    exact (syntheticGlobalSum_of_lt hx).symm
  refine Tendsto.congr' hev ?_
  have hneg : Tendsto (fun x : ℝ => (-5104 : ℝ) * x) atBot atTop := by
    simpa [neg_mul] using
      (tendsto_neg_atBot_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 5104))
  exact hneg.atTop_add tendsto_const_nhds

private lemma not_convexOn_of_midpoint_lt {f : ℝ → ℝ} {s : Set ℝ}
    (hm : (-1 : ℝ) ∈ s) (hp : (1 : ℝ) ∈ s)
    (hstrict : (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 < f 0) :
    ¬ ConvexOn ℝ s f := by
  intro hc
  have hmid := hc.2 hm hp (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [hzero] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- Node $1$'s expected objective $u_2$ is strictly non-convex on $[-9/4, 9/4]$. -/
theorem not_convexOn_syntheticExpectedLocal_one_box :
    ¬ ConvexOn ℝ (Set.Icc (-(9 / 4 : ℝ)) (9 / 4)) (syntheticExpectedLocal 1) := by
  refine not_convexOn_of_midpoint_lt (by constructor <;> norm_num) (by constructor <;> norm_num) ?_
  simp only [syntheticExpectedLocal_eq]
  rw [syntheticLocalCost_one_of_abs_le (by norm_num),
    syntheticLocalCost_one_of_abs_le (by norm_num),
    syntheticLocalCost_one_of_abs_le (by norm_num)]
  norm_num

/-- Node $1$'s expected objective $u_2$ is strictly non-convex on $[-4, 4]$. -/
theorem not_convexOn_syntheticExpectedLocal_one_four :
    ¬ ConvexOn ℝ (Set.Icc (-4 : ℝ) 4) (syntheticExpectedLocal 1) := fun hc =>
  not_convexOn_syntheticExpectedLocal_one_box
    (hc.subset (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (convex_Icc _ _))

/-- Node $1$'s expected objective $u_2$ is strictly non-convex on $\mathbb{R}$. -/
theorem not_convexOn_syntheticExpectedLocal_one_univ :
    ¬ ConvexOn ℝ Set.univ (syntheticExpectedLocal 1) := fun hc =>
  not_convexOn_syntheticExpectedLocal_one_box (hc.subset (Set.subset_univ _) (convex_Icc _ _))

/-- The global sum objective $\sum_{i=0}^2 u_i$ is strictly non-convex on $[-9/4, 9/4]$. -/
theorem not_convexOn_syntheticGlobalSum_box :
    ¬ ConvexOn ℝ (Set.Icc (-(9 / 4 : ℝ)) (9 / 4)) syntheticGlobalSum := by
  refine not_convexOn_of_midpoint_lt (by constructor <;> norm_num) (by constructor <;> norm_num) ?_
  rw [syntheticGlobalSum_of_abs_le (by norm_num),
    syntheticGlobalSum_of_abs_le (by norm_num),
    syntheticGlobalSum_of_abs_le (by norm_num)]
  norm_num

/-- The global sum objective $\sum_{i=0}^2 u_i$ is strictly non-convex on $[-4, 4]$. -/
theorem not_convexOn_syntheticGlobalSum_four :
    ¬ ConvexOn ℝ (Set.Icc (-4 : ℝ) 4) syntheticGlobalSum := fun hc =>
  not_convexOn_syntheticGlobalSum_box
    (hc.subset (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (convex_Icc _ _))

/-- The global sum objective $\sum_{i=0}^2 u_i$ is strictly non-convex on $\mathbb{R}$. -/
theorem not_convexOn_syntheticGlobalSum_univ :
    ¬ ConvexOn ℝ Set.univ syntheticGlobalSum := fun hc =>
  not_convexOn_syntheticGlobalSum_box (hc.subset (Set.subset_univ _) (convex_Icc _ _))

/-- The normalized global objective $\frac{1}{3} \sum_{i=0}^2 u_i$ is strictly non-convex on
$[-9/4, 9/4]$. -/
theorem not_convexOn_syntheticGlobalAvg_box :
    ¬ ConvexOn ℝ (Set.Icc (-(9 / 4 : ℝ)) (9 / 4)) syntheticGlobalAvg := by
  refine not_convexOn_of_midpoint_lt (by constructor <;> norm_num) (by constructor <;> norm_num) ?_
  simp only [syntheticGlobalAvg_def]
  rw [syntheticGlobalSum_of_abs_le (by norm_num),
    syntheticGlobalSum_of_abs_le (by norm_num),
    syntheticGlobalSum_of_abs_le (by norm_num)]
  norm_num

/-- The normalized global objective $\frac{1}{3} \sum_{i=0}^2 u_i$ is strictly non-convex on
$[-4, 4]$. -/
theorem not_convexOn_syntheticGlobalAvg_four :
    ¬ ConvexOn ℝ (Set.Icc (-4 : ℝ) 4) syntheticGlobalAvg := fun hc =>
  not_convexOn_syntheticGlobalAvg_box
    (hc.subset (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (convex_Icc _ _))

/-- The normalized global objective $\frac{1}{3} \sum_{i=0}^2 u_i$ is strictly non-convex on
$\mathbb{R}$. -/
theorem not_convexOn_syntheticGlobalAvg_univ :
    ¬ ConvexOn ℝ Set.univ syntheticGlobalAvg := fun hc =>
  not_convexOn_syntheticGlobalAvg_box (hc.subset (Set.subset_univ _) (convex_Icc _ _))

/-! ### 5. Three-node communication topologies and consensus contraction -/

/-- Three-node fully connected communication graph $K_3$ on `Fin 3`. -/
def completeGraph3 : SimpleGraph (Fin 3) := ⊤

/-- Three-node path tree network $0 - 1 - 2$ on `Fin 3`. -/
def treeGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by lia⟩

/-- Definitional characterization of adjacency in `completeGraph3`. -/
@[simp]
theorem completeGraph3_adj (i j : Fin 3) : completeGraph3.Adj i j ↔ i ≠ j :=
  Iff.rfl

/-- Definitional characterization of adjacency in `treeGraph3`. -/
theorem treeGraph3_adj (i j : Fin 3) :
    treeGraph3.Adj i j ↔ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) :=
  Iff.rfl

/-- Decidable adjacency relation on `treeGraph3`. -/
instance instDecidableRelTreeGraph3Adj : DecidableRel treeGraph3.Adj :=
  fun i j => decidable_of_iff ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)) (treeGraph3_adj i j).symm

/-- The three-node complete graph `completeGraph3` is connected. -/
theorem completeGraph3_connected : completeGraph3.Connected := by
  refine ⟨fun u v => ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable huv

/-- The three-node path graph `treeGraph3` is connected. -/
theorem treeGraph3_connected : treeGraph3.Connected := by
  have h01 : treeGraph3.Adj 0 1 := Or.inl rfl
  have h12 : treeGraph3.Adj 1 2 := Or.inl rfl
  have h0_reach : ∀ v : Fin 3, treeGraph3.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  refine ⟨fun u v => (h0_reach u).symm.trans (h0_reach v)⟩

/-- The three-node path graph `treeGraph3` is a tree. -/
theorem treeGraph3_isTree : treeGraph3.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨treeGraph3_connected, ?_⟩
  have hset : treeGraph3.edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
    ext e
    rcases e with ⟨a, b⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff, treeGraph3_adj]
    fin_cases a <;> fin_cases b <;> decide
  have hne : (s((0 : Fin 3), 1) : Sym2 (Fin 3)) ≠ s(1, 2) := by simp
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hset,
    Finset.card_pair hne, Nat.card_fin]

/-- The tree topology `treeGraph3` is strictly sparser than `completeGraph3`. -/
theorem treeGraph3_lt_completeGraph3 : treeGraph3 < completeGraph3 := by
  refine lt_of_le_of_ne (fun _ _ hadj => hadj.ne) ?_
  intro h
  have hadj : treeGraph3.Adj 0 2 := by rw [h]; simp
  rcases hadj with h1 | h2
  · simp at h1
  · simp at h2

/-- Doubly stochastic consensus weight matrix for `completeGraph3` with contraction factor
$\lambda_W = 0.5$, given by $\frac{1}{2} J + \frac{1}{2} I_3$. -/
noncomputable def completeWeight3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.completeConsensus (Fin 3) +
    (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional unfolding of `completeWeight3`. -/
theorem completeWeight3_def :
    completeWeight3 =
      (1 / 2 : ℝ) • Matrix.completeConsensus (Fin 3) +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  rfl

@[simp]
theorem completeWeight3_apply (i j : Fin 3) :
    completeWeight3 i j = if i = j then (2 / 3 : ℝ) else 1 / 6 := by
  simp only [completeWeight3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.completeConsensus_apply, Fintype.card_fin, Matrix.one_apply]
  split_ifs <;> norm_num

/-- Doubly stochastic Metropolis–Hastings weight matrix for `treeGraph3`:
`[[2/3, 1/3, 0], [1/3, 1/3, 1/3], [0, 1/3, 2/3]]`. -/
noncomputable def treeWeight3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 / 3, 1 / 3, 0; 1 / 3, 1 / 3, 1 / 3; 0, 1 / 3, 2 / 3]

/-- Definitional unfolding of `treeWeight3`. -/
theorem treeWeight3_def :
    treeWeight3 = !![2 / 3, 1 / 3, 0; 1 / 3, 1 / 3, 1 / 3; 0, 1 / 3, 2 / 3] :=
  rfl

private lemma treeGraph3_neighborFinset_zero : treeGraph3.neighborFinset 0 = {1} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, treeGraph3_adj]
  fin_cases j <;> decide

private lemma treeGraph3_neighborFinset_one : treeGraph3.neighborFinset 1 = {0, 2} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
    treeGraph3_adj]
  fin_cases j <;> decide

private lemma treeGraph3_neighborFinset_two : treeGraph3.neighborFinset 2 = {1} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, treeGraph3_adj]
  fin_cases j <;> decide

/-- Off-diagonal entries of `treeWeight3` match the Metropolis–Hastings rule
$1 / (1 + \max(\deg i, \deg j))$ on `treeGraph3`. -/
theorem treeWeight3_eq_metropolis {i j : Fin 3} (hij : i ≠ j) :
    treeWeight3 i j =
      if treeGraph3.Adj i j then
        (1 : ℝ) / (1 + max (treeGraph3.degree i) (treeGraph3.degree j))
      else 0 := by
  have hd0 : treeGraph3.degree 0 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, treeGraph3_neighborFinset_zero]; simp
  have hd1 : treeGraph3.degree 1 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, treeGraph3_neighborFinset_one]; simp
  have hd2 : treeGraph3.degree 2 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, treeGraph3_neighborFinset_two]; simp
  fin_cases i <;> fin_cases j <;>
    simp_all [treeWeight3, treeGraph3] <;>
    norm_num

/-- `completeWeight3` is symmetric. -/
theorem completeWeight3_isSymm : completeWeight3.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, completeWeight3_apply]
  split_ifs with h1 h2 <;> simp_all

/-- `treeWeight3` is symmetric. -/
theorem treeWeight3_isSymm : treeWeight3.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [treeWeight3]

/-- `completeWeight3` is doubly stochastic. -/
theorem completeWeight3_mem_doublyStochastic : completeWeight3 ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [completeWeight3_apply]; split_ifs <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

/-- `treeWeight3` is doubly stochastic. -/
theorem treeWeight3_mem_doublyStochastic : treeWeight3 ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [treeWeight3] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three, treeWeight3] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_three, treeWeight3] <;> norm_num

/-- `completeWeight3` has strictly positive diagonal entries. -/
theorem completeWeight3_diag_pos (i : Fin 3) : 0 < completeWeight3 i i := by
  simp [completeWeight3_apply]

/-- `treeWeight3` has strictly positive diagonal entries. -/
theorem treeWeight3_diag_pos (i : Fin 3) : 0 < treeWeight3 i i := by
  fin_cases i <;> norm_num [treeWeight3]

/-- Off-diagonal positivity of `completeWeight3` matches adjacency in `completeGraph3`. -/
theorem completeWeight3_pos_iff_adj {i j : Fin 3} (hij : i ≠ j) :
    0 < completeWeight3 i j ↔ completeGraph3.Adj i j := by
  simp [completeWeight3_apply, hij]

/-- Off-diagonal positivity of `treeWeight3` matches adjacency in `treeGraph3`. -/
theorem treeWeight3_pos_iff_adj {i j : Fin 3} (hij : i ≠ j) :
    0 < treeWeight3 i j ↔ treeGraph3.Adj i j := by
  fin_cases i <;> fin_cases j <;> simp_all [treeWeight3, treeGraph3_adj]

/-- Off-diagonal zero entries of `treeWeight3` match non-adjacency in `treeGraph3`. -/
theorem treeWeight3_eq_zero_iff_not_adj {i j : Fin 3} (hij : i ≠ j) :
    treeWeight3 i j = 0 ↔ ¬ treeGraph3.Adj i j := by
  fin_cases i <;> fin_cases j <;> simp_all [treeWeight3, treeGraph3_adj]

/-- Average of a three-node vector $x \in \mathbb{R}^3$. -/
noncomputable def mean3 (x : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, x i) / 3

/-- Definitional unfolding of `mean3`. -/
theorem mean3_def (x : Fin 3 → ℝ) : mean3 x = (∑ i : Fin 3, x i) / 3 :=
  rfl

/-- Applying `Matrix.completeConsensus (Fin 3)` gives the constant mean vector $\bar{x} \mathbf{1}$.
-/
@[simp]
theorem completeConsensus3_mulVec (x : Fin 3 → ℝ) :
    Matrix.completeConsensus (Fin 3) *ᵥ x = fun _ => mean3 x := by
  ext i
  simp [Matrix.completeConsensus_mulVec_apply, mean3_def, Fin.sum_univ_three]
  ring

/-- Squared Euclidean consensus residual $\|x - \bar{x} \mathbf{1}\|_2^2$. -/
noncomputable def consensusResidualSq (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (x i - mean3 x) ^ 2

/-- Definitional unfolding of `consensusResidualSq`. -/
theorem consensusResidualSq_def (x : Fin 3 → ℝ) :
    consensusResidualSq x = ∑ i : Fin 3, (x i - mean3 x) ^ 2 :=
  rfl

/-- `consensusResidualSq x` equals $\|x - Jx\|_2^2$ in `EuclideanSpace ℝ (Fin 3)`. -/
theorem consensusResidualSq_eq_norm_sq (x : Fin 3 → ℝ) :
    consensusResidualSq x =
      ‖WithLp.toLp 2 (x - Matrix.completeConsensus (Fin 3) *ᵥ x)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [consensusResidualSq_def]

private lemma mean3_mulVec_of_mem {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin 3)) (x : Fin 3 → ℝ) :
    mean3 (W *ᵥ x) = mean3 x := by
  rw [mean3_def, mean3_def, sum_mulVec_of_mem_doublyStochastic hW]

/-- Exact consensus contraction of `completeWeight3` with factor $\lambda_W = 1/2$. -/
theorem consensusResidualSq_completeWeight3 (x : Fin 3 → ℝ) :
    consensusResidualSq (completeWeight3 *ᵥ x) = (1 / 2 : ℝ) ^ 2 * consensusResidualSq x := by
  rw [consensusResidualSq_def, consensusResidualSq_def,
    mean3_mulVec_of_mem completeWeight3_mem_doublyStochastic]
  simp only [mean3_def, Fin.sum_univ_three, Matrix.mulVec, dotProduct, completeWeight3_apply]
  norm_num
  ring

/-- Exact Euclidean norm consensus contraction of `completeWeight3` with factor $1/2$. -/
theorem norm_consensus_completeWeight3 (x : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (completeWeight3 *ᵥ x - Matrix.completeConsensus (Fin 3) *ᵥ x)‖ =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (x - Matrix.completeConsensus (Fin 3) *ᵥ x)‖ := by
  have hmean : Matrix.completeConsensus (Fin 3) *ᵥ (completeWeight3 *ᵥ x) =
      Matrix.completeConsensus (Fin 3) *ᵥ x := by
    rw [completeConsensus3_mulVec, completeConsensus3_mulVec,
      mean3_mulVec_of_mem completeWeight3_mem_doublyStochastic]
  have hsq : ‖WithLp.toLp 2 (completeWeight3 *ᵥ x -
        Matrix.completeConsensus (Fin 3) *ᵥ x)‖ ^ 2 =
      ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (x - Matrix.completeConsensus (Fin 3) *ᵥ x)‖) ^ 2 := by
    conv_lhs => rw [← hmean, ← consensusResidualSq_eq_norm_sq]
    rw [consensusResidualSq_completeWeight3, consensusResidualSq_eq_norm_sq]
    ring
  nlinarith [norm_nonneg (WithLp.toLp 2 (completeWeight3 *ᵥ x -
      Matrix.completeConsensus (Fin 3) *ᵥ x)),
    norm_nonneg (WithLp.toLp 2 (x - Matrix.completeConsensus (Fin 3) *ᵥ x))]

/-- Consensus contraction bound of `treeWeight3` with factor $\lambda_W = 2/3$. -/
theorem consensusResidualSq_treeWeight3_le (x : Fin 3 → ℝ) :
    consensusResidualSq (treeWeight3 *ᵥ x) ≤ (2 / 3 : ℝ) ^ 2 * consensusResidualSq x := by
  rw [consensusResidualSq_def, consensusResidualSq_def,
    mean3_mulVec_of_mem treeWeight3_mem_doublyStochastic]
  simp only [mean3_def, Fin.sum_univ_three, Matrix.mulVec, dotProduct, treeWeight3]
  norm_num
  have hdiff : (2 / 3 : ℝ) ^ 2 *
      ((x 0 - (x 0 + x 1 + x 2) / 3) ^ 2 + (x 1 - (x 0 + x 1 + x 2) / 3) ^ 2 +
        (x 2 - (x 0 + x 1 + x 2) / 3) ^ 2) -
      ((2 / 3 * x 0 + 1 / 3 * x 1 - (x 0 + x 1 + x 2) / 3) ^ 2 +
        (1 / 3 * x 0 + 1 / 3 * x 1 + 1 / 3 * x 2 - (x 0 + x 1 + x 2) / 3) ^ 2 +
        (1 / 3 * x 1 + 2 / 3 * x 2 - (x 0 + x 1 + x 2) / 3) ^ 2) =
      (2 / 3 : ℝ) * (x 1 - (x 0 + x 1 + x 2) / 3) ^ 2 := by ring
  linarith [sq_nonneg (x 1 - (x 0 + x 1 + x 2) / 3)]

/-- Euclidean norm consensus contraction bound of `treeWeight3` with factor $2/3$. -/
theorem norm_consensus_treeWeight3_le (x : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (treeWeight3 *ᵥ x - Matrix.completeConsensus (Fin 3) *ᵥ x)‖ ≤
      (2 / 3 : ℝ) * ‖WithLp.toLp 2 (x - Matrix.completeConsensus (Fin 3) *ᵥ x)‖ := by
  have hmean : Matrix.completeConsensus (Fin 3) *ᵥ (treeWeight3 *ᵥ x) =
      Matrix.completeConsensus (Fin 3) *ᵥ x := by
    rw [completeConsensus3_mulVec, completeConsensus3_mulVec,
      mean3_mulVec_of_mem treeWeight3_mem_doublyStochastic]
  have hsq : ‖WithLp.toLp 2 (treeWeight3 *ᵥ x - Matrix.completeConsensus (Fin 3) *ᵥ x)‖ ^ 2 ≤
      ((2 / 3 : ℝ) * ‖WithLp.toLp 2 (x - Matrix.completeConsensus (Fin 3) *ᵥ x)‖) ^ 2 := by
    conv_lhs => rw [← hmean, ← consensusResidualSq_eq_norm_sq]
    calc consensusResidualSq (treeWeight3 *ᵥ x)
        ≤ (2 / 3 : ℝ) ^ 2 * consensusResidualSq x := consensusResidualSq_treeWeight3_le x
      _ = ((2 / 3 : ℝ) *
            ‖WithLp.toLp 2 (x - Matrix.completeConsensus (Fin 3) *ᵥ x)‖) ^ 2 := by
          rw [consensusResidualSq_eq_norm_sq]; ring
  nlinarith [norm_nonneg (WithLp.toLp 2 (treeWeight3 *ᵥ x -
      Matrix.completeConsensus (Fin 3) *ᵥ x)),
    norm_nonneg (WithLp.toLp 2 (x - Matrix.completeConsensus (Fin 3) *ᵥ x))]

/-- Sharpness of the $2/3$ consensus contraction factor for `treeWeight3`, attained at the
Fiedler eigenvector $x_0 = (1, 0, -1)$. -/
theorem consensusResidualSq_treeWeight3_sharp :
    let x₀ : Fin 3 → ℝ := ![1, 0, -1]
    0 < consensusResidualSq x₀ ∧
      consensusResidualSq (treeWeight3 *ᵥ x₀) = (2 / 3 : ℝ) ^ 2 * consensusResidualSq x₀ := by
  intro x₀
  rw [consensusResidualSq_def, consensusResidualSq_def,
    mean3_mulVec_of_mem treeWeight3_mem_doublyStochastic]
  simp only [x₀, mean3_def, Fin.sum_univ_three, Matrix.mulVec, dotProduct, treeWeight3]
  norm_num

/-- The fully connected network contraction factor $1/2$ is strictly smaller than the tree
network contraction factor $2/3$. -/
theorem completeContraction_lt_treeContraction : (1 / 2 : ℝ) < 2 / 3 := by
  norm_num

/-- On the test vector $x_0 = (1, 0, -1)$, one consensus round on `completeWeight3` leaves a
strictly smaller residual than one round on `treeWeight3`. -/
theorem completeWeight3_strictly_faster_on_x0 :
    let x₀ : Fin 3 → ℝ := ![1, 0, -1]
    consensusResidualSq (completeWeight3 *ᵥ x₀) < consensusResidualSq (treeWeight3 *ᵥ x₀) := by
  intro x₀
  rw [consensusResidualSq_completeWeight3, consensusResidualSq_treeWeight3_sharp.2]
  nlinarith [consensusResidualSq_treeWeight3_sharp.1]

/-- `completeGraph3` with `completeWeight3` satisfies `IsCommunicationNetwork` (`A7`). -/
theorem isCommunicationNetwork_completeGraph3 :
    IsCommunicationNetwork completeGraph3 completeWeight3 :=
  ⟨completeGraph3_connected, completeWeight3_mem_doublyStochastic, completeWeight3_isSymm,
    completeWeight3_diag_pos, fun _ _ hij => completeWeight3_pos_iff_adj hij⟩

/-- `treeGraph3` with `treeWeight3` satisfies `IsCommunicationNetwork` (`A7`). -/
theorem isCommunicationNetwork_treeGraph3 :
    IsCommunicationNetwork treeGraph3 treeWeight3 :=
  ⟨treeGraph3_connected, treeWeight3_mem_doublyStochastic, treeWeight3_isSymm,
    treeWeight3_diag_pos, fun _ _ hij => treeWeight3_pos_iff_adj hij⟩

/-- Spectral contraction norm `rhoW completeWeight3 = 1 / 2`. -/
theorem rhoW_completeWeight3 : rhoW completeWeight3 = 1 / 2 := by
  have hsub : completeWeight3 - Matrix.completeConsensus (Fin 3) =
      (1 / 2 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.completeConsensus (Fin 3)) := by
    rw [completeWeight3_def]
    ext i j; simp; ring
  have hle : rhoW completeWeight3 ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    rw [Matrix.kronIdCLM_apply]
    have hx : ‖Matrix.kronIdMap (completeWeight3 - Matrix.completeConsensus (Fin 3)) x‖ ^ 2 ≤
        (1 / 2 * ‖x‖) ^ 2 := by
      rw [hsub, PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Matrix.kronIdMap_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.completeConsensus_apply, Fintype.card_fin, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      norm_num
      nlinarith [sq_nonneg (x 0 + x 1 + x 2)]
    exact le_of_sq_le_sq hx (mul_nonneg (by norm_num) (norm_nonneg _))
  have hge : 1 / 2 ≤ rhoW completeWeight3 := by
    let v : PiLp 2 (fun _ : Fin 3 => ℝ) := WithLp.toLp 2 ![1, 0, -1]
    have hv : ‖v‖ = Real.sqrt 2 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]; norm_num [v]
    have hmv : ‖Matrix.kronIdCLM (E := ℝ)
        (completeWeight3 - Matrix.completeConsensus (Fin 3)) v‖ = 1 / 2 * Real.sqrt 2 := by
      rw [Matrix.kronIdCLM_apply]
      have hsq : ‖Matrix.kronIdMap (completeWeight3 - Matrix.completeConsensus (Fin 3)) v‖ ^ 2 =
          (1 / 2 * Real.sqrt 2) ^ 2 := by
        rw [hsub, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
        simp [Matrix.kronIdMap_apply, Fin.sum_univ_three, v]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hop :=
      (Matrix.kronIdCLM (E := ℝ) (completeWeight3 - Matrix.completeConsensus (Fin 3))).le_opNorm v
    rw [hmv, hv] at hop
    exact le_of_mul_le_mul_right hop (Real.sqrt_pos.mpr (by norm_num))
  exact le_antisymm hle hge

/-- Spectral contraction norm `rhoW treeWeight3 = 2 / 3`. -/
theorem rhoW_treeWeight3 : rhoW treeWeight3 = 2 / 3 := by
  have hle : rhoW treeWeight3 ≤ 2 / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    rw [Matrix.kronIdCLM_apply]
    have hx : ‖Matrix.kronIdMap (treeWeight3 - Matrix.completeConsensus (Fin 3)) x‖ ^ 2 ≤
        (2 / 3 * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Matrix.kronIdMap_apply, Fin.sum_univ_three, Matrix.sub_apply,
        Matrix.completeConsensus_apply, Fintype.card_fin, treeWeight3, smul_eq_mul,
        Real.norm_eq_abs, sq_abs, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
      nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1)]
    exact le_of_sq_le_sq hx (mul_nonneg (by norm_num) (norm_nonneg _))
  have hge : 2 / 3 ≤ rhoW treeWeight3 := by
    let v : PiLp 2 (fun _ : Fin 3 => ℝ) := WithLp.toLp 2 ![1, 0, -1]
    have hv : ‖v‖ = Real.sqrt 2 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]; norm_num [v]
    have hmv : ‖Matrix.kronIdCLM (E := ℝ)
        (treeWeight3 - Matrix.completeConsensus (Fin 3)) v‖ = 2 / 3 * Real.sqrt 2 := by
      rw [Matrix.kronIdCLM_apply]
      have hsq : ‖Matrix.kronIdMap (treeWeight3 - Matrix.completeConsensus (Fin 3)) v‖ ^ 2 =
          (2 / 3 * Real.sqrt 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
        simp [Matrix.kronIdMap_apply, Fin.sum_univ_three, treeWeight3, v]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hop :=
      (Matrix.kronIdCLM (E := ℝ) (treeWeight3 - Matrix.completeConsensus (Fin 3))).le_opNorm v
    rw [hmv, hv] at hop
    exact le_of_mul_le_mul_right hop (Real.sqrt_pos.mpr (by norm_num))
  exact le_antisymm hle hge

end Papers.arxiv_2405_07100
