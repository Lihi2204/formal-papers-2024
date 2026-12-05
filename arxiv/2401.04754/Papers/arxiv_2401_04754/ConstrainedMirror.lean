module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin, Asmaa
   Abdo, Mohammad Alcheikh, "Optimal Convergence Rate for Mirror Descent Methods with special
   Time-Varying Step Sizes Rules", arXiv:2401.04754, https://arxiv.org/abs/2401.04754. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2401_04754.Fundamentals

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Constrained Mirror Descent with Time-Varying Step Sizes and Euclidean Benchmarks

This module formalizes the classical constrained non-smooth mirror-descent method and its concrete
Euclidean benchmark problem instantiations under standard Lean axioms for `arXiv:2401.04754`
("Optimal Convergence Rate for Mirror Descent Methods with special Time-Varying Step Sizes Rules").

Given a constrained convex minimization problem $\min_{x \in Q} f(x)$ equipped with a
differentiable $\sigma$-strongly convex prox-function $\psi : E \to \mathbb{R}$, we formalize:

1. **Ergodic step-size weighting and constrained mirror-descent runs**:
   the power-weighted iterate average $\hat{x} = (\sum_{k=1}^N \gamma_k^{-m})^{-1}
   \sum_{k=1}^N \gamma_k^{-m} x^k$ (`mirrorAvg`), the relational trajectory predicate
   `IsMirrorDescentRun`, and the constructive canonical recursion `mirrorDescentRun` built from
   `Optimization.bregmanProx` and `chooseSubgrad`.
2. **General $m \ge -1$ convergence inequality and time-varying step-size rates**:
   the general bound `theo_main_ineq_mirror_desc` (and its constructive Lipschitz counterpart
   `theo_main_ineq_mirror_desc_lipschitz`), the classical $O(\log(N) / \sqrt{N})$ rate at $m = -1$
   (`corollary_mirror_m_minus1` and `corollary_mirror_m_minus1_unconditional`), the optimal
   $O(1 / \sqrt{N})$ rate at $m = 0$ (`corollary_mirror_m_0`), and the optimal $O(1 / \sqrt{N})$
   rate for all $m \ge 1$ (`corollary_mirror_m_all` and `corollary_mirror_m_all_lipschitz`).
3. **Euclidean unit-ball benchmark instantiations**:
   the Euclidean prox-structure $\psi(x) = \frac{1}{2}\|x\|_2^2$ on $\mathbb{R}^n$
   (`EuclideanSpace ℝ (Fin n)`), the closed unit ball `euclideanUnitBall`, the uniform unit-sphere
   point `uniformUnitVec`, the antipodal boundary initializer `antipodalBoundaryPoint` maximizing
   $V_\psi(x^*, \cdot)$ over the unit ball, and the four non-smooth convex Lipschitz benchmark
   problems with concrete $O(1 / \sqrt{N})$ convergence guarantees:
   - Best approximation to an exterior point (`bestApproxObj`, exact optimal value $f^* = 9$ when
     $\|A\|_2 = 10$, `bestApprox_mirrorDescent_rate`, `bestApprox_norm_ten_rates`).
   - Fermat–Torricelli–Steiner average Euclidean distance (`fermatSteinerObj`,
     `fermatSteinerObj_const`, `fermatSteiner_mirrorDescent_rate`).
   - Smallest covering ball maximum Euclidean distance (`smallestCoveringObj`,
     `smallestCovering_mirrorDescent_rate`).
   - Pointwise maximum of finitely many affine functions (`maxLinearObj`, `maxLinearLipConst`,
     `maxLinear_mirrorDescent_rate`).

## Main declarations

- Ergodic averaging and mirror-descent trajectories:
  `mirrorAvg`, `mirrorAvg_def`, `mirrorAvg_eq_smul_sum`, `mirrorAvg_mem`, `mirrorAvg_zero`,
  `mirrorAvg_neg_one`, `mirrorAvg_canonicalStepSize`, `mirrorAvg_canonicalStepSize_neg_one`,
  `IsMirrorDescentRun`, `isMirrorDescentRun_def`, `IsMirrorDescentRun.mono`,
  `mirrorDescentRun`, `mirrorDescentRun_zero`, `mirrorDescentRun_one`, `mirrorDescentRun_add_two`,
  `mirrorDescentRun_succ`, `mirrorDescentRun_mem`, `mirrorDescentRun_isMirrorDescentRun`.
- Main convergence inequality and canonical step-size corollaries:
  `theo_main_ineq_mirror_desc`, `theo_main_ineq_mirror_desc_lipschitz`,
  `corollary_mirror_m_minus1`, `corollary_mirror_m_minus1_unconditional`,
  `corollary_mirror_m_0`, `corollary_mirror_m_all`, `corollary_mirror_m_all_lipschitz`.
- Euclidean unit-ball prox-structure and initializers:
  `euclideanProx`, `euclideanProx_def`, `strongConvexOn_euclideanProx`,
  `differentiable_euclideanProx`, `continuous_euclideanProx`, `bregmanDivergence_euclideanProx`,
  `euclideanUnitBall`, `euclideanUnitBall_def`, `mem_euclideanUnitBall_iff`,
  `convex_euclideanUnitBall`, `isCompact_euclideanUnitBall`, `zero_mem_euclideanUnitBall`,
  `bregmanDivergence_euclideanProx_le_two`, `uniformUnitVec`, `uniformUnitVec_def`,
  `norm_uniformUnitVec`, `uniformUnitVec_mem_euclideanUnitBall`,
  `bregmanDivergence_zero_le_uniformUnitVec`, `antipodalBoundaryPoint`,
  `antipodalBoundaryPoint_def`, `norm_antipodalBoundaryPoint`,
  `antipodalBoundaryPoint_mem_euclideanUnitBall`,
  `bregmanDivergence_le_antipodalBoundaryPoint`.
- Benchmark objectives and concrete convergence rates:
  `bestApproxObj`, `bestApproxObj_def`, `bestApproxObj_self`, `convexOn_bestApproxObj`,
  `abs_bestApproxObj_sub_le`, `isMinOn_bestApproxObj_closedUnitBall`,
  `bestApproxObj_min_eq_sub_one`, `bestApprox_mirrorDescent_rate`, `bestApprox_norm_ten_rates`,
  `exists_bestApprox_norm_ten`,
  `fermatSteinerObj`, `fermatSteinerObj_def`, `fermatSteinerObj_const`,
  `convexOn_fermatSteinerObj`, `abs_fermatSteinerObj_sub_le`, `fermatSteiner_mirrorDescent_rate`,
  `smallestCoveringObj`, `smallestCoveringObj_def`, `convexOn_smallestCoveringObj`,
  `abs_smallestCoveringObj_sub_le`, `mem_subdiffOn_smallestCoveringObj`,
  `smallestCovering_mirrorDescent_rate`,
  `maxLinearObj`, `maxLinearObj_def`, `maxLinearLipConst`, `maxLinearLipConst_def`,
  `maxLinearLipConst_nonneg`, `maxLinearLipConst_pos`, `convexOn_maxLinearObj`,
  `abs_maxLinearObj_sub_le`, `exists_activeSubgrad_maxLinearObj`,
  `maxLinear_mirrorDescent_rate`.

## Source correspondence

- `mainFullpaper.tex`:
  - `\label{main_constrained_prob}`,
    `\label{alg_mirror_descent}`: `mirrorAvg`, `IsMirrorDescentRun`, `mirrorDescentRun`,
    `mirrorDescentRun_isMirrorDescentRun`.
  - `\label{theo_main_ineq_mirror_desc}`: `theo_main_ineq_mirror_desc`,
    `theo_main_ineq_mirror_desc_lipschitz`.
  - `\label{steps_rules}`, `\label{corollary_mirror_m_minus1}`: `corollary_mirror_m_minus1`,
    `corollary_mirror_m_minus1_unconditional`.
  - `\label{corollary_mirror_m_0}`:
    `corollary_mirror_m_0`.
  - `\label{corollary_mirror_m_all}`,
    `\label{remark_k_gretear_minus1_mirror}`: `corollary_mirror_m_all`,
    `corollary_mirror_m_all_lipschitz`.
- `mainFullpaper.tex`:
  - Euclidean unit-ball prox-structure and initial points: `euclideanProx`, `euclideanUnitBall`,
    `uniformUnitVec`, `antipodalBoundaryPoint`.
  - `\label{best_approx_prob}`: `bestApproxObj`, `isMinOn_bestApproxObj_closedUnitBall`,
    `bestApproxObj_min_eq_sub_one`, `bestApprox_mirrorDescent_rate`, `bestApprox_norm_ten_rates`,
    `exists_bestApprox_norm_ten`.
  - `\label{Fermat_prob}`: `fermatSteinerObj`, `fermatSteinerObj_const`,
    `convexOn_fermatSteinerObj`, `abs_fermatSteinerObj_sub_le`, `fermatSteiner_mirrorDescent_rate`.
  - `\label{smallest_covering_prob}`: `smallestCoveringObj`, `convexOn_smallestCoveringObj`,
    `abs_smallestCoveringObj_sub_le`, `smallestCovering_mirrorDescent_rate`.
  - `\label{prob_max_linears}`: `maxLinearObj`, `maxLinearLipConst`, `convexOn_maxLinearObj`,
    `abs_maxLinearObj_sub_le`, `exists_activeSubgrad_maxLinearObj`,
    `maxLinear_mirrorDescent_rate`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_04754

/-! ### Power-Weighted Ergodic Averages and Constrained Mirror-Descent Runs -/

section AlgorithmAndAveraging

section ErgodicAverage

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The power-weighted ergodic average
`(∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m))⁻¹ • ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) • x k`
of an iterate sequence `x : ℕ → E` with step sizes `γ : ℕ → ℝ` and exponent parameter `m : ℝ`. -/
noncomputable def mirrorAvg (γ : ℕ → ℝ) (m : ℝ) (N : ℕ) (x : ℕ → E) : E :=
  weightedAvg (Finset.Icc 1 N) (fun k ↦ (γ k) ^ (-m)) x

/-- Definitional unfolding of `mirrorAvg` in terms of `weightedAvg`. -/
theorem mirrorAvg_def (γ : ℕ → ℝ) (m : ℝ) (N : ℕ) (x : ℕ → E) :
    mirrorAvg γ m N x = weightedAvg (Finset.Icc 1 N) (fun k ↦ (γ k) ^ (-m)) x := rfl

/-- Explicit normalized-sum representation of `mirrorAvg`. -/
theorem mirrorAvg_eq_smul_sum (γ : ℕ → ℝ) (m : ℝ) (N : ℕ) (x : ℕ → E) :
    mirrorAvg γ m N x =
      (∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m))⁻¹ •
        ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) • x k := by
  rw [mirrorAvg_def, weightedAvg_def]

/-- Convex sets contain `mirrorAvg γ m N x` whenever `1 ≤ N` and `γ` is positive on `Icc 1 N`. -/
theorem mirrorAvg_mem {Q : Set E} {γ : ℕ → ℝ} {m : ℝ} {N : ℕ} {x : ℕ → E}
    (hQ : Convex ℝ Q) (hN : 1 ≤ N) (hγ : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    (hx : ∀ k ∈ Finset.Icc 1 N, x k ∈ Q) :
    mirrorAvg γ m N x ∈ Q := by
  rw [mirrorAvg_def]
  exact weightedAvg_mem_of_pos hQ (Finset.nonempty_Icc.mpr hN)
    (fun k hk ↦ Real.rpow_pos_of_pos (hγ k hk) (-m)) hx

/-- At `m = 0`, `mirrorAvg γ 0 N x` reduces to the uniform arithmetic mean
`(N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, x k`. -/
@[simp, grind =]
theorem mirrorAvg_zero (γ : ℕ → ℝ) (N : ℕ) (x : ℕ → E) :
    mirrorAvg γ 0 N x = (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, x k := by
  rw [mirrorAvg_def, weightedAvg_rpow_zero]; simp [Nat.card_Icc]

/-- At `m = -1`, `mirrorAvg γ (-1) N x` weights each iterate directly by its step size `γ k`. -/
@[simp, grind =]
theorem mirrorAvg_neg_one (γ : ℕ → ℝ) (N : ℕ) (x : ℕ → E) :
    mirrorAvg γ (-1) N x = weightedAvg (Finset.Icc 1 N) γ x := by
  rw [mirrorAvg_def, weightedAvg_rpow_neg_one]

/-- Under `canonicalStepSize σ M_f` (`0 < σ`, `0 < M_f`), the constant prefactor cancels in
`mirrorAvg`, leaving pure power weights `k ↦ (√k) ^ m`. -/
theorem mirrorAvg_canonicalStepSize {σ M_f : ℝ} (hσ : 0 < σ) (hM : 0 < M_f)
    (m : ℝ) (N : ℕ) (x : ℕ → E) :
    mirrorAvg (canonicalStepSize σ M_f) m N x =
      weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ)) ^ m) x := by
  rw [mirrorAvg_def]
  exact weightedAvg_canonicalStepSize_rpow hσ hM (fun _ hk ↦ (Finset.mem_Icc.mp hk).1) m x

/-- Under `canonicalStepSize σ M_f` (`0 < σ`, `0 < M_f`) at `m = -1`, `mirrorAvg` weights each
iterate `x k` by `(√k)⁻¹`. -/
theorem mirrorAvg_canonicalStepSize_neg_one {σ M_f : ℝ} (hσ : 0 < σ) (hM : 0 < M_f)
    (N : ℕ) (x : ℕ → E) :
    mirrorAvg (canonicalStepSize σ M_f) (-1) N x =
      weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ))⁻¹) x := by
  rw [mirrorAvg_canonicalStepSize hσ hM (-1) N x]
  congr 1; ext k; exact Real.rpow_neg_one (Real.sqrt (k : ℝ))

end ErgodicAverage

section MirrorDescentTrajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relational predicate characterizing an `N`-iteration constrained mirror-descent trajectory
`x : ℕ → E` with subgradients `df : ℕ → StrongDual ℝ E` on `Q` for potential `ψ`, objective `f`,
and step sizes `γ`: for each `k ∈ Finset.Icc 1 N`, `x k ∈ Q`, `df k ∈ subdiffOn f Q (x k)`,
`x (k + 1) ∈ Q`, and `x (k + 1)` minimizes `Optimization.bregmanProxObj ψ (df k) (γ k)⁻¹ (x k)`
over `Q`. -/
def IsMirrorDescentRun (Q : Set E) (ψ f : E → ℝ) (γ : ℕ → ℝ)
    (df : ℕ → StrongDual ℝ E) (x : ℕ → E) (N : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 N,
    x k ∈ Q ∧ df k ∈ subdiffOn f Q (x k) ∧ x (k + 1) ∈ Q ∧
      IsMinOn (Optimization.bregmanProxObj ψ (df k) (γ k)⁻¹ (x k)) Q (x (k + 1))

/-- Definitional unfolding of `IsMirrorDescentRun`. -/
theorem isMirrorDescentRun_def (Q : Set E) (ψ f : E → ℝ) (γ : ℕ → ℝ)
    (df : ℕ → StrongDual ℝ E) (x : ℕ → E) (N : ℕ) :
    IsMirrorDescentRun Q ψ f γ df x N ↔
      ∀ k ∈ Finset.Icc 1 N,
        x k ∈ Q ∧ df k ∈ subdiffOn f Q (x k) ∧ x (k + 1) ∈ Q ∧
          IsMinOn (Optimization.bregmanProxObj ψ (df k) (γ k)⁻¹ (x k)) Q (x (k + 1)) :=
  Iff.rfl

/-- Prefix monotonicity of `IsMirrorDescentRun` in the iteration horizon `N`. -/
theorem IsMirrorDescentRun.mono {Q : Set E} {ψ f : E → ℝ} {γ : ℕ → ℝ}
    {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hrun : IsMirrorDescentRun Q ψ f γ df x N₂) :
    IsMirrorDescentRun Q ψ f γ df x N₁ :=
  fun k hk ↦ hrun k (Finset.Icc_subset_Icc_right hN hk)

/-- Constructive constrained mirror-descent iterate sequence starting at `x 1 = x1` (with
`x 0 = x1`), updating for `k ≥ 1` via `Optimization.bregmanProx` and `chooseSubgrad f Q M_f`. -/
noncomputable def mirrorDescentRun (Q : Set E) (ψ f : E → ℝ) (M_f : ℝ)
    (γ : ℕ → ℝ) (x1 : E) : ℕ → E
  | 0 => x1
  | 1 => x1
  | k + 2 =>
    let xk := mirrorDescentRun Q ψ f M_f γ x1 (k + 1)
    Optimization.bregmanProx Q ψ (chooseSubgrad f Q M_f xk) (γ (k + 1))⁻¹ xk

@[simp, grind =]
theorem mirrorDescentRun_zero (Q : Set E) (ψ f : E → ℝ) (M_f : ℝ) (γ : ℕ → ℝ) (x1 : E) :
    mirrorDescentRun Q ψ f M_f γ x1 0 = x1 := rfl

@[simp, grind =]
theorem mirrorDescentRun_one (Q : Set E) (ψ f : E → ℝ) (M_f : ℝ) (γ : ℕ → ℝ) (x1 : E) :
    mirrorDescentRun Q ψ f M_f γ x1 1 = x1 := rfl

@[simp, grind =]
theorem mirrorDescentRun_add_two (Q : Set E) (ψ f : E → ℝ) (M_f : ℝ)
    (γ : ℕ → ℝ) (x1 : E) (k : ℕ) :
    mirrorDescentRun Q ψ f M_f γ x1 (k + 2) =
      Optimization.bregmanProx Q ψ
        (chooseSubgrad f Q M_f (mirrorDescentRun Q ψ f M_f γ x1 (k + 1)))
        (γ (k + 1))⁻¹ (mirrorDescentRun Q ψ f M_f γ x1 (k + 1)) := rfl

/-- One-step recursion equation for `mirrorDescentRun` at any `1 ≤ k`. -/
theorem mirrorDescentRun_succ (Q : Set E) (ψ f : E → ℝ) (M_f : ℝ)
    (γ : ℕ → ℝ) (x1 : E) {k : ℕ} (hk : 1 ≤ k) :
    mirrorDescentRun Q ψ f M_f γ x1 (k + 1) =
      Optimization.bregmanProx Q ψ
        (chooseSubgrad f Q M_f (mirrorDescentRun Q ψ f M_f γ x1 k))
        (γ k)⁻¹ (mirrorDescentRun Q ψ f M_f γ x1 k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Feasibility of all iterates of `mirrorDescentRun` on a compact set `Q` with continuous `ψ` and
`x1 ∈ Q`. -/
theorem mirrorDescentRun_mem {Q : Set E} {ψ : E → ℝ} (f : E → ℝ) (M_f : ℝ) (γ : ℕ → ℝ)
    {x1 : E} (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q) (hx1 : x1 ∈ Q) :
    ∀ k : ℕ, mirrorDescentRun Q ψ f M_f γ x1 k ∈ Q
  | 0 => hx1
  | 1 => hx1
  | _ + 2 => Optimization.bregmanProx_mem _ _ _ hQ_comp ⟨x1, hx1⟩ hψ_cont

/-- On a compact convex set `Q` with continuous `ψ`, `x1 ∈ Q`, and convex `M_f`-Lipschitz `f`
(`0 ≤ M_f`), `mirrorDescentRun Q ψ f M_f γ x1` satisfies `IsMirrorDescentRun` with subgradients
`k ↦ chooseSubgrad f Q M_f (mirrorDescentRun Q ψ f M_f γ x1 k)` of dual norm at most `M_f`. -/
theorem mirrorDescentRun_isMirrorDescentRun {Q : Set E} {ψ f : E → ℝ} {M_f : ℝ}
    (γ : ℕ → ℝ) {x1 : E} (N : ℕ) (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q)
    (hf : ConvexOn ℝ Q f) (hM : 0 ≤ M_f)
    (hlip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ M_f * ‖u - v‖) (hx1 : x1 ∈ Q) :
    IsMirrorDescentRun Q ψ f γ
        (fun k ↦ chooseSubgrad f Q M_f (mirrorDescentRun Q ψ f M_f γ x1 k))
        (mirrorDescentRun Q ψ f M_f γ x1) N ∧
      ∀ k : ℕ, ‖chooseSubgrad f Q M_f (mirrorDescentRun Q ψ f M_f γ x1 k)‖ ≤ M_f := by
  set x : ℕ → E := mirrorDescentRun Q ψ f M_f γ x1
  have hx_mem : ∀ k : ℕ, x k ∈ Q := mirrorDescentRun_mem f M_f γ hQ_comp hψ_cont hx1
  refine ⟨fun k hk ↦ ?_, fun k ↦ norm_chooseSubgrad_le f Q hM (x k)⟩
  have hsucc : x (k + 1) =
      Optimization.bregmanProx Q ψ (chooseSubgrad f Q M_f (x k)) (γ k)⁻¹ (x k) :=
    mirrorDescentRun_succ Q ψ f M_f γ x1 (Finset.mem_Icc.mp hk).1
  refine ⟨hx_mem k, chooseSubgrad_mem_subdiffOn hf hM hlip (hx_mem k), hx_mem (k + 1), ?_⟩
  rw [hsucc]
  exact Optimization.isMinOn_bregmanProx _ _ _ hQ_comp ⟨x1, hx1⟩ hψ_cont

end MirrorDescentTrajectory

end AlgorithmAndAveraging

/-! ### General `m ≥ -1` Mirror-Descent Inequality and Optimal Step-Size Corollaries -/

section MainConvergenceBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bregmanDivergence_nonneg_of_strongConvexOn {Q : Set E} {ψ : E → ℝ} {σ : ℝ}
    {u v : E} (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ) (hu : u ∈ Q) (hv : v ∈ Q)
    (hdiff : DifferentiableAt ℝ ψ v) :
    0 ≤ bregmanDivergence ψ u v :=
  (by positivity : 0 ≤ (σ / 2) * ‖v - u‖ ^ 2).trans
    (bregmanDivergence_ge_half_sigma_norm_sq hψ hu hv hdiff)

/-- **General constrained mirror-descent inequality for power-weighted ergodic averages**:
given `1 ≤ N`, `0 < σ`, `-1 ≤ m`, a `σ`-strongly convex prox-function `ψ` differentiable at every
point of `Q`, a convex objective `f` on `Q`, a valid trajectory `IsMirrorDescentRun Q ψ f γ df x N`
with positive non-increasing step sizes `γ` on `Finset.Icc 1 N`, and a constrained minimizer
`xStar ∈ Q` satisfying `∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1)`,
the ergodic average `mirrorAvg γ m N x` lies in `Q` and satisfies
`0 ≤ f (mirrorAvg γ m N x) - f xStar ≤ (∑ k ∈ Icc 1 N, (γ k) ^ (-m))⁻¹ *
  (bregmanDivergence ψ xStar (x 1) / (γ N) ^ (m + 1) +
    (2 * σ)⁻¹ * ∑ k ∈ Icc 1 N, ‖df k‖ ^ 2 / (γ k) ^ (m - 1))`. -/
theorem theo_main_ineq_mirror_desc {Q : Set E} {ψ f : E → ℝ} {σ m : ℝ} {N : ℕ}
    {γ : ℕ → ℝ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hm : -1 ≤ m)
    (hψ : StrongConvexOn Q σ ψ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : ConvexOn ℝ Q f) (hrun : IsMirrorDescentRun Q ψ f γ df x N)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    (hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ → γ k₂ ≤ γ k₁)
    (hxStar : xStar ∈ Q) (hxStar_min : IsMinOn f Q xStar)
    (hcond : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1)) :
    mirrorAvg γ m N x ∈ Q ∧
      0 ≤ f (mirrorAvg γ m N x) - f xStar ∧
      f (mirrorAvg γ m N x) - f xStar ≤
        (∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m))⁻¹ *
          (bregmanDivergence ψ xStar (x 1) / (γ N) ^ (m + 1) +
            (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ‖df k‖ ^ 2 / (γ k) ^ (m - 1)) := by
  set s : Finset ℕ := Finset.Icc 1 N
  have hs_ne : s.Nonempty := Finset.nonempty_Icc.mpr hN
  have hx_mem : ∀ k ∈ s, x k ∈ Q := fun k hk ↦ (hrun k hk).1
  have hw_pos : ∀ k ∈ s, 0 < (γ k) ^ (-m) :=
    fun k hk ↦ Real.rpow_pos_of_pos (hγ_pos k hk) (-m)
  have havg_mem : mirrorAvg γ m N x ∈ Q := mirrorAvg_mem hf.1 hN hγ_pos hx_mem
  refine ⟨havg_mem, sub_nonneg.mpr (hxStar_min havg_mem), ?_⟩
  set V : ℕ → ℝ := fun k ↦ bregmanDivergence ψ xStar (x k)
  have hstep : ∀ k ∈ s,
      (γ k) ^ (-m) * (f (x k) - f xStar) ≤
        (γ k) ^ (-(m + 1)) * (V k - V (k + 1)) +
          (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ (m - 1)) := fun k hk ↦ by
    obtain ⟨hxk, hdfk, hxk1, hmink⟩ := hrun k hk
    have hγk : 0 < γ k := hγ_pos k hk
    have hone := mirror_step_subgrad_le hψ hσ hγk hxk1 hxk hxStar hmink
      (hψ_diff _ hxk1) (hψ_diff _ hxk) hdfk
    have hmul := mul_le_mul_of_nonneg_left hone (hw_pos k hk).le
    have h1 : (γ k) ^ (-m) * ((V k - V (k + 1)) / γ k) =
        (γ k) ^ (-(m + 1)) * (V k - V (k + 1)) := by
      rw [div_eq_inv_mul, ← mul_assoc, ← Real.rpow_neg_one (γ k), ← Real.rpow_add hγk]; ring_nf
    have h2 : (γ k) ^ (-m) * (γ k * ‖df k‖ ^ 2 / (2 * σ)) =
        (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ (m - 1)) := by
      have hexp : (γ k) ^ (-m) * γ k = ((γ k) ^ (m - 1))⁻¹ := by
        calc
          (γ k) ^ (-m) * γ k = (γ k) ^ (-m) * (γ k) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (γ k) ^ (-(m - 1)) := by rw [← Real.rpow_add hγk]; ring_nf
          _ = ((γ k) ^ (m - 1))⁻¹ := Real.rpow_neg hγk.le (m - 1)
      calc
        (γ k) ^ (-m) * (γ k * ‖df k‖ ^ 2 / (2 * σ))
            = ((γ k) ^ (-m) * γ k) * ‖df k‖ ^ 2 / (2 * σ) := by ring
        _ = ((γ k) ^ (m - 1))⁻¹ * ‖df k‖ ^ 2 / (2 * σ) := by rw [hexp]
        _ = (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ (m - 1)) := by rw [div_eq_mul_inv]; ring
    linarith
  have hjensen : (∑ k ∈ s, (γ k) ^ (-m)) * (f (mirrorAvg γ m N x) - f xStar) ≤
      ∑ k ∈ s, (γ k) ^ (-m) * (f (x k) - f xStar) := by
    rw [mirrorAvg_def]; exact convexOn_weightedAvg_le_of_pos hf hs_ne hw_pos hx_mem xStar
  have hsum_step : ∑ k ∈ s, (γ k) ^ (-m) * (f (x k) - f xStar) ≤
      (∑ k ∈ s, (γ k) ^ (-(m + 1)) * (V k - V (k + 1))) +
        (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ (m - 1) := by
    refine (Finset.sum_le_sum hstep).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hN_mem : N ∈ s := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hxN1 : x (N + 1) ∈ Q := (hrun N hN_mem).2.2.1
  have hVN1_nonneg : 0 ≤ V (N + 1) :=
    bregmanDivergence_nonneg_of_strongConvexOn hψ hσ hxStar hxN1 (hψ_diff _ hxN1)
  have htel := weighted_bregman_telescope_le hN hγ_pos hγ_anti hm hVN1_nonneg
    (fun k hk ↦ hcond (x k) (hx_mem k hk))
  rw [Real.rpow_neg (hγ_pos N hN_mem).le, ← div_eq_inv_mul] at htel
  have hsum_pos : 0 < ∑ k ∈ s, (γ k) ^ (-m) := Finset.sum_pos hw_pos hs_ne
  exact (le_inv_mul_iff₀ hsum_pos).mpr (hjensen.trans (hsum_step.trans (by linarith)))

/-- Constructive Lipschitz version of `theo_main_ineq_mirror_desc` on a compact convex set `Q`:
for convex `M_f`-Lipschitz `f` (`0 ≤ M_f`), `mirrorDescentRun Q ψ f M_f γ x1` is a valid
mirror-descent run and satisfies the general `m ≥ -1` suboptimality bound with `‖df k‖ ≤ M_f`. -/
theorem theo_main_ineq_mirror_desc_lipschitz {Q : Set E} {ψ f : E → ℝ} {σ M_f m : ℝ} {N : ℕ}
    {γ : ℕ → ℝ} {x1 xStar : E} (hQ_comp : IsCompact Q)
    (hN : 1 ≤ N) (hσ : 0 < σ) (hM : 0 ≤ M_f) (hm : -1 ≤ m)
    (hψ : StrongConvexOn Q σ ψ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : ConvexOn ℝ Q f) (hlip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ M_f * ‖u - v‖)
    (hx1 : x1 ∈ Q) (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    (hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ → γ k₂ ≤ γ k₁)
    (hxStar : xStar ∈ Q) (hxStar_min : IsMinOn f Q xStar)
    (hcond : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar x1) :
    let x := mirrorDescentRun Q ψ f M_f γ x1
    IsMirrorDescentRun Q ψ f γ (fun k ↦ chooseSubgrad f Q M_f (x k)) x N ∧
      mirrorAvg γ m N x ∈ Q ∧
      0 ≤ f (mirrorAvg γ m N x) - f xStar ∧
      f (mirrorAvg γ m N x) - f xStar ≤
        (∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m))⁻¹ *
          (bregmanDivergence ψ xStar x1 / (γ N) ^ (m + 1) +
            (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, M_f ^ 2 / (γ k) ^ (m - 1)) := by
  intro x
  have hψ_cont : ContinuousOn ψ Q := fun z hz ↦ (hψ_diff z hz).continuousAt.continuousWithinAt
  obtain ⟨hrun, hnorm⟩ := mirrorDescentRun_isMirrorDescentRun γ N hQ_comp hψ_cont hf hM hlip hx1
  obtain ⟨havg_mem, hlow, hupp⟩ := theo_main_ineq_mirror_desc hN hσ hm hψ hψ_diff hf hrun
    hγ_pos hγ_anti hxStar hxStar_min (by simpa [x] using hcond)
  refine ⟨hrun, havg_mem, hlow, hupp.trans ?_⟩
  have hw_nonneg : 0 ≤ (∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m))⁻¹ :=
    inv_nonneg.mpr <| Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (hγ_pos k hk).le (-m)
  refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
  simp only [mirrorDescentRun_one]
  refine add_le_add le_rfl <| mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
    (by positivity)
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hnorm k) 2)
    (Real.rpow_nonneg (hγ_pos k hk).le (m - 1))

private lemma canonical_m_neg_one_ratio_le {σ M_f θ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hM : 0 < M_f) (hθ : 0 ≤ θ) :
    (∑ k ∈ Finset.Icc 1 N, canonicalStepSize σ M_f k)⁻¹ * (θ + 1 + Real.log (N : ℝ)) ≤
      M_f * (θ + 1 + Real.log (N : ℝ)) / Real.sqrt σ * (Real.sqrt (N : ℝ))⁻¹ := by
  set s : Finset ℕ := Finset.Icc 1 N
  have hsum_eq : ∑ k ∈ s, canonicalStepSize σ M_f k =
      (Real.sqrt 2 * Real.sqrt σ / M_f) * ∑ k ∈ s, (Real.sqrt (k : ℝ))⁻¹ := by
    calc
      ∑ k ∈ s, canonicalStepSize σ M_f k =
          ∑ k ∈ s, (Real.sqrt (2 * σ) / M_f) * (Real.sqrt (k : ℝ))⁻¹ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [canonicalStepSize_def]; ring
      _ = (Real.sqrt 2 * Real.sqrt σ / M_f) * ∑ k ∈ s, (Real.sqrt (k : ℝ))⁻¹ := by
        rw [← Finset.mul_sum, Real.sqrt_mul zero_le_two σ]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtσ_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hden_lb : (Real.sqrt σ / M_f) * Real.sqrt (N : ℝ) ≤
      ∑ k ∈ s, canonicalStepSize σ M_f k := by
    rw [hsum_eq]
    calc
      (Real.sqrt σ / M_f) * Real.sqrt (N : ℝ)
          ≤ (Real.sqrt σ / M_f) * (2 * Real.sqrt 2 * (Real.sqrt ((N : ℝ) + 1) - 1)) :=
        mul_le_mul_of_nonneg_left (sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one hN) (by positivity)
      _ = (Real.sqrt 2 * Real.sqrt σ / M_f) * (2 * Real.sqrt ((N : ℝ) + 1) - 2) := by ring
      _ ≤ (Real.sqrt 2 * Real.sqrt σ / M_f) * ∑ k ∈ s, (Real.sqrt (k : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt hN) (by positivity)
  have hden_pos : 0 < (Real.sqrt σ / M_f) * Real.sqrt (N : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  calc
    (∑ k ∈ s, canonicalStepSize σ M_f k)⁻¹ * (θ + 1 + Real.log (N : ℝ))
        ≤ ((Real.sqrt σ / M_f) * Real.sqrt (N : ℝ))⁻¹ * (θ + 1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos hden_lb) (by linarith)
    _ = M_f * (θ + 1 + Real.log (N : ℝ)) / Real.sqrt σ * (Real.sqrt (N : ℝ))⁻¹ := by
      have hM_ne : M_f ≠ 0 := hM.ne'
      have hσs_ne : Real.sqrt σ ≠ 0 := hsqrtσ_pos.ne'
      have hNs_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrtN_pos.ne'
      field_simp

private lemma canonical_sq_subgrad_le_inv {σ M_f r : ℝ} {k : ℕ}
    (hσ : 0 < σ) (hM : 0 < M_f) (hk : 1 ≤ k) (hr_nn : 0 ≤ r) (hr : r ≤ M_f) :
    (2 * σ)⁻¹ * (r ^ 2 * (canonicalStepSize σ M_f k) ^ 2) ≤ ((k : ℝ))⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_sq : r ^ 2 ≤ M_f ^ 2 := pow_le_pow_left₀ hr_nn hr 2
  calc
    (2 * σ)⁻¹ * (r ^ 2 * (canonicalStepSize σ M_f k) ^ 2)
        ≤ (2 * σ)⁻¹ * (M_f ^ 2 * (canonicalStepSize σ M_f k) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_sq (sq_nonneg _)) (by positivity)
    _ = ((k : ℝ))⁻¹ := by
      rw [canonicalStepSize_def, div_pow, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * σ), Real.sq_sqrt hk_pos.le]
      have hM_ne : M_f ≠ 0 := hM.ne'
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp

/-- **Sub-optimal `O(log N / √N)` convergence rate at `m = -1`** under `canonicalStepSize σ M_f`
without requiring the intermediate Bregman maximum condition on `x 1`: the step-weighted average
`xtilde = mirrorAvg (canonicalStepSize σ M_f) (-1) N x` reduces to `(√k)⁻¹` weights and satisfies
`f xtilde - f xStar ≤ M_f * (θ + 1 + Real.log N) / √σ * (√N)⁻¹`. -/
theorem corollary_mirror_m_minus1_unconditional {Q : Set E} {ψ f : E → ℝ} {σ M_f θ : ℝ}
    {N : ℕ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hM : 0 < M_f)
    (hψ : StrongConvexOn Q σ ψ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : ConvexOn ℝ Q f)
    (hrun : IsMirrorDescentRun Q ψ f (canonicalStepSize σ M_f) df x N)
    (hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f)
    (hxStar : xStar ∈ Q) (hxStar_min : IsMinOn f Q xStar)
    (hθ : bregmanDivergence ψ xStar (x 1) ≤ θ) :
    let γ := canonicalStepSize σ M_f
    let xtilde := mirrorAvg γ (-1) N x
    xtilde ∈ Q ∧
      xtilde = weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ))⁻¹) x ∧
      0 ≤ f xtilde - f xStar ∧
      f xtilde - f xStar ≤
        M_f * (θ + 1 + Real.log (N : ℝ)) / Real.sqrt σ * (Real.sqrt (N : ℝ))⁻¹ := by
  intro γ xtilde
  set s : Finset ℕ := Finset.Icc 1 N
  have hs_ne : s.Nonempty := Finset.nonempty_Icc.mpr hN
  have hγ_pos : ∀ k ∈ s, 0 < γ k :=
    fun k hk ↦ canonicalStepSize_pos hσ hM (Finset.mem_Icc.mp hk).1
  have hx_mem : ∀ k ∈ s, x k ∈ Q := fun k hk ↦ (hrun k hk).1
  have hxtilde_mem : xtilde ∈ Q := mirrorAvg_mem hf.1 hN hγ_pos hx_mem
  refine ⟨hxtilde_mem, mirrorAvg_canonicalStepSize_neg_one hσ hM N x,
    sub_nonneg.mpr (hxStar_min hxtilde_mem), ?_⟩
  set V : ℕ → ℝ := fun k ↦ bregmanDivergence ψ xStar (x k)
  have hjensen : (∑ k ∈ s, γ k) * (f xtilde - f xStar) ≤ ∑ k ∈ s, γ k * (f (x k) - f xStar) := by
    have heq : xtilde = weightedAvg s γ x := mirrorAvg_neg_one γ N x
    rw [heq]; exact convexOn_weightedAvg_le_of_pos hf hs_ne hγ_pos hx_mem xStar
  have hstep : ∀ k ∈ s,
      γ k * (f (x k) - f xStar) ≤ (V k - V (k + 1)) + ((k : ℝ))⁻¹ := fun k hk ↦ by
    obtain ⟨hxk, hdfk, hxk1, hmink⟩ := hrun k hk
    have hγk : 0 < γ k := hγ_pos k hk
    have hone := mirror_step_subgrad_le hψ hσ hγk hxk1 hxk hxStar hmink
      (hψ_diff _ hxk1) (hψ_diff _ hxk) hdfk
    have hmul := mul_le_mul_of_nonneg_left hone hγk.le
    have h1 : γ k * ((V k - V (k + 1)) / γ k) = V k - V (k + 1) := mul_div_cancel₀ _ hγk.ne'
    have h2 : γ k * (γ k * ‖df k‖ ^ 2 / (2 * σ)) ≤ ((k : ℝ))⁻¹ := by
      rw [show γ k * (γ k * ‖df k‖ ^ 2 / (2 * σ)) =
        (2 * σ)⁻¹ * (‖df k‖ ^ 2 * (γ k) ^ 2) by ring]
      exact canonical_sq_subgrad_le_inv hσ hM (Finset.mem_Icc.mp hk).1 (norm_nonneg _)
        (hdf_bound k hk)
    linarith
  have hN_mem : N ∈ s := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hVN1 : 0 ≤ V (N + 1) :=
    bregmanDivergence_nonneg_of_strongConvexOn hψ hσ hxStar (hrun N hN_mem).2.2.1
      (hψ_diff _ (hrun N hN_mem).2.2.1)
  have h1_mem : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hθ_nonneg : 0 ≤ θ :=
    (bregmanDivergence_nonneg_of_strongConvexOn hψ hσ hxStar (hx_mem 1 h1_mem)
      (hψ_diff _ (hx_mem 1 h1_mem))).trans hθ
  have hnum : (∑ k ∈ s, γ k) * (f xtilde - f xStar) ≤ θ + 1 + Real.log (N : ℝ) := by
    have hsum1 : ∑ k ∈ s, γ k * (f (x k) - f xStar) ≤
        (∑ k ∈ s, (V k - V (k + 1))) + ∑ k ∈ s, ((k : ℝ))⁻¹ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hstep
    linarith [sum_Icc_sub_succ hN V, sum_inv_le_one_add_log hN]
  exact ((le_inv_mul_iff₀ (Finset.sum_pos hγ_pos hs_ne)).mpr hnum).trans
    (canonical_m_neg_one_ratio_le hN hσ hM hθ_nonneg)

private lemma theo_main_ineq_canonicalStepSize {Q : Set E} {ψ f : E → ℝ} {σ M_f m : ℝ}
    {N : ℕ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hM : 0 < M_f) (hm : -1 ≤ m)
    (hψ : StrongConvexOn Q σ ψ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : ConvexOn ℝ Q f)
    (hrun : IsMirrorDescentRun Q ψ f (canonicalStepSize σ M_f) df x N)
    (hxStar : xStar ∈ Q) (hxStar_min : IsMinOn f Q xStar)
    (hcond : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1)) :
    (∀ k ∈ Finset.Icc 1 N, 0 < canonicalStepSize σ M_f k) ∧
      mirrorAvg (canonicalStepSize σ M_f) m N x ∈ Q ∧
      0 ≤ f (mirrorAvg (canonicalStepSize σ M_f) m N x) - f xStar ∧
      f (mirrorAvg (canonicalStepSize σ M_f) m N x) - f xStar ≤
        (∑ k ∈ Finset.Icc 1 N, (canonicalStepSize σ M_f k) ^ (-m))⁻¹ *
          (bregmanDivergence ψ xStar (x 1) / (canonicalStepSize σ M_f N) ^ (m + 1) +
            (2 * σ)⁻¹ *
              ∑ k ∈ Finset.Icc 1 N, ‖df k‖ ^ 2 / (canonicalStepSize σ M_f k) ^ (m - 1)) := by
  have hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < canonicalStepSize σ M_f k :=
    fun _ hk ↦ canonicalStepSize_pos hσ hM (Finset.mem_Icc.mp hk).1
  have hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ →
      canonicalStepSize σ M_f k₂ ≤ canonicalStepSize σ M_f k₁ :=
    fun _ hk₁ _ _ hle ↦ canonicalStepSize_anti σ hM (Finset.mem_Icc.mp hk₁).1 hle
  exact ⟨hγ_pos, theo_main_ineq_mirror_desc hN hσ hm hψ hψ_diff hf hrun hγ_pos hγ_anti
    hxStar hxStar_min hcond⟩

/-- **Sub-optimal `O(log N / √N)` convergence rate at `m = -1`** (derived as the `m = -1`
specialization of `theo_main_ineq_mirror_desc` under the constrained mirror-descent assumptions). -/
theorem corollary_mirror_m_minus1 {Q : Set E} {ψ f : E → ℝ} {σ M_f θ : ℝ}
    {N : ℕ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hM : 0 < M_f)
    (hψ : StrongConvexOn Q σ ψ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : ConvexOn ℝ Q f)
    (hrun : IsMirrorDescentRun Q ψ f (canonicalStepSize σ M_f) df x N)
    (hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f)
    (hxStar : xStar ∈ Q) (hxStar_min : IsMinOn f Q xStar)
    (hcond : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ : bregmanDivergence ψ xStar (x 1) ≤ θ) :
    let γ := canonicalStepSize σ M_f
    let xtilde := mirrorAvg γ (-1) N x
    xtilde ∈ Q ∧
      xtilde = weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ))⁻¹) x ∧
      0 ≤ f xtilde - f xStar ∧
      f xtilde - f xStar ≤
        M_f * (θ + 1 + Real.log (N : ℝ)) / Real.sqrt σ * (Real.sqrt (N : ℝ))⁻¹ := by
  intro γ xtilde
  obtain ⟨hγ_pos, hx_mem, hlow, hmain⟩ :=
    theo_main_ineq_canonicalStepSize hN hσ hM le_rfl hψ hψ_diff hf hrun hxStar hxStar_min hcond
  refine ⟨hx_mem, mirrorAvg_canonicalStepSize_neg_one hσ hM N x, hlow, hmain.trans ?_⟩
  set s : Finset ℕ := Finset.Icc 1 N
  have h1_mem : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hθ_nonneg : 0 ≤ θ :=
    (bregmanDivergence_nonneg_of_strongConvexOn hψ hσ hxStar (hrun 1 h1_mem).1
      (hψ_diff _ (hrun 1 h1_mem).1)).trans hθ
  have hterm1 : bregmanDivergence ψ xStar (x 1) / (γ N) ^ ((-1 : ℝ) + 1) ≤ θ := by
    simpa using hθ
  have hterm2 : (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ ((-1 : ℝ) - 1) ≤
      1 + Real.log (N : ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_inv_le_one_add_log hN)
    rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by ring, Real.rpow_neg (hγ_pos k hk).le,
      Real.rpow_two, div_inv_eq_mul]
    exact canonical_sq_subgrad_le_inv hσ hM (Finset.mem_Icc.mp hk).1 (norm_nonneg _)
      (hdf_bound k hk)
  have hsum_eq : ∑ k ∈ s, (γ k) ^ (-(-1 : ℝ)) = ∑ k ∈ s, γ k := by simp
  have hsum_pos : 0 < ∑ k ∈ s, γ k := Finset.sum_pos hγ_pos (Finset.nonempty_Icc.mpr hN)
  rw [hsum_eq]
  exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hsum_pos.le)).trans
    (canonical_m_neg_one_ratio_le hN hσ hM hθ_nonneg)

/-- **Optimal `O(1 / √N)` convergence rate at `m = 0`** under `canonicalStepSize σ M_f`:
the uniform average `xbar = mirrorAvg (canonicalStepSize σ M_f) 0 N x = (N : ℝ)⁻¹ • ∑ x k`
satisfies `f xbar - f xStar ≤ M_f * (2 + θ) / √(2 * σ) * (√N)⁻¹`. -/
theorem corollary_mirror_m_0 {Q : Set E} {ψ f : E → ℝ} {σ M_f θ : ℝ}
    {N : ℕ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hM : 0 < M_f)
    (hψ : StrongConvexOn Q σ ψ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : ConvexOn ℝ Q f)
    (hrun : IsMirrorDescentRun Q ψ f (canonicalStepSize σ M_f) df x N)
    (hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f)
    (hxStar : xStar ∈ Q) (hxStar_min : IsMinOn f Q xStar)
    (hcond : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ : bregmanDivergence ψ xStar (x 1) ≤ θ) :
    let γ := canonicalStepSize σ M_f
    let xbar := mirrorAvg γ 0 N x
    xbar ∈ Q ∧
      xbar = (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, x k ∧
      0 ≤ f xbar - f xStar ∧
      f xbar - f xStar ≤
        M_f * (2 + θ) / Real.sqrt (2 * σ) * (Real.sqrt (N : ℝ))⁻¹ := by
  intro γ xbar
  obtain ⟨hγ_pos, hx_mem, hlow, hmain⟩ :=
    theo_main_ineq_canonicalStepSize hN hσ hM (by norm_num : (-1 : ℝ) ≤ 0) hψ hψ_diff hf hrun
      hxStar hxStar_min hcond
  refine ⟨hx_mem, mirrorAvg_zero γ N x, hlow, hmain.trans ?_⟩
  set s : Finset ℕ := Finset.Icc 1 N
  have hsum_one : ∑ k ∈ s, (γ k) ^ (-(0 : ℝ)) = (N : ℝ) := by simp [s, Nat.card_Icc]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have h2σ_pos : 0 < 2 * σ := by positivity
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
  have hN_mem : N ∈ s := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hterm1 : bregmanDivergence ψ xStar (x 1) / (γ N) ^ ((0 : ℝ) + 1) ≤
      θ * (M_f * Real.sqrt (N : ℝ) / Real.sqrt (2 * σ)) := by
    rw [zero_add, Real.rpow_one]
    refine (div_le_div_of_nonneg_right hθ (hγ_pos N hN_mem).le).trans_eq ?_
    rw [canonicalStepSize_def, div_div_eq_mul_div, mul_div_assoc]
  have hterm2 : (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ ((0 : ℝ) - 1) ≤
      (M_f / Real.sqrt (2 * σ)) * (2 * Real.sqrt (N : ℝ)) := by
    have hk_le : ∀ k ∈ s,
        (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ ((0 : ℝ) - 1)) ≤
          (M_f / Real.sqrt (2 * σ)) * (Real.sqrt (k : ℝ))⁻¹ := fun k hk ↦ by
      have hdf_sq : ‖df k‖ ^ 2 ≤ M_f ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdf_bound k hk) 2
      rw [zero_sub, Real.rpow_neg_one, div_inv_eq_mul]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdf_sq (hγ_pos k hk).le) (by positivity)).trans_eq ?_
      rw [canonicalStepSize_def]
      have hM_ne : M_f ≠ 0 := hM.ne'
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hs_ne' : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
      field_simp
      rw [Real.sq_sqrt h2σ_pos.le]
    calc
      (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ ((0 : ℝ) - 1)
          = ∑ k ∈ s, (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ ((0 : ℝ) - 1)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ s, (M_f / Real.sqrt (2 * σ)) * (Real.sqrt (k : ℝ))⁻¹ := Finset.sum_le_sum hk_le
      _ = (M_f / Real.sqrt (2 * σ)) * ∑ k ∈ s, (Real.sqrt (k : ℝ))⁻¹ :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (M_f / Real.sqrt (2 * σ)) * (2 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_mul_sqrt hN) (by positivity)
  rw [hsum_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
    (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrtN_pos.ne'
  have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
  field_simp
  rw [Real.sq_sqrt hN_pos.le]; ring

/-- **Optimal `O(1 / √N)` convergence rate for all `1 ≤ m`** under `canonicalStepSize σ M_f`:
the power-weighted ergodic average `xhat = mirrorAvg (canonicalStepSize σ M_f) m N x` assigns
larger weights `(√k) ^ m` to more recent iterates and satisfies
`f xhat - f xStar ≤ M_f * (m + 2) * (1 + θ) / (2 * √(2 * σ)) * (√N)⁻¹`. -/
theorem corollary_mirror_m_all {Q : Set E} {ψ f : E → ℝ} {σ M_f m θ : ℝ}
    {N : ℕ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hM : 0 < M_f) (hm : 1 ≤ m)
    (hψ : StrongConvexOn Q σ ψ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : ConvexOn ℝ Q f)
    (hrun : IsMirrorDescentRun Q ψ f (canonicalStepSize σ M_f) df x N)
    (hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f)
    (hxStar : xStar ∈ Q) (hxStar_min : IsMinOn f Q xStar)
    (hcond : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ : bregmanDivergence ψ xStar (x 1) ≤ θ) :
    let γ := canonicalStepSize σ M_f
    let xhat := mirrorAvg γ m N x
    xhat ∈ Q ∧
      xhat = weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ)) ^ m) x ∧
      0 ≤ f xhat - f xStar ∧
      f xhat - f xStar ≤
        M_f * (m + 2) * (1 + θ) / (2 * Real.sqrt (2 * σ)) * (Real.sqrt (N : ℝ))⁻¹ := by
  intro γ xhat
  obtain ⟨hγ_pos, hx_mem, hlow, hmain⟩ :=
    theo_main_ineq_canonicalStepSize hN hσ hM (by linarith : -1 ≤ m) hψ hψ_diff hf hrun
      hxStar hxStar_min hcond
  refine ⟨hx_mem, mirrorAvg_canonicalStepSize hσ hM m N x, hlow, hmain.trans ?_⟩
  set s : Finset ℕ := Finset.Icc 1 N
  set c : ℝ := M_f / Real.sqrt (2 * σ)
  have h2σ_pos : 0 < 2 * σ := by positivity
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
  have hc_pos : 0 < c := div_pos hM hsqrt2σ_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have h1_mem : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hθ_nonneg : 0 ≤ θ :=
    (bregmanDivergence_nonneg_of_strongConvexOn hψ hσ hxStar (hrun 1 h1_mem).1
      (hψ_diff _ (hrun 1 h1_mem).1)).trans hθ
  have hden_eq : ∑ k ∈ s, (γ k) ^ (-m) = c ^ m * ∑ k ∈ s, (Real.sqrt (k : ℝ)) ^ m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦
      canonicalStepSize_rpow_neg hσ hM.le (Finset.mem_Icc.mp hk).1 m
  have hm_pos : 0 < m := by linarith
  have hm2_pos : 0 < m + 2 := by linarith
  have hden_lb : c ^ m * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) ≤
      ∑ k ∈ s, (γ k) ^ (-m) := by
    rw [hden_eq]
    exact mul_le_mul_of_nonneg_left (two_mul_sqrt_rpow_div_le_sum_sqrt_rpow hN hm_pos)
      (Real.rpow_nonneg hc_pos.le m)
  have hden_lb_pos : 0 < c ^ m * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) := by
    have h1 : 0 < c ^ m := Real.rpow_pos_of_pos hc_pos m
    have h2 : 0 < (Real.sqrt (N : ℝ)) ^ (m + 2) := Real.rpow_pos_of_pos hsqrtN_pos (m + 2)
    positivity
  have hsum_pos : 0 < ∑ k ∈ s, (γ k) ^ (-m) := hden_lb_pos.trans_le hden_lb
  have hN_mem : N ∈ s := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hterm1 : bregmanDivergence ψ xStar (x 1) / (γ N) ^ (m + 1) ≤
      θ * (c ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) := by
    have hrN : ((γ N) ^ (m + 1))⁻¹ = c ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) := by
      rw [← Real.rpow_neg (hγ_pos N hN_mem).le]
      exact canonicalStepSize_rpow_neg hσ hM.le hN (m + 1)
    rw [div_eq_mul_inv, hrN]
    exact mul_le_mul_of_nonneg_right hθ (by positivity)
  have hterm2 : (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ (m - 1) ≤
      c ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) := by
    have hc2 : (2 * σ)⁻¹ * M_f ^ 2 = c ^ (2 : ℝ) := by
      dsimp only [c]; rw [Real.rpow_two, div_pow, Real.sq_sqrt h2σ_pos.le]; ring
    have hk_le : ∀ k ∈ s,
        (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ (m - 1)) ≤
          c ^ (m + 1) * (Real.sqrt (k : ℝ)) ^ (m - 1) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hdf_sq : ‖df k‖ ^ 2 ≤ M_f ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdf_bound k hk) 2
      have hrk : ((γ k) ^ (m - 1))⁻¹ = c ^ (m - 1) * (Real.sqrt (k : ℝ)) ^ (m - 1) := by
        rw [← Real.rpow_neg (hγ_pos k hk).le]
        exact canonicalStepSize_rpow_neg hσ hM.le hk1 (m - 1)
      rw [div_eq_mul_inv, hrk]
      calc
        (2 * σ)⁻¹ * (‖df k‖ ^ 2 * (c ^ (m - 1) * (Real.sqrt (k : ℝ)) ^ (m - 1)))
            ≤ (2 * σ)⁻¹ * (M_f ^ 2 * (c ^ (m - 1) * (Real.sqrt (k : ℝ)) ^ (m - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdf_sq (by positivity))
            (by positivity)
        _ = (c ^ (2 : ℝ) * c ^ (m - 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1) := by
          rw [← mul_assoc, hc2, mul_assoc]
        _ = c ^ (m + 1) * (Real.sqrt (k : ℝ)) ^ (m - 1) := by
          rw [← Real.rpow_add hc_pos]; ring_nf
    calc
      (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ (m - 1)
          = ∑ k ∈ s, (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ (m - 1)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ s, c ^ (m + 1) * (Real.sqrt (k : ℝ)) ^ (m - 1) := Finset.sum_le_sum hk_le
      _ = c ^ (m + 1) * ∑ k ∈ s, (Real.sqrt (k : ℝ)) ^ (m - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ c ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_rpow_sub_one_le N hm) (by positivity)
  have hnum_nonneg : 0 ≤ (1 + θ) * (c ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) := by positivity
  calc
    (∑ k ∈ s, (γ k) ^ (-m))⁻¹ *
        (bregmanDivergence ψ xStar (x 1) / (γ N) ^ (m + 1) +
          (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ (m - 1))
        ≤ (∑ k ∈ s, (γ k) ^ (-m))⁻¹ *
            ((1 + θ) * (c ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hsum_pos.le)
    _ ≤ (c ^ m * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)))⁻¹ *
          ((1 + θ) * (c ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1))) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hden_lb_pos hden_lb) hnum_nonneg
    _ = M_f * (m + 2) * (1 + θ) / (2 * Real.sqrt (2 * σ)) * (Real.sqrt (N : ℝ))⁻¹ := by
      have hc_split : c ^ (m + 1) = c ^ m * c := by rw [Real.rpow_add hc_pos, Real.rpow_one]
      have hN_split : (Real.sqrt (N : ℝ)) ^ (m + 2) =
          (Real.sqrt (N : ℝ)) ^ (m + 1) * Real.sqrt (N : ℝ) := by
        rw [show m + 2 = (m + 1) + 1 by ring, Real.rpow_add hsqrtN_pos, Real.rpow_one]
      have hcm_ne : c ^ m ≠ 0 := (Real.rpow_pos_of_pos hc_pos m).ne'
      have hNm1_ne : (Real.sqrt (N : ℝ)) ^ (m + 1) ≠ 0 :=
        (Real.rpow_pos_of_pos hsqrtN_pos (m + 1)).ne'
      have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrtN_pos.ne'
      have hm2_ne : m + 2 ≠ 0 := hm2_pos.ne'
      have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
      rw [hc_split, hN_split]; dsimp only [c]; field_simp

/-- Constructive Lipschitz specialization of `corollary_mirror_m_all` on a compact convex set `Q`:
running `mirrorDescentRun Q ψ f M_f (canonicalStepSize σ M_f) x1` achieves the optimal
`O(1 / √N)` rate for every `1 ≤ m`. -/
theorem corollary_mirror_m_all_lipschitz {Q : Set E} {ψ f : E → ℝ} {σ M_f m θ : ℝ}
    {N : ℕ} {x1 xStar : E} (hQ_comp : IsCompact Q)
    (hN : 1 ≤ N) (hσ : 0 < σ) (hM : 0 < M_f) (hm : 1 ≤ m)
    (hψ : StrongConvexOn Q σ ψ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : ConvexOn ℝ Q f) (hlip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ M_f * ‖u - v‖)
    (hx1 : x1 ∈ Q) (hxStar : xStar ∈ Q) (hxStar_min : IsMinOn f Q xStar)
    (hcond : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar x1)
    (hθ : bregmanDivergence ψ xStar x1 ≤ θ) :
    let γ := canonicalStepSize σ M_f
    let x := mirrorDescentRun Q ψ f M_f γ x1
    let xhat := mirrorAvg γ m N x
    xhat ∈ Q ∧
      xhat = weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ)) ^ m) x ∧
      0 ≤ f xhat - f xStar ∧
      f xhat - f xStar ≤
        M_f * (m + 2) * (1 + θ) / (2 * Real.sqrt (2 * σ)) * (Real.sqrt (N : ℝ))⁻¹ := by
  intro γ x xhat
  have hψ_cont : ContinuousOn ψ Q := fun z hz ↦ (hψ_diff z hz).continuousAt.continuousWithinAt
  obtain ⟨hrun, hnorm⟩ := mirrorDescentRun_isMirrorDescentRun γ N hQ_comp hψ_cont hf hM.le hlip hx1
  exact corollary_mirror_m_all hN hσ hM hm hψ hψ_diff hf hrun (fun k _ ↦ hnorm k) hxStar hxStar_min
    (by simpa [x] using hcond) (by simpa [x] using hθ)

end MainConvergenceBounds

/-! ### Concrete Euclidean Unit-Ball Prox-Structure and Benchmark Instantiations -/

section EuclideanBenchmarks

section EuclideanSetup

/-- The standard Euclidean prox-function `ψ(x) = (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)`
with strong-convexity modulus `σ = 1`. -/
noncomputable def euclideanProx (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem euclideanProx_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanProx n x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- `euclideanProx n` is `1`-strongly convex on any convex subset `Q` of
`EuclideanSpace ℝ (Fin n)`. -/
theorem strongConvexOn_euclideanProx {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : Convex ℝ Q) :
    StrongConvexOn Q 1 (euclideanProx n) :=
  Optimization.strongConvexOn_half_norm_sq hQ

/-- `euclideanProx n` is Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_euclideanProx (n : ℕ) : Differentiable ℝ (euclideanProx n) :=
  fun x ↦ (hasFDerivAt_half_norm_sq x).differentiableAt

/-- `euclideanProx n` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_euclideanProx (n : ℕ) : Continuous (euclideanProx n) :=
  (differentiable_euclideanProx n).continuous

/-- The Bregman divergence of `euclideanProx n` is `(1 / 2) * ‖x - y‖ ^ 2`. -/
@[simp, grind =]
theorem bregmanDivergence_euclideanProx {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence (euclideanProx n) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 :=
  bregmanDivergence_half_norm_sq x y

/-- The closed Euclidean unit ball `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanUnitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 1

theorem euclideanUnitBall_def (n : ℕ) :
    euclideanUnitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := rfl

@[simp, grind =]
theorem mem_euclideanUnitBall_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanUnitBall n ↔ ‖x‖ ≤ 1 := by
  rw [euclideanUnitBall_def, mem_closedBall_zero_iff]

/-- Convexity of `euclideanUnitBall n`. -/
theorem convex_euclideanUnitBall (n : ℕ) : Convex ℝ (euclideanUnitBall n) :=
  convex_closedBall 0 1

/-- Compactness of `euclideanUnitBall n` in finite-dimensional `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_euclideanUnitBall (n : ℕ) : IsCompact (euclideanUnitBall n) :=
  isCompact_closedBall 0 1

/-- The origin belongs to `euclideanUnitBall n`. -/
theorem zero_mem_euclideanUnitBall (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ euclideanUnitBall n :=
  Metric.mem_closedBall_self zero_le_one

/-- On `euclideanUnitBall n`, the Euclidean Bregman divergence between any two points is bounded
above by `2` (corresponding to `θ = 2` / `θ_0 = √2`). -/
theorem bregmanDivergence_euclideanProx_le_two {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ euclideanUnitBall n) (hy : y ∈ euclideanUnitBall n) :
    bregmanDivergence (euclideanProx n) x y ≤ 2 := by
  rw [bregmanDivergence_euclideanProx]
  have htri : ‖x - y‖ ≤ 2 :=
    (norm_sub_le x y).trans (by linarith [mem_euclideanUnitBall_iff.mp hx,
      mem_euclideanUnitBall_iff.mp hy])
  nlinarith [norm_nonneg (x - y)]

/-- The uniform unit-sphere benchmark vector `((√n)⁻¹, ..., (√n)⁻¹)` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def uniformUnitVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹)

theorem uniformUnitVec_def (n : ℕ) :
    uniformUnitVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹) := rfl

/-- For `1 ≤ n`, `uniformUnitVec n` has Euclidean norm `1`. -/
theorem norm_uniformUnitVec {n : ℕ} (hn : 1 ≤ n) : ‖uniformUnitVec n‖ = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ‖uniformUnitVec n‖ ^ 2 = 1 := by
    rw [uniformUnitVec_def, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_pow, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
  nlinarith [norm_nonneg (uniformUnitVec n)]

/-- For `1 ≤ n`, `uniformUnitVec n` belongs to `euclideanUnitBall n`. -/
theorem uniformUnitVec_mem_euclideanUnitBall {n : ℕ} (hn : 1 ≤ n) :
    uniformUnitVec n ∈ euclideanUnitBall n := by
  rw [mem_euclideanUnitBall_iff, norm_uniformUnitVec hn]

/-- When `xStar = 0` (`1 ≤ n`), `uniformUnitVec n` maximizes `V_ψ(0, ·)` across
`euclideanUnitBall n` with exact value `1 / 2`. -/
theorem bregmanDivergence_zero_le_uniformUnitVec {n : ℕ} (hn : 1 ≤ n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ euclideanUnitBall n) :
    bregmanDivergence (euclideanProx n) 0 z ≤
      bregmanDivergence (euclideanProx n) 0 (uniformUnitVec n) := by
  rw [bregmanDivergence_euclideanProx, bregmanDivergence_euclideanProx, zero_sub, zero_sub,
    norm_neg, norm_neg, norm_uniformUnitVec hn]
  nlinarith [norm_nonneg z, mem_euclideanUnitBall_iff.mp hz]

/-- Antipodal unit-sphere initializer maximizing `z ↦ V_ψ(xStar, z)` over `euclideanUnitBall n` for
an arbitrary `xStar ∈ euclideanUnitBall n`, defaulting to `uniformUnitVec n` when `xStar = 0`. -/
noncomputable def antipodalBoundaryPoint {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if xStar = 0 then uniformUnitVec n else -(‖xStar‖⁻¹ • xStar)

theorem antipodalBoundaryPoint_def {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) :
    antipodalBoundaryPoint xStar =
      if xStar = 0 then uniformUnitVec n else -(‖xStar‖⁻¹ • xStar) := rfl

/-- For `1 ≤ n` and any `xStar : EuclideanSpace ℝ (Fin n)`, `‖antipodalBoundaryPoint xStar‖ = 1`.
-/
theorem norm_antipodalBoundaryPoint {n : ℕ} (hn : 1 ≤ n) (xStar : EuclideanSpace ℝ (Fin n)) :
    ‖antipodalBoundaryPoint xStar‖ = 1 := by
  rw [antipodalBoundaryPoint_def]
  split_ifs with h0
  · exact norm_uniformUnitVec hn
  · have hpos : 0 < ‖xStar‖ := norm_pos_iff.mpr h0
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

/-- For `1 ≤ n`, `antipodalBoundaryPoint xStar` belongs to `euclideanUnitBall n`. -/
theorem antipodalBoundaryPoint_mem_euclideanUnitBall {n : ℕ} (hn : 1 ≤ n)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    antipodalBoundaryPoint xStar ∈ euclideanUnitBall n := by
  rw [mem_euclideanUnitBall_iff, norm_antipodalBoundaryPoint hn xStar]

/-- For `1 ≤ n` and any `xStar ∈ euclideanUnitBall n`, `antipodalBoundaryPoint xStar` maximizes
`bregmanDivergence (euclideanProx n) xStar` across `euclideanUnitBall n` and has divergence at most
`2`. -/
theorem bregmanDivergence_le_antipodalBoundaryPoint {n : ℕ} (hn : 1 ≤ n)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ euclideanUnitBall n) :
    (∀ z ∈ euclideanUnitBall n,
      bregmanDivergence (euclideanProx n) xStar z ≤
        bregmanDivergence (euclideanProx n) xStar (antipodalBoundaryPoint xStar)) ∧
      bregmanDivergence (euclideanProx n) xStar (antipodalBoundaryPoint xStar) ≤ 2 := by
  refine ⟨fun z hz ↦ ?_, bregmanDivergence_euclideanProx_le_two hxStar
    (antipodalBoundaryPoint_mem_euclideanUnitBall hn xStar)⟩
  by_cases h0 : xStar = 0
  · subst h0
    rw [antipodalBoundaryPoint_def, ite_eq_left rfl]
    exact bregmanDivergence_zero_le_uniformUnitVec hn hz
  · rw [antipodalBoundaryPoint_def, ite_eq_right h0, bregmanDivergence_euclideanProx,
      bregmanDivergence_euclideanProx]
    have hpos : 0 < ‖xStar‖ := norm_pos_iff.mpr h0
    have hvec : xStar - -(‖xStar‖⁻¹ • xStar) = (1 + ‖xStar‖⁻¹) • xStar := by
      rw [sub_neg_eq_add, add_smul, one_smul]
    have hnorm_anti : ‖xStar - -(‖xStar‖⁻¹ • xStar)‖ = ‖xStar‖ + 1 := by
      rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        inv_mul_cancel₀ hpos.ne']
    have htri : ‖xStar - z‖ ≤ ‖xStar‖ + 1 :=
      (norm_sub_le xStar z).trans (by linarith [mem_euclideanUnitBall_iff.mp hz])
    rw [hnorm_anti]; nlinarith [norm_nonneg (xStar - z)]

/-- Master optimal-rate packaging for any convex `M_f`-Lipschitz (`0 < M_f`) objective `f` on
`euclideanUnitBall n` (`1 ≤ n`): `f` attains its global minimum on `euclideanUnitBall n` at some
`xStar`, and running `mirrorDescentRun` from `antipodalBoundaryPoint xStar` with
`canonicalStepSize 1 M_f` achieves the `O(1 / √N)` rate with `σ = 1` and `θ = 2` for every
`1 ≤ N` and `1 ≤ m`. -/
private theorem euclideanUnitBall_mirrorDescent_rate {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M_f m : ℝ} {N : ℕ}
    (hf : ConvexOn ℝ (euclideanUnitBall n) f) (hM : 0 < M_f)
    (hlip : ∀ u ∈ euclideanUnitBall n, ∀ v ∈ euclideanUnitBall n, |f u - f v| ≤ M_f * ‖u - v‖)
    (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ xStar ∈ euclideanUnitBall n, IsMinOn f (euclideanUnitBall n) xStar ∧
      let γ := canonicalStepSize 1 M_f
      let x := mirrorDescentRun (euclideanUnitBall n) (euclideanProx n) f M_f γ
        (antipodalBoundaryPoint xStar)
      let xhat := mirrorAvg γ m N x
      xhat ∈ euclideanUnitBall n ∧
        0 ≤ f xhat - f xStar ∧
        f xhat - f xStar ≤
          3 * M_f * (m + 2) / (2 * Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ := by
  have hf_cont : ContinuousOn f (euclideanUnitBall n) := fun u hu ↦ by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε / M_f, div_pos hε hM, fun {v} hv huv ↦ ?_⟩
    rw [dist_eq_norm] at huv; rw [Real.dist_eq]
    exact (hlip v hv u hu).trans_lt ((mul_lt_mul_of_pos_left huv hM).trans_eq
      (mul_div_cancel₀ ε hM.ne'))
  obtain ⟨xStar, hxStar, hxStar_min⟩ :=
    (isCompact_euclideanUnitBall n).exists_isMinOn ⟨0, zero_mem_euclideanUnitBall n⟩ hf_cont
  obtain ⟨hcond, hθ2⟩ := bregmanDivergence_le_antipodalBoundaryPoint hn hxStar
  have hcor := corollary_mirror_m_all_lipschitz (isCompact_euclideanUnitBall n) hN zero_lt_one hM hm
    (strongConvexOn_euclideanProx (convex_euclideanUnitBall n))
    (fun z _ ↦ differentiable_euclideanProx n z) hf hlip
    (antipodalBoundaryPoint_mem_euclideanUnitBall hn xStar) hxStar hxStar_min hcond hθ2
  refine ⟨xStar, hxStar, hxStar_min, hcor.1, hcor.2.2.1, hcor.2.2.2.trans_eq ?_⟩
  rw [mul_one]; ring

end EuclideanSetup

/-! #### Best Approximation Problem -/

section BestApproximation

/-- The Euclidean / normed best-approximation objective `f(x) = ‖x - A‖` measuring the distance to
an anchor point `A`. -/
def bestApproxObj {E : Type*} [SeminormedAddCommGroup E] (A x : E) : ℝ :=
  ‖x - A‖

theorem bestApproxObj_def {E : Type*} [SeminormedAddCommGroup E] (A x : E) :
    bestApproxObj A x = ‖x - A‖ := rfl

@[simp, grind =]
theorem bestApproxObj_self {E : Type*} [SeminormedAddCommGroup E] (A : E) :
    bestApproxObj A A = 0 := by simp [bestApproxObj_def]

/-- Convexity of `bestApproxObj A` on any convex set `Q`. -/
theorem convexOn_bestApproxObj {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} (hQ : Convex ℝ Q) (A : E) :
    ConvexOn ℝ Q (bestApproxObj A) := by
  refine ⟨hQ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [bestApproxObj_def, bestApproxObj_def, bestApproxObj_def]
  have hcomb : (a • x + b • y) - A = a • (x - A) + b • (y - A) := by
    calc
      (a • x + b • y) - A = (a • x + b • y) - (a + b) • A := by rw [hab, one_smul]
      _ = a • (x - A) + b • (y - A) := by module
  rw [hcomb]
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Global `1`-Lipschitz continuity of `bestApproxObj A`. -/
theorem abs_bestApproxObj_sub_le {E : Type*} [SeminormedAddCommGroup E] (A x y : E) :
    |bestApproxObj A x - bestApproxObj A y| ≤ 1 * ‖x - y‖ := by
  rw [bestApproxObj_def, bestApproxObj_def, one_mul]
  exact (abs_norm_sub_norm_le (x - A) (y - A)).trans_eq (by congr 1; abel)

/-- Exact optimal value `bestApproxObj A (‖A‖⁻¹ • A) = ‖A‖ - 1` when `1 ≤ ‖A‖`. -/
theorem bestApproxObj_min_eq_sub_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E} (hA : 1 ≤ ‖A‖) :
    bestApproxObj A (‖A‖⁻¹ • A) = ‖A‖ - 1 := by
  have hA_pos : 0 < ‖A‖ := by linarith
  rw [bestApproxObj_def, show ‖A‖⁻¹ • A - A = -((1 - ‖A‖⁻¹) • A) by module,
    norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hA)),
    sub_mul, one_mul, inv_mul_cancel₀ hA_pos.ne']

/-- For any exterior or boundary point `A` with `1 ≤ ‖A‖`, `‖A‖⁻¹ • A` lies in
`Metric.closedBall 0 1` and minimizes `bestApproxObj A` over `Metric.closedBall 0 1`. -/
theorem isMinOn_bestApproxObj_closedUnitBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E} (hA : 1 ≤ ‖A‖) :
    ‖A‖⁻¹ • A ∈ Metric.closedBall (0 : E) 1 ∧
      IsMinOn (bestApproxObj A) (Metric.closedBall (0 : E) 1) (‖A‖⁻¹ • A) := by
  have hA_pos : 0 < ‖A‖ := by linarith
  have hmem : ‖A‖⁻¹ • A ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le),
      inv_mul_cancel₀ hA_pos.ne']
  refine ⟨hmem, fun x hx ↦ ?_⟩
  change bestApproxObj A (‖A‖⁻¹ • A) ≤ bestApproxObj A x
  rw [bestApproxObj_min_eq_sub_one hA, bestApproxObj_def]
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have htri : ‖A‖ ≤ ‖x - A‖ + ‖x‖ := by
    calc
      ‖A‖ = ‖(A - x) + x‖ := by congr 1; abel
      _ ≤ ‖A - x‖ + ‖x‖ := norm_add_le _ _
      _ = ‖x - A‖ + ‖x‖ := by rw [norm_sub_rev]
  linarith

/-- **Best-approximation mirror-descent convergence rate** on `euclideanUnitBall n` for any exterior
target `A : EuclideanSpace ℝ (Fin n)` with `1 ≤ ‖A‖`: starting from `x1 = -(‖A‖⁻¹ • A)` on the unit
sphere, `xStar = ‖A‖⁻¹ • A` is a constrained minimizer with optimal value `‖A‖ - 1` and exact
initial Bregman divergence `V_ψ(xStar, x1) = 2`, and `mirrorDescentRun` with `canonicalStepSize 1 1`
achieves the optimal `O(1 / √N)` rate for every `1 ≤ N` and `1 ≤ m`. -/
theorem bestApprox_mirrorDescent_rate {n : ℕ} {A : EuclideanSpace ℝ (Fin n)} (hA : 1 ≤ ‖A‖)
    {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 1 ≤ m) :
    let xStar := ‖A‖⁻¹ • A
    let x1 := -xStar
    let γ := canonicalStepSize 1 1
    let x := mirrorDescentRun (euclideanUnitBall n) (euclideanProx n) (bestApproxObj A) 1 γ x1
    let xhat := mirrorAvg γ m N x
    xStar ∈ euclideanUnitBall n ∧
      IsMinOn (bestApproxObj A) (euclideanUnitBall n) xStar ∧
      bestApproxObj A xStar = ‖A‖ - 1 ∧
      bregmanDivergence (euclideanProx n) xStar x1 = 2 ∧
      xhat ∈ euclideanUnitBall n ∧
      0 ≤ bestApproxObj A xhat - (‖A‖ - 1) ∧
      bestApproxObj A xhat - (‖A‖ - 1) ≤
        3 * (m + 2) / (2 * Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ := by
  intro xStar x1 γ x xhat
  have hA_pos : 0 < ‖A‖ := by linarith
  obtain ⟨hxStar_mem, hxStar_min⟩ := isMinOn_bestApproxObj_closedUnitBall hA
  have hxStar_norm : ‖xStar‖ = 1 := by
    dsimp only [xStar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le), inv_mul_cancel₀ hA_pos.ne']
  have hx1_mem : x1 ∈ euclideanUnitBall n := by
    rw [mem_euclideanUnitBall_iff]; dsimp only [x1]; rw [norm_neg, hxStar_norm]
  have hbreg_eq : bregmanDivergence (euclideanProx n) xStar x1 = 2 := by
    rw [bregmanDivergence_euclideanProx]
    have htwo : xStar - x1 = (2 : ℝ) • xStar := by dsimp only [x1]; rw [sub_neg_eq_add, two_smul]
    rw [htwo, norm_smul, Real.norm_of_nonneg zero_le_two, hxStar_norm]; norm_num
  have hcond : ∀ z ∈ euclideanUnitBall n,
      bregmanDivergence (euclideanProx n) xStar z ≤
        bregmanDivergence (euclideanProx n) xStar x1 := fun z hz ↦ by
    rw [hbreg_eq]; exact bregmanDivergence_euclideanProx_le_two hxStar_mem hz
  have hcor := corollary_mirror_m_all_lipschitz (isCompact_euclideanUnitBall n) hN zero_lt_one
    zero_lt_one hm (strongConvexOn_euclideanProx (convex_euclideanUnitBall n))
    (fun z _ ↦ differentiable_euclideanProx n z)
    (convexOn_bestApproxObj (convex_euclideanUnitBall n) A)
    (fun u _ v _ ↦ abs_bestApproxObj_sub_le A u v) hx1_mem hxStar_mem hxStar_min hcond hbreg_eq.le
  have hval : bestApproxObj A xStar = ‖A‖ - 1 := bestApproxObj_min_eq_sub_one hA
  have hlow0 : 0 ≤ bestApproxObj A xhat - (‖A‖ - 1) := by
    have h0 := hcor.2.2.1; rwa [hval] at h0
  refine ⟨hxStar_mem, hxStar_min, hval, hbreg_eq, hcor.1, hlow0, ?_⟩
  calc
    bestApproxObj A xhat - (‖A‖ - 1) = bestApproxObj A xhat - bestApproxObj A xStar := by rw [hval]
    _ ≤ 1 * (m + 2) * (1 + 2) / (2 * Real.sqrt (2 * 1)) * (Real.sqrt (N : ℝ))⁻¹ := hcor.2.2.2
    _ = 3 * (m + 2) / (2 * Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ := by ring_nf

/-- Concrete benchmark specialization for `‖A‖ = 10` on `EuclideanSpace ℝ (Fin n)` (`f^* = 9`),
exhibiting all three convergence regimes (`m = -1`, `m = 0`, and `m ≥ 1`) simultaneously on the
same `mirrorDescentRun` trajectory. -/
theorem bestApprox_norm_ten_rates {n : ℕ} {A : EuclideanSpace ℝ (Fin n)} (hA : ‖A‖ = 10)
    {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 1 ≤ m) :
    let xStar := (1 / 10 : ℝ) • A
    let γ := canonicalStepSize 1 1
    let x := mirrorDescentRun (euclideanUnitBall n) (euclideanProx n) (bestApproxObj A) 1 γ (-xStar)
    xStar ∈ euclideanUnitBall n ∧
      IsMinOn (bestApproxObj A) (euclideanUnitBall n) xStar ∧
      bestApproxObj A xStar = 9 ∧
      bestApproxObj A (mirrorAvg γ (-1) N x) - 9 ≤
        (3 + Real.log (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹ ∧
      bestApproxObj A (mirrorAvg γ 0 N x) - 9 ≤
        4 / Real.sqrt 2 * (Real.sqrt (N : ℝ))⁻¹ ∧
      bestApproxObj A (mirrorAvg γ m N x) - 9 ≤
        3 * (m + 2) / (2 * Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ := by
  intro xStar γ x
  have hA1 : 1 ≤ ‖A‖ := by linarith
  have hxStar_eq : xStar = ‖A‖⁻¹ • A := by dsimp only [xStar]; rw [hA]; norm_num
  have hgen := bestApprox_mirrorDescent_rate hA1 hN hm
  dsimp only at hgen
  rw [← hxStar_eq, hA, show (10 : ℝ) - 1 = 9 by norm_num] at hgen
  obtain ⟨hxStar_mem, hxStar_min, hval, hbreg, -, -, hmall⟩ := hgen
  have hx1_mem : -xStar ∈ euclideanUnitBall n := by
    rw [mem_euclideanUnitBall_iff, norm_neg]; dsimp only [xStar]; rw [norm_smul, hA]; norm_num
  have hsc := strongConvexOn_euclideanProx (convex_euclideanUnitBall n)
  have hdiff : ∀ z ∈ euclideanUnitBall n, DifferentiableAt ℝ (euclideanProx n) z :=
    fun z _ ↦ differentiable_euclideanProx n z
  have hf_conv := convexOn_bestApproxObj (convex_euclideanUnitBall n) A
  have hcond : ∀ z ∈ euclideanUnitBall n,
      bregmanDivergence (euclideanProx n) xStar z ≤
        bregmanDivergence (euclideanProx n) xStar (x 1) :=
    fun z hz ↦ (bregmanDivergence_euclideanProx_le_two hxStar_mem hz).trans_eq hbreg.symm
  obtain ⟨hrun, hnorm⟩ := mirrorDescentRun_isMirrorDescentRun γ N (isCompact_euclideanUnitBall n)
    (continuous_euclideanProx n).continuousOn hf_conv zero_le_one
    (fun u _ v _ ↦ abs_bestApproxObj_sub_le A u v) hx1_mem
  have hm1 := (corollary_mirror_m_minus1 hN zero_lt_one zero_lt_one hsc hdiff hf_conv hrun
    (fun k _ ↦ hnorm k) hxStar_mem hxStar_min hcond (by simpa [x] using hbreg.le)).2.2.2
  have hm0 := (corollary_mirror_m_0 hN zero_lt_one zero_lt_one hsc hdiff hf_conv hrun
    (fun k _ ↦ hnorm k) hxStar_mem hxStar_min hcond (by simpa [x] using hbreg.le)).2.2.2
  refine ⟨hxStar_mem, hxStar_min, hval, ?_, ?_, hmall⟩
  · rw [hval, Real.sqrt_one] at hm1; linarith
  · rw [hval, mul_one] at hm0; linarith

/-- Explicit existence witness in every dimension `1 ≤ n` (including `n = 1000`):
`A = (10 : ℝ) • uniformUnitVec n` satisfies `‖A‖ = 10` and instantiates `bestApprox_norm_ten_rates`.
-/
theorem exists_bestApprox_norm_ten {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : EuclideanSpace ℝ (Fin n), ‖A‖ = 10 ∧
      bestApproxObj A ((1 / 10 : ℝ) • A) = 9 := by
  have hA : ‖(10 : ℝ) • uniformUnitVec n‖ = 10 := by
    rw [norm_smul, norm_uniformUnitVec hn]; norm_num
  exact ⟨(10 : ℝ) • uniformUnitVec n, hA, (bestApprox_norm_ten_rates hA le_rfl le_rfl).2.2.1⟩

end BestApproximation

/-! #### Fermat–Torricelli–Steiner Problem -/

section FermatTorricelliSteiner

/-- The Fermat–Torricelli–Steiner average Euclidean distance objective
`f(x) = (T : ℝ)⁻¹ * ∑ j : Fin T, ‖x - A j‖` (`[NeZero T]`). -/
noncomputable def fermatSteinerObj {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} [NeZero T]
    (A : Fin T → E) (x : E) : ℝ :=
  ((Units.mk0 (T : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne T)))⁻¹ : ℝ) * ∑ j : Fin T, ‖x - A j‖

theorem fermatSteinerObj_def {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} [NeZero T]
    (A : Fin T → E) (x : E) :
    fermatSteinerObj A x = (T : ℝ)⁻¹ * ∑ j : Fin T, ‖x - A j‖ := rfl

/-- When all anchors equal `A₀` (`[NeZero T]`), `fermatSteinerObj` reduces to
`bestApproxObj A₀`. -/
theorem fermatSteinerObj_const {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} [NeZero T]
    (A₀ : E) (x : E) :
    fermatSteinerObj (fun _ : Fin T ↦ A₀) x = bestApproxObj A₀ x := by
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  rw [fermatSteinerObj_def, bestApproxObj_def]
  simp [inv_mul_cancel_left₀ hT]

/-- Convexity of `fermatSteinerObj A` (`[NeZero T]`) on any convex set `Q`. -/
theorem convexOn_fermatSteinerObj {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} (hQ : Convex ℝ Q) {T : ℕ} [NeZero T] (A : Fin T → E) :
    ConvexOn ℝ Q (fermatSteinerObj A) := by
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [fermatSteinerObj_def, smul_eq_mul]
  have hsum : ∑ j : Fin T, ‖(a • x + b • y) - A j‖ ≤
      a * (∑ j : Fin T, ‖x - A j‖) + b * (∑ j : Fin T, ‖y - A j‖) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa [bestApproxObj_def] using (convexOn_bestApproxObj hQ (A j)).2 hx hy ha hb hab
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg T))).trans_eq (by ring)

/-- Global `1`-Lipschitz continuity of `fermatSteinerObj A` (`[NeZero T]`). -/
theorem abs_fermatSteinerObj_sub_le {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} [NeZero T]
    (A : Fin T → E) (x y : E) :
    |fermatSteinerObj A x - fermatSteinerObj A y| ≤ 1 * ‖x - y‖ := by
  have hT_pos : 0 < T := Nat.pos_of_ne_zero (NeZero.ne T)
  rw [fermatSteinerObj_def, fermatSteinerObj_def, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)), one_mul]
  have hsum : |∑ j : Fin T, (‖x - A j‖ - ‖y - A j‖)| ≤ (T : ℝ) * ‖x - y‖ := by
    calc
      |∑ j : Fin T, (‖x - A j‖ - ‖y - A j‖)|
          ≤ ∑ j : Fin T, |‖x - A j‖ - ‖y - A j‖| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin T, ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ by
        simpa [bestApproxObj_def] using abs_bestApproxObj_sub_le (A j) x y
      _ = (T : ℝ) * ‖x - y‖ := by simp
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT_pos).ne'
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg T))).trans_eq
    (inv_mul_cancel_left₀ hT_ne ‖x - y‖)

/-- **Fermat–Torricelli–Steiner mirror-descent convergence rate** on `euclideanUnitBall n`
(`1 ≤ n`, `[NeZero T]`): `fermatSteinerObj A` attains a constrained minimizer
`xStar ∈ euclideanUnitBall n` and `mirrorDescentRun` with `canonicalStepSize 1 1` achieves the
optimal `O(1 / √N)` rate for every `1 ≤ N` and `1 ≤ m`. -/
theorem fermatSteiner_mirrorDescent_rate {n T : ℕ} [NeZero T] (hn : 1 ≤ n)
    (A : Fin T → EuclideanSpace ℝ (Fin n)) {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 1 ≤ m) :
    ∃ xStar ∈ euclideanUnitBall n, IsMinOn (fermatSteinerObj A) (euclideanUnitBall n) xStar ∧
      let γ := canonicalStepSize 1 1
      let x := mirrorDescentRun (euclideanUnitBall n) (euclideanProx n) (fermatSteinerObj A) 1 γ
        (antipodalBoundaryPoint xStar)
      let xhat := mirrorAvg γ m N x
      xhat ∈ euclideanUnitBall n ∧
        0 ≤ fermatSteinerObj A xhat - fermatSteinerObj A xStar ∧
        fermatSteinerObj A xhat - fermatSteinerObj A xStar ≤
          3 * (m + 2) / (2 * Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ := by
  obtain ⟨xStar, hxStar, hmin, hmem, hlow, hupp⟩ :=
    euclideanUnitBall_mirrorDescent_rate hn
      (convexOn_fermatSteinerObj (convex_euclideanUnitBall n) A)
      zero_lt_one (fun u _ v _ ↦ abs_fermatSteinerObj_sub_le A u v) hN hm
  exact ⟨xStar, hxStar, hmin, hmem, hlow, hupp.trans_eq (by ring)⟩

end FermatTorricelliSteiner

/-! #### Smallest Covering Ball Problem -/

section SmallestCoveringBall

/-- The smallest-covering-ball objective `f(x) = max_{j : Fin T} ‖x - A j‖` (`[NeZero T]`). -/
def smallestCoveringObj {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} [NeZero T]
    (A : Fin T → E) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin T ↦ ‖x - A j‖)

theorem smallestCoveringObj_def {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} [NeZero T]
    (A : Fin T → E) (x : E) :
    smallestCoveringObj A x =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin T ↦ ‖x - A j‖) := rfl

/-- Convexity of `smallestCoveringObj A` on any convex set `Q`. -/
theorem convexOn_smallestCoveringObj {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} (hQ : Convex ℝ Q) {T : ℕ} [NeZero T] (A : Fin T → E) :
    ConvexOn ℝ Q (smallestCoveringObj A) := by
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [smallestCoveringObj_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
  have hj := (convexOn_bestApproxObj hQ (A j)).2 hx hy ha hb hab
  simp only [bestApproxObj_def, smul_eq_mul] at hj ⊢
  have h1 : ‖x - A j‖ ≤ smallestCoveringObj A x :=
    Finset.le_sup' (fun i : Fin T ↦ ‖x - A i‖) (Finset.mem_univ j)
  have h2 : ‖y - A j‖ ≤ smallestCoveringObj A y :=
    Finset.le_sup' (fun i : Fin T ↦ ‖y - A i‖) (Finset.mem_univ j)
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Global `1`-Lipschitz continuity of `smallestCoveringObj A`. -/
theorem abs_smallestCoveringObj_sub_le {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} [NeZero T]
    (A : Fin T → E) (x y : E) :
    |smallestCoveringObj A x - smallestCoveringObj A y| ≤ 1 * ‖x - y‖ := by
  have hone : ∀ u v : E, smallestCoveringObj A u - smallestCoveringObj A v ≤ ‖u - v‖ :=
    fun u v ↦ by
      rw [sub_le_iff_le_add, smallestCoveringObj_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hj := abs_bestApproxObj_sub_le (A j) u v
      rw [bestApproxObj_def, bestApproxObj_def, one_mul] at hj
      have hv : ‖v - A j‖ ≤ smallestCoveringObj A v :=
        Finset.le_sup' (fun i : Fin T ↦ ‖v - A i‖) (Finset.mem_univ j)
      linarith [(le_abs_self _).trans hj]
  rw [one_mul]
  exact abs_sub_le_iff.mpr ⟨hone x y, norm_sub_rev y x ▸ hone y x⟩

/-- Active-index subgradient rule for `smallestCoveringObj`: any subgradient of `bestApproxObj
(A j₀)` at an index `j₀` attaining the maximum radius belongs to `subdiffOn (smallestCoveringObj A)
Q x`. -/
theorem mem_subdiffOn_smallestCoveringObj {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {T : ℕ} [NeZero T] (A : Fin T → E) {x : E} {j₀ : Fin T} {v : StrongDual ℝ E}
    (hmax : smallestCoveringObj A x = ‖x - A j₀‖)
    (hv : v ∈ subdiffOn (bestApproxObj (A j₀)) Q x) :
    v ∈ subdiffOn (smallestCoveringObj A) Q x :=
  mem_subdiffOn_finset_sup' Finset.univ_nonempty (Finset.mem_univ j₀) hmax hv

/-- **Smallest-covering-ball mirror-descent convergence rate** on `euclideanUnitBall n`
(`1 ≤ n`, `[NeZero T]`): `smallestCoveringObj A` attains a constrained minimizer
`xStar ∈ euclideanUnitBall n` and `mirrorDescentRun` with `canonicalStepSize 1 1` achieves the
optimal `O(1 / √N)` rate for every `1 ≤ N` and `1 ≤ m`. -/
theorem smallestCovering_mirrorDescent_rate {n T : ℕ} [NeZero T] (hn : 1 ≤ n)
    (A : Fin T → EuclideanSpace ℝ (Fin n)) {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 1 ≤ m) :
    ∃ xStar ∈ euclideanUnitBall n, IsMinOn (smallestCoveringObj A) (euclideanUnitBall n) xStar ∧
      let γ := canonicalStepSize 1 1
      let x := mirrorDescentRun (euclideanUnitBall n) (euclideanProx n) (smallestCoveringObj A) 1 γ
        (antipodalBoundaryPoint xStar)
      let xhat := mirrorAvg γ m N x
      xhat ∈ euclideanUnitBall n ∧
        0 ≤ smallestCoveringObj A xhat - smallestCoveringObj A xStar ∧
        smallestCoveringObj A xhat - smallestCoveringObj A xStar ≤
          3 * (m + 2) / (2 * Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ := by
  obtain ⟨xStar, hxStar, hmin, hmem, hlow, hupp⟩ :=
    euclideanUnitBall_mirrorDescent_rate hn
      (convexOn_smallestCoveringObj (convex_euclideanUnitBall n) A)
      zero_lt_one (fun u _ v _ ↦ abs_smallestCoveringObj_sub_le A u v) hN hm
  exact ⟨xStar, hxStar, hmin, hmem, hlow, hupp.trans_eq (by ring)⟩

end SmallestCoveringBall

/-! #### Pointwise Maximum of a Finite Collection of Linear Functions -/

section MaxOfLinearFunctions

/-- The pointwise maximum of `T` affine functions `f_i(x) = ⟪a i, x⟫_ℝ + b i` (`[NeZero T]`) on a
real inner product space `H`. -/
def maxLinearObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℕ} [NeZero T]
    (a : Fin T → H) (b : Fin T → ℝ) (x : H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin T ↦ ⟪a i, x⟫_ℝ + b i)

theorem maxLinearObj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℕ}
    [NeZero T] (a : Fin T → H) (b : Fin T → ℝ) (x : H) :
    maxLinearObj a b x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin T ↦ ⟪a i, x⟫_ℝ + b i) := rfl

/-- The natural Lipschitz constant `max_{i : Fin T} ‖a i‖` of `maxLinearObj a b`. -/
def maxLinearLipConst {H : Type*} [SeminormedAddCommGroup H] {T : ℕ} [NeZero T]
    (a : Fin T → H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin T ↦ ‖a i‖)

theorem maxLinearLipConst_def {H : Type*} [SeminormedAddCommGroup H] {T : ℕ} [NeZero T]
    (a : Fin T → H) :
    maxLinearLipConst a = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin T ↦ ‖a i‖) := rfl

/-- Nonnegativity of `maxLinearLipConst a`. -/
theorem maxLinearLipConst_nonneg {H : Type*} [SeminormedAddCommGroup H] {T : ℕ} [NeZero T]
    (a : Fin T → H) : 0 ≤ maxLinearLipConst a :=
  (norm_nonneg (a 0)).trans (Finset.le_sup' (fun i : Fin T ↦ ‖a i‖) (Finset.mem_univ 0))

/-- Positivity of `maxLinearLipConst a` whenever at least one normal vector `a i` is nonzero. -/
theorem maxLinearLipConst_pos {H : Type*} [NormedAddCommGroup H] {T : ℕ} [NeZero T]
    {a : Fin T → H} (ha : ∃ i : Fin T, a i ≠ 0) :
    0 < maxLinearLipConst a := by
  obtain ⟨i, hi⟩ := ha
  exact (norm_pos_iff.mpr hi).trans_le
    (Finset.le_sup' (fun j : Fin T ↦ ‖a j‖) (Finset.mem_univ i))

/-- Convexity of `maxLinearObj a b` on any convex set `Q`. -/
theorem convexOn_maxLinearObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : Set H} (hQ : Convex ℝ Q) {T : ℕ} [NeZero T] (a : Fin T → H) (b : Fin T → ℝ) :
    ConvexOn ℝ Q (maxLinearObj a b) := by
  refine ⟨hQ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  rw [maxLinearObj_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  simp only [smul_eq_mul]
  have haff : ⟪a i, α • x + β • y⟫_ℝ + b i =
      α * (⟪a i, x⟫_ℝ + b i) + β * (⟪a i, y⟫_ℝ + b i) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      α * ⟪a i, x⟫_ℝ + β * ⟪a i, y⟫_ℝ + b i
          = α * ⟪a i, x⟫_ℝ + β * ⟪a i, y⟫_ℝ + (α + β) * b i := by rw [hαβ, one_mul]
      _ = α * (⟪a i, x⟫_ℝ + b i) + β * (⟪a i, y⟫_ℝ + b i) := by ring
  have h1 : ⟪a i, x⟫_ℝ + b i ≤ maxLinearObj a b x :=
    Finset.le_sup' (fun j : Fin T ↦ ⟪a j, x⟫_ℝ + b j) (Finset.mem_univ i)
  have h2 : ⟪a i, y⟫_ℝ + b i ≤ maxLinearObj a b y :=
    Finset.le_sup' (fun j : Fin T ↦ ⟪a j, y⟫_ℝ + b j) (Finset.mem_univ i)
  linarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ]

/-- Global `maxLinearLipConst a`-Lipschitz continuity of `maxLinearObj a b`. -/
theorem abs_maxLinearObj_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℕ} [NeZero T] (a : Fin T → H) (b : Fin T → ℝ) (x y : H) :
    |maxLinearObj a b x - maxLinearObj a b y| ≤ maxLinearLipConst a * ‖x - y‖ := by
  have hone : ∀ u v : H, maxLinearObj a b u - maxLinearObj a b v ≤
      maxLinearLipConst a * ‖u - v‖ := fun u v ↦ by
    rw [sub_le_iff_le_add, maxLinearObj_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hdiff : (⟪a i, u⟫_ℝ + b i) - (⟪a i, v⟫_ℝ + b i) ≤ maxLinearLipConst a * ‖u - v‖ := by
      calc
        (⟪a i, u⟫_ℝ + b i) - (⟪a i, v⟫_ℝ + b i) = ⟪a i, u - v⟫_ℝ := by
          rw [inner_sub_right]; ring
        _ ≤ ‖a i‖ * ‖u - v‖ := real_inner_le_norm (a i) (u - v)
        _ ≤ maxLinearLipConst a * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j : Fin T ↦ ‖a j‖) (Finset.mem_univ i)) (norm_nonneg _)
    have hv : ⟪a i, v⟫_ℝ + b i ≤ maxLinearObj a b v :=
      Finset.le_sup' (fun j : Fin T ↦ ⟪a j, v⟫_ℝ + b j) (Finset.mem_univ i)
    linarith
  exact abs_sub_le_iff.mpr ⟨hone x y, norm_sub_rev y x ▸ hone y x⟩

/-- Explicit active-index subgradient existence for `maxLinearObj a b`: at every `x : H`, some
index `i₀ : Fin T` attains `maxLinearObj a b x = ⟪a i₀, x⟫_ℝ + b i₀`, and `innerSL ℝ (a i₀)` lies
in `subdiffOn (maxLinearObj a b) Q x` with dual norm `‖a i₀‖ ≤ maxLinearLipConst a`. -/
theorem exists_activeSubgrad_maxLinearObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ℕ} [NeZero T] (a : Fin T → H) (b : Fin T → ℝ)
    (Q : Set H) (x : H) :
    ∃ i₀ : Fin T, maxLinearObj a b x = ⟪a i₀, x⟫_ℝ + b i₀ ∧
      innerSL ℝ (a i₀) ∈ subdiffOn (maxLinearObj a b) Q x ∧
      ‖innerSL ℝ (a i₀)‖ ≤ maxLinearLipConst a := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin T ↦ ⟪a i, x⟫_ℝ + b i)
  refine ⟨i₀, hi₀, ?_, ?_⟩
  · refine mem_subdiffOn_finset_sup' Finset.univ_nonempty (Finset.mem_univ i₀) hi₀ fun y _ ↦ ?_
    simp only [innerSL_apply_apply, inner_sub_right]
    linarith
  · rw [innerSL_apply_norm]
    exact Finset.le_sup' (fun i : Fin T ↦ ‖a i‖) (Finset.mem_univ i₀)

/-- **Maximum-of-linears mirror-descent convergence rate** on `euclideanUnitBall n`
(`1 ≤ n`, `[NeZero T]`, with at least one nonzero slope `a i ≠ 0`): `maxLinearObj a b` attains a
constrained minimizer `xStar ∈ euclideanUnitBall n` and `mirrorDescentRun` with
`canonicalStepSize 1 (maxLinearLipConst a)` achieves the optimal `O(1 / √N)` rate for every
`1 ≤ N` and `1 ≤ m`. -/
theorem maxLinear_mirrorDescent_rate {n T : ℕ} [NeZero T] (hn : 1 ≤ n)
    {a : Fin T → EuclideanSpace ℝ (Fin n)} (ha : ∃ i : Fin T, a i ≠ 0) (b : Fin T → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 1 ≤ m) :
    ∃ xStar ∈ euclideanUnitBall n, IsMinOn (maxLinearObj a b) (euclideanUnitBall n) xStar ∧
      let M_f := maxLinearLipConst a
      let γ := canonicalStepSize 1 M_f
      let x := mirrorDescentRun (euclideanUnitBall n) (euclideanProx n) (maxLinearObj a b) M_f γ
        (antipodalBoundaryPoint xStar)
      let xhat := mirrorAvg γ m N x
      xhat ∈ euclideanUnitBall n ∧
        0 ≤ maxLinearObj a b xhat - maxLinearObj a b xStar ∧
        maxLinearObj a b xhat - maxLinearObj a b xStar ≤
          3 * M_f * (m + 2) / (2 * Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ :=
  euclideanUnitBall_mirrorDescent_rate hn (convexOn_maxLinearObj (convex_euclideanUnitBall n) a b)
    (maxLinearLipConst_pos ha) (fun u _ v _ ↦ abs_maxLinearObj_sub_le a b u v) hN hm

end MaxOfLinearFunctions

end EuclideanBenchmarks

end Papers.arxiv_2401_04754
