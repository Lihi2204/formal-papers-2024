module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Dang-Khoa Nguyen, "Tikhonov
   regularization of monotone operator flows not only ensures strong convergence of the
   trajectories but also speeds up the vanishing of the residuals", arXiv:2406.00852,
   https://arxiv.org/abs/2406.00852, DOI: https://doi.org/10.1016/j.jco.2026.102029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_00852.Defs
public import Papers.arxiv_2406_00852.DiscreteDefs

import PaperLib.Optimization.MonotoneEquation.SuzukiPolyak
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2406_00852.Appendix
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Tikhonov Regularization of Monotone Operator Flows: Halpern Discretization and Rates

Fixed-point reformulation of nonexpansive operators as $(1/2)$-cocoercive monotone equations,
forward-Euler and implicit Tikhonov discretizations leading to the Halpern fixed-point iteration,
boundedness and energy-descent estimates, discrete velocity and residual recurrences (with a
counterexample distinguishing `maxInfDistBound` from `infAnchorBound`), strong convergence to the
nearest-point projection onto $\mathrm{Fix}\,T$, and explicit convergence rates under power-law
and inverse-linear step-size schedules (including Lieder's non-asymptotic telescoping bound at
$\alpha = 2$) for Radu Ioan Boț and Dang-Khoa Nguyen, *Tikhonov regularization of monotone
operator flows not only ensures strong convergence of the trajectories but also speeds up the
vanishing of the residuals* (`arXiv:2406.00852`, `main.tex`,
Sections 4.1 and 4.2).

All Hilbert-space theorems are proved on arbitrary real Hilbert spaces
`{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]` under standard
Lean axioms, without finite-dimensionality or separability assumptions.

## Main declarations

- **Fixed-point formulation and discretizations**:
  `fixedPoints_eq_zeroSet_id_sub`, `isCocoercive_one_half_id_sub_of_lipschitzWith_one`,
  `isMonotoneOperator_id_sub_of_lipschitzWith_one`, `continuous_id_sub_of_lipschitzWith_one`,
  `norm_iterate_neg_id_residual`, `banach_picard_neg_id_not_asymptotically_regular`,
  `forward_euler_id_sub_eq`, `krasnoselskiiMann_one_sub_succ`,
  `anchored_implicit_step_iff_halpern_step`, `tendsto_zero_and_not_summable_iff_isHalpernStepSeq`.
- **Halpern boundedness and energy inequality**:
  `halpern_norm_sub_le_initAnchorBound`, `halpern_norm_apply_sub_anchor_le`,
  `halpern_norm_sub_anchor_le`, `halpern_half_norm_sub_sq_succ_le`.
- **Discrete velocity, residual bounds, counterexample, and strong convergence**:
  `halpern_vel_le_initAnchorBound`, `halpern_residual_succ_le_initAnchorBound`,
  `halpern_vel_le_infAnchorBound`, `halpern_residual_succ_le_infAnchorBound`,
  `maxInfDistBound_self_eq_infDist`, `infAnchorBound_self_eq_infDist`,
  `halpern_vel_maxInfDistBound_counterexample`,
  `halpern_tendsto_nearestPointProj_of_Icc`,
  `halpern_tendsto_nearestPointProj_of_tendsto_residual_zero`,
  `halpern_tendsto_residual_zero_and_nearestPointProj_of_Icc_summable_diff`,
  `halpern_tendsto_residual_zero_and_nearestPointProj`,
  `halpern_bv_and_rel_diff_incomparable`.
- **Explicit power-law and inverse-linear rates**:
  `isHalpernStepSeq_rpow`, `halpern_rpow_rates_and_tendsto`,
  `halpern_lieder_vel_sq_le`, `halpern_lieder_self_vel_sq_le`,
  `isHalpernStepSeq_inv_linear`, `halpern_inv_linear_rates_and_tendsto`.

## Source correspondence

Anchored to `main.tex` (`\label{sec4}`):

- `\label{sec41}`, `\label{intro:pb:fix}`, `\label{pre:coco}`, `\label{algo:BP}`,
  `\label{algo:KM}`, `\label{algo:forward}`, `\label{cond:var-k}`, `\label{cond:alpha-k}`,
  `\label{algo:Halpern}`: `fixedPoints_eq_zeroSet_id_sub`,
  `isCocoercive_one_half_id_sub_of_lipschitzWith_one`,
  `isMonotoneOperator_id_sub_of_lipschitzWith_one`, `continuous_id_sub_of_lipschitzWith_one`,
  `norm_iterate_neg_id_residual`, `banach_picard_neg_id_not_asymptotically_regular`,
  `forward_euler_id_sub_eq`, `krasnoselskiiMann_one_sub_succ`,
  `anchored_implicit_step_iff_halpern_step`, `tendsto_zero_and_not_summable_iff_isHalpernStepSeq`.
- `\label{lem:numT}`, `\label{numT:bound:ite}`, `\label{numT:bound:oper}`, `\label{numT:inq}`:
  `halpern_norm_sub_le_initAnchorBound`, `halpern_norm_apply_sub_anchor_le`,
  `halpern_norm_sub_anchor_le`, `halpern_half_norm_sub_sq_succ_le`.
- `\label{prop:numT}`, `\label{prop:numT:rate}`, `\label{numT:vel}`, `\label{numT:opn}`,
  `\label{prop:numT:conv}`: `halpern_vel_le_initAnchorBound`,
  `halpern_residual_succ_le_initAnchorBound`, `halpern_vel_le_infAnchorBound`,
  `halpern_residual_succ_le_infAnchorBound`, `maxInfDistBound_self_eq_infDist`,
  `infAnchorBound_self_eq_infDist`, `halpern_vel_maxInfDistBound_counterexample`,
  `halpern_tendsto_nearestPointProj_of_Icc`,
  `halpern_tendsto_nearestPointProj_of_tendsto_residual_zero`.
- `\label{thm:Halpern-sc}`, `\label{alpha-BV}`, `\label{alpha-lim}`, `\label{rem44}`:
  `halpern_tendsto_residual_zero_and_nearestPointProj_of_Icc_summable_diff`,
  `halpern_tendsto_residual_zero_and_nearestPointProj`,
  `halpern_bv_and_rel_diff_incomparable`.
- `\label{thm:algo:0<q<1}`: `isHalpernStepSeq_rpow`, `halpern_rpow_rates_and_tendsto`.
- `\label{thm:algo:q=1}`, `\label{alpha=2:pre}`, `\label{rem47}`:
  `halpern_lieder_vel_sq_le`, `halpern_lieder_self_vel_sq_le`, `isHalpernStepSeq_inv_linear`,
  `halpern_inv_linear_rates_and_tendsto`.

See `README.md#formalization-notes` for notes on Proposition 4.2 and Theorem 4.6
(`infAnchorBound` vs. `maxInfDistBound` and `halpern_vel_maxInfDistBound_counterexample`).
-/

public section

namespace Papers.arxiv_2406_00852

open Asymptotics Bornology Filter Finset Function MonotoneEquation MonotoneOperator Set
open scoped Topology InnerProductSpace NNReal

/-! ### Section 4.1: Fixed-Point Formulation and Discretizations -/

section FixedPointFormulation

/-- Identification of the fixed-point set $\mathrm{Fix}\,T$ with the zero set
$\mathrm{zer}(\mathrm{Id} - T)$. -/
theorem fixedPoints_eq_zeroSet_id_sub {E : Type*} [AddGroup E] (T : E → E) :
    Function.fixedPoints T = MonotoneEquation.zeroSet (fun x ↦ x - T x) := by
  ext x
  change T x = x ↔ x ∈ MonotoneEquation.zeroSet (fun y ↦ y - T y)
  rw [MonotoneEquation.mem_zeroSet_iff, sub_eq_zero, eq_comm]

/-- For every $1$-Lipschitz operator $T$ on a real inner product space, $\mathrm{Id} - T$ is
$(1/2)$-cocoercive:
$\frac{1}{2}\|(x - T x) - (y - T y)\|^2 \le \langle (x - T x) - (y - T y), x - y \rangle$. -/
theorem isCocoercive_one_half_id_sub_of_lipschitzWith_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}
    (hT : LipschitzWith 1 T) : IsCocoercive (1 / 2 : ℝ) (fun x ↦ x - T x) := by
  rw [isCocoercive_iff]
  intro x y
  set u : H := x - y
  set d : H := (x - T x) - (y - T y)
  have hsub : T x - T y = u - d := by dsimp [u, d]; abel
  have hT_le : ‖T x - T y‖ ≤ ‖u‖ := by simpa [u, dist_eq_norm] using hT.dist_le_mul x y
  have hsq : ‖T x - T y‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT_le 2
  rw [hsub, norm_sub_sq_real, real_inner_comm d u] at hsq
  linarith

/-- For every $1$-Lipschitz operator $T$ on a real inner product space, $\mathrm{Id} - T$ is a
monotone operator. -/
theorem isMonotoneOperator_id_sub_of_lipschitzWith_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}
    (hT : LipschitzWith 1 T) : IsMonotoneOperator (fun x ↦ x - T x) :=
  (isCocoercive_one_half_id_sub_of_lipschitzWith_one hT).isMonotoneOperator (by norm_num)

/-- For every $1$-Lipschitz operator $T$ on a seminormed group, $\mathrm{Id} - T$ is continuous. -/
theorem continuous_id_sub_of_lipschitzWith_one {E : Type*} [SeminormedAddCommGroup E] {T : E → E}
    (hT : LipschitzWith 1 T) : Continuous (fun x ↦ x - T x) :=
  continuous_id.sub hT.continuous

/-- For the nonexpansive reflection $T = -\mathrm{Id}$, every Banach–Picard iterate
$x_k = T^k(x_0)$ has constant fixed-point residual norm $\|x_k - T(x_k)\| = 2 \|x_0\|$. -/
theorem norm_iterate_neg_id_residual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (k : ℕ) :
    ‖((fun x : E ↦ -x)^[k] x₀) - (-((fun x : E ↦ -x)^[k] x₀))‖ = 2 * ‖x₀‖ := by
  have hnorm_iter : ∀ n : ℕ, ‖(fun x : E ↦ -x)^[n] x₀‖ = ‖x₀‖ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', norm_neg, ih]
  have htwo : ((fun x : E ↦ -x)^[k] x₀) - (-((fun x : E ↦ -x)^[k] x₀)) =
      (2 : ℝ) • ((fun x : E ↦ -x)^[k] x₀) := by rw [sub_neg_eq_add, ← two_smul ℝ]
  rw [htwo, norm_smul, Real.norm_of_nonneg zero_le_two, hnorm_iter k]

/-- Failure of asymptotic regularity for Banach–Picard iteration on the $1$-Lipschitz operator
$T = -\mathrm{Id}$ starting from $x_0 \ne 0$: $x_k - T(x_k)$ does not converge to $0$. -/
theorem banach_picard_neg_id_not_asymptotically_regular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E} (hx₀ : x₀ ≠ 0) :
    LipschitzWith 1 (fun x : E ↦ -x) ∧
      ¬ Tendsto (fun k : ℕ ↦ ((fun x : E ↦ -x)^[k] x₀) - (-((fun x : E ↦ -x)^[k] x₀)))
          atTop (𝓝 0) := by
  refine ⟨lipschitzWith_one_neg_id, fun hlim ↦ ?_⟩
  have hnorm : Tendsto
      (fun k : ℕ ↦ ‖((fun x : E ↦ -x)^[k] x₀) - (-((fun x : E ↦ -x)^[k] x₀))‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hlim
  simp only [norm_iterate_neg_id_residual] at hnorm
  have heq : 2 * ‖x₀‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
  exact hx₀ (norm_eq_zero.mp (by linarith))

/-- Explicit forward-Euler discretization identity for $\dot{x} + (\mathrm{Id} - T)(x) = 0$:
$x - h(x - T(x)) = (1 - h) x + h T(x)$. -/
theorem forward_euler_id_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (h : ℝ) (x : E) :
    x - h • (x - T x) = (1 - h) • x + h • T x := by
  rw [sub_smul, one_smul, smul_sub]; abel

/-- Connection between `krasnoselskiiMann T (fun k ↦ 1 - α k) x₀` and the convex-combination form
$x_{k+1} = \alpha_k x_k + (1 - \alpha_k) T(x_k)$. -/
theorem krasnoselskiiMann_one_sub_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (α : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    krasnoselskiiMann T (fun n ↦ 1 - α n) x₀ (k + 1) =
      α k • krasnoselskiiMann T (fun n ↦ 1 - α n) x₀ k +
        (1 - α k) • T (krasnoselskiiMann T (fun n ↦ 1 - α n) x₀ k) := by
  rw [krasnoselskiiMann_succ, sub_sub_cancel]

/-- Equivalence between the unit-step semi-implicit discretization
$x_{k+1} - x_k + (x_k - T(x_k)) + \varepsilon_k (x_{k+1} - v) = 0$ of the anchored Tikhonov flow
and the Halpern update $x_{k+1} = \frac{\varepsilon_k}{1 + \varepsilon_k} v +
\frac{1}{1 + \varepsilon_k} T(x_k)$ for $1 + \varepsilon_k > 0$. -/
theorem anchored_implicit_step_iff_halpern_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : E → E} {v x xNext : E} {ε : ℝ} (hε : 0 < 1 + ε) :
    xNext - x + (x - T x) + ε • (xNext - v) = 0 ↔
      xNext = (ε / (1 + ε)) • v + (1 - ε / (1 + ε)) • T x := by
  have hne : 1 + ε ≠ 0 := hε.ne'
  have h1 : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp [hne]; ring
  rw [h1]
  have lhs_eq : xNext - x + (x - T x) + ε • (xNext - v) =
      (1 + ε) • xNext - (ε • v + T x) := by
    rw [add_smul, one_smul, smul_sub]; abel
  rw [lhs_eq, sub_eq_zero]
  constructor
  · intro h
    have hdiv := congrArg ((1 + ε)⁻¹ • ·) h
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_add, smul_smul] at hdiv
    simpa [div_eq_inv_mul, mul_comm] using hdiv
  · intro h
    rw [h, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_one_div_cancel hne, one_smul]

/-- Bijection between the discrete Tikhonov regularization conditions
$\lim_{k \to +\infty} \varepsilon_k = 0$, $\sum_{k=0}^{+\infty} \varepsilon_k = +\infty$ on a
positive sequence $\varepsilon_k > 0$ and the Halpern step-size condition `IsHalpernStepSeq` on
$\alpha_k = \frac{\varepsilon_k}{1 + \varepsilon_k}$. -/
theorem tendsto_zero_and_not_summable_iff_isHalpernStepSeq {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) :
    (Tendsto ε atTop (𝓝 0) ∧ ¬ Summable ε) ↔
      IsHalpernStepSeq (fun k ↦ ε k / (1 + ε k)) := by
  set α : ℕ → ℝ := fun k ↦ ε k / (1 + ε k)
  have h1ε_pos : ∀ k, 0 < 1 + ε k := fun k ↦ by linarith [hε k]
  have hα_Ioo : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
    ⟨div_pos (hε k) (h1ε_pos k), (div_lt_one (h1ε_pos k)).mpr (by linarith [hε k])⟩
  have hα_le : ∀ k, α k ≤ ε k := fun k ↦
    div_le_self (hε k).le (by linarith [hε k])
  rw [isHalpernStepSeq_iff_not_summable]
  constructor
  · rintro ⟨hlim, hnsum⟩
    have hα_lim : Tendsto α atTop (𝓝 0) := by
      have hden : Tendsto (fun k ↦ 1 + ε k) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hlim
      simpa [α, Pi.div_def] using hlim.div hden (by norm_num)
    refine ⟨hα_Ioo, hα_lim, fun hsum_α ↦ hnsum ?_⟩
    have hev : ∀ᶠ k in atTop, ε k ≤ 2 * α k := by
      filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one)] with k hk
      dsimp [α]
      rw [← mul_div_assoc, le_div_iff₀ (h1ε_pos k)]
      nlinarith [hε k]
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact (summable_nat_add_iff N).mp <|
      Summable.of_nonneg_of_le (fun k ↦ (hε (k + N)).le)
        (fun k ↦ hN (k + N) (Nat.le_add_left N k))
        (((summable_nat_add_iff N).mpr hsum_α).mul_left 2)
  · rintro ⟨_, hα_lim, hnsum_α⟩
    have hε_eq : ∀ k, ε k = α k / (1 - α k) := fun k ↦ by
      dsimp [α]; have := (h1ε_pos k).ne'; field_simp; ring
    have hlim : Tendsto ε atTop (𝓝 0) := by
      have hden : Tendsto (fun k ↦ 1 - α k) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hα_lim
      have hdiv := hα_lim.div hden (by norm_num)
      simpa [Pi.div_def, ← hε_eq] using hdiv
    refine ⟨hlim, fun hsum_ε ↦ hnsum_α ?_⟩
    exact Summable.of_nonneg_of_le (fun k ↦ (hα_Ioo k).1.le) hα_le hsum_ε

end FixedPointFormulation

/-! ### Section 4.2: Convergence and Explicit Rates of the Halpern Iteration -/

section HalpernConvergence

/-- Uniform iterate bound $\|x_k - \xi\| \le D_0(x_0, v, \xi)$ for the Halpern iteration of a
$1$-Lipschitz operator $T$ with step sizes $\alpha_k \in [0, 1]$ and $\xi \in \mathrm{Fix}\,T$. -/
theorem halpern_norm_sub_le_initAnchorBound
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E}
    (hT : LipschitzWith 1 T) (v : E) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : E) {ξ : E} (hξ : ξ ∈ Function.fixedPoints T) (k : ℕ) :
    ‖halpernIter T v α x₀ k - ξ‖ ≤ initAnchorBound x₀ v ξ := by
  induction k with
  | zero => exact norm_sub_left_le_initAnchorBound x₀ v ξ
  | succ m ih =>
    obtain ⟨hα0, hα1⟩ := hα m
    have hsub : halpernIter T v α x₀ (m + 1) - ξ =
        α m • (v - ξ) + (1 - α m) • (T (halpernIter T v α x₀ m) - ξ) := by
      rw [halpernIter_succ]; module
    have hT_le : ‖T (halpernIter T v α x₀ m) - ξ‖ ≤ ‖halpernIter T v α x₀ m - ξ‖ :=
      hT.isQuasiNonexpansive _ ξ hξ
    calc ‖halpernIter T v α x₀ (m + 1) - ξ‖
        ≤ ‖α m • (v - ξ)‖ + ‖(1 - α m) • (T (halpernIter T v α x₀ m) - ξ)‖ := by
          rw [hsub]; exact norm_add_le _ _
      _ = α m * ‖v - ξ‖ + (1 - α m) * ‖T (halpernIter T v α x₀ m) - ξ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα0,
            Real.norm_of_nonneg (sub_nonneg.mpr hα1)]
      _ ≤ α m * initAnchorBound x₀ v ξ + (1 - α m) * initAnchorBound x₀ v ξ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_sub_right_le_initAnchorBound x₀ v ξ) hα0)
            (mul_le_mul_of_nonneg_left (hT_le.trans ih) (sub_nonneg.mpr hα1))
      _ = initAnchorBound x₀ v ξ := by ring

/-- Uniform operator-anchor bound $\|T(x_k) - v\| \le 2 D_0(x_0, v, \xi)$ along the Halpern
iteration of a $1$-Lipschitz operator $T$. -/
theorem halpern_norm_apply_sub_anchor_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E}
    (hT : LipschitzWith 1 T) (v : E) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : E) {ξ : E} (hξ : ξ ∈ Function.fixedPoints T) (k : ℕ) :
    ‖T (halpernIter T v α x₀ k) - v‖ ≤ 2 * initAnchorBound x₀ v ξ := by
  have hT_le : ‖T (halpernIter T v α x₀ k) - ξ‖ ≤ ‖halpernIter T v α x₀ k - ξ‖ :=
    hT.isQuasiNonexpansive _ ξ hξ
  calc ‖T (halpernIter T v α x₀ k) - v‖
      = ‖(T (halpernIter T v α x₀ k) - ξ) - (v - ξ)‖ := by congr 1; abel
    _ ≤ ‖T (halpernIter T v α x₀ k) - ξ‖ + ‖v - ξ‖ := norm_sub_le _ _
    _ ≤ initAnchorBound x₀ v ξ + initAnchorBound x₀ v ξ :=
        add_le_add (hT_le.trans (halpern_norm_sub_le_initAnchorBound hT v hα x₀ hξ k))
          (norm_sub_right_le_initAnchorBound x₀ v ξ)
    _ = 2 * initAnchorBound x₀ v ξ := by ring

/-- Uniform iterate-anchor bound $\|x_k - v\| \le 2 D_0(x_0, v, \xi)$ along the Halpern iteration
of a $1$-Lipschitz operator $T$. -/
theorem halpern_norm_sub_anchor_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E}
    (hT : LipschitzWith 1 T) (v : E) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : E) {ξ : E} (hξ : ξ ∈ Function.fixedPoints T) (k : ℕ) :
    ‖halpernIter T v α x₀ k - v‖ ≤ 2 * initAnchorBound x₀ v ξ := by
  calc ‖halpernIter T v α x₀ k - v‖
      = ‖(halpernIter T v α x₀ k - ξ) - (v - ξ)‖ := by congr 1; abel
    _ ≤ ‖halpernIter T v α x₀ k - ξ‖ + ‖v - ξ‖ := norm_sub_le _ _
    _ ≤ initAnchorBound x₀ v ξ + initAnchorBound x₀ v ξ :=
        add_le_add (halpern_norm_sub_le_initAnchorBound hT v hα x₀ hξ k)
          (norm_sub_right_le_initAnchorBound x₀ v ξ)
    _ = 2 * initAnchorBound x₀ v ξ := by ring

/-- One-step squared-norm Lyapunov inequality for the Halpern iteration of a $1$-Lipschitz operator
$T$ on a real inner product space:
$\frac{1}{2}\|x_{k+1} - \xi\|^2 \le \frac{1}{2}(1 - \alpha_k)\|x_k - \xi\|^2 +
\alpha_k \langle x_k - \xi, v - \xi \rangle +
\alpha_k D_0(x_0, v, \xi)(\frac{3}{2} D_0(x_0, v, \xi)\alpha_k + \|x_k - T(x_k)\|)$. -/
theorem halpern_half_norm_sub_sq_succ_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}
    (hT : LipschitzWith 1 T) (v : H) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : H) {ξ : H} (hξ : ξ ∈ Function.fixedPoints T) (k : ℕ) :
    ‖halpernIter T v α x₀ (k + 1) - ξ‖ ^ 2 / 2 ≤
      (1 - α k) * (‖halpernIter T v α x₀ k - ξ‖ ^ 2 / 2) +
        α k * ⟪halpernIter T v α x₀ k - ξ, v - ξ⟫_ℝ +
        α k * initAnchorBound x₀ v ξ *
          ((3 / 2 : ℝ) * initAnchorBound x₀ v ξ * α k +
            ‖halpernIter T v α x₀ k - T (halpernIter T v α x₀ k)‖) := by
  set x : ℕ → H := halpernIter T v α x₀
  set D : ℝ := initAnchorBound x₀ v ξ
  obtain ⟨hα0, hα1⟩ := hα k
  have h1α : 0 ≤ 1 - α k := sub_nonneg.mpr hα1
  have hD_nn : 0 ≤ D := initAnchorBound_nonneg x₀ v ξ
  have hx_le : ‖x k - ξ‖ ≤ D := halpern_norm_sub_le_initAnchorBound hT v hα x₀ hξ k
  have hv_le : ‖v - ξ‖ ≤ D := norm_sub_right_le_initAnchorBound x₀ v ξ
  have hsub : x (k + 1) - ξ = α k • (v - ξ) + (1 - α k) • (T (x k) - ξ) := by
    change α k • v + (1 - α k) • T (x k) - ξ = _; module
  have hexp : ‖x (k + 1) - ξ‖ ^ 2 / 2 =
      (1 - α k) ^ 2 * ‖T (x k) - ξ‖ ^ 2 / 2 + α k * ⟪x k - ξ, v - ξ⟫_ℝ -
        α k ^ 2 * ⟪x k - ξ, v - ξ⟫_ℝ -
        (1 - α k) * α k * ⟪x k - T (x k), v - ξ⟫_ℝ + α k ^ 2 * ‖v - ξ‖ ^ 2 / 2 := by
    have hinner : ⟪T (x k) - ξ, v - ξ⟫_ℝ = ⟪x k - ξ, v - ξ⟫_ℝ - ⟪x k - T (x k), v - ξ⟫_ℝ := by
      rw [← inner_sub_left, show (x k - ξ) - (x k - T (x k)) = T (x k) - ξ by abel]
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hα0,
      Real.norm_of_nonneg h1α, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (T (x k) - ξ) (v - ξ), hinner]
    ring
  have h1 : (1 - α k) ^ 2 * ‖T (x k) - ξ‖ ^ 2 / 2 ≤ (1 - α k) * (‖x k - ξ‖ ^ 2 / 2) := by
    have hT_sq : ‖T (x k) - ξ‖ ^ 2 ≤ ‖x k - ξ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hT.isQuasiNonexpansive (x k) ξ hξ) 2
    have : (1 - α k) ^ 2 ≤ 1 - α k := by nlinarith
    calc (1 - α k) ^ 2 * ‖T (x k) - ξ‖ ^ 2 / 2
        ≤ (1 - α k) * ‖T (x k) - ξ‖ ^ 2 / 2 := by nlinarith [sq_nonneg ‖T (x k) - ξ‖]
      _ ≤ (1 - α k) * (‖x k - ξ‖ ^ 2 / 2) := by nlinarith
  have h2 : -(α k ^ 2 * ⟪x k - ξ, v - ξ⟫_ℝ) ≤ α k ^ 2 * D ^ 2 := by
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (x k - ξ) (v - ξ))
    have hmul := mul_le_mul hx_le hv_le (norm_nonneg _) hD_nn
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : -⟪x k - ξ, v - ξ⟫_ℝ ≤ D ^ 2)
      (sq_nonneg (α k))]
  have h5 : -((1 - α k) * α k * ⟪x k - T (x k), v - ξ⟫_ℝ) ≤ α k * ‖x k - T (x k)‖ * D := by
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (x k - T (x k)) (v - ξ))
    have h4 : -⟪x k - T (x k), v - ξ⟫_ℝ ≤ ‖x k - T (x k)‖ * D := by
      linarith [mul_le_mul_of_nonneg_left hv_le (norm_nonneg (x k - T (x k)))]
    have hmul := mul_le_mul_of_nonneg_left h4 (mul_nonneg h1α hα0)
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : (1 - α k) * α k ≤ α k)
      (mul_nonneg (norm_nonneg (x k - T (x k))) hD_nn)]
  have h6 : α k ^ 2 * ‖v - ξ‖ ^ 2 / 2 ≤ α k ^ 2 * D ^ 2 / 2 := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_le 2)
      (sq_nonneg (α k))]
  rw [hexp]; linarith

/-- Pointwise discrete velocity recurrence for the Halpern iteration with constant
$2 D_0(x_0, v, \xi)$ for $\xi \in \mathrm{Fix}\,T$ and $k \ge 1$. -/
theorem halpern_vel_le_initAnchorBound
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E}
    (hT : LipschitzWith 1 T) (v : E) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : E) {ξ : E} (hξ : ξ ∈ Function.fixedPoints T) {k : ℕ} (hk : 1 ≤ k) :
    ‖halpernIter T v α x₀ (k + 1) - halpernIter T v α x₀ k‖ ≤
      (1 - α k) * ‖halpernIter T v α x₀ k - halpernIter T v α x₀ (k - 1)‖ +
        2 * initAnchorBound x₀ v ξ * |α k - α (k - 1)| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  set x : ℕ → E := halpernIter T v α x₀
  have h1α : 0 ≤ 1 - α (m + 1) := sub_nonneg.mpr (hα (m + 1)).2
  have hdecomp : x (m + 2) - x (m + 1) =
      (1 - α (m + 1)) • (T (x (m + 1)) - T (x m)) + (α (m + 1) - α m) • (v - T (x m)) := by
    change (α (m + 1) • v + (1 - α (m + 1)) • T (x (m + 1))) -
      (α m • v + (1 - α m) • T (x m)) = _; module
  have hTlip : ‖T (x (m + 1)) - T (x m)‖ ≤ ‖x (m + 1) - x m‖ := by
    simpa [dist_eq_norm] using hT.dist_le_mul (x (m + 1)) (x m)
  have hvT : ‖v - T (x m)‖ ≤ 2 * initAnchorBound x₀ v ξ := by
    rw [norm_sub_rev]; exact halpern_norm_apply_sub_anchor_le hT v hα x₀ hξ m
  calc ‖x (m + 2) - x (m + 1)‖
      ≤ ‖(1 - α (m + 1)) • (T (x (m + 1)) - T (x m))‖ +
          ‖(α (m + 1) - α m) • (v - T (x m))‖ := by rw [hdecomp]; exact norm_add_le _ _
    _ = (1 - α (m + 1)) * ‖T (x (m + 1)) - T (x m)‖ + |α (m + 1) - α m| * ‖v - T (x m)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α, Real.norm_eq_abs]
    _ ≤ (1 - α (m + 1)) * ‖x (m + 1) - x m‖ +
          |α (m + 1) - α m| * (2 * initAnchorBound x₀ v ξ) :=
        add_le_add (mul_le_mul_of_nonneg_left hTlip h1α)
          (mul_le_mul_of_nonneg_left hvT (abs_nonneg _))
    _ = (1 - α (m + 1)) * ‖x (m + 1) - x m‖ +
          2 * initAnchorBound x₀ v ξ * |α (m + 1) - α m| := by ring

/-- Pointwise fixed-point residual bound for the Halpern iteration with constant
$2 D_0(x_0, v, \xi)$ for $\xi \in \mathrm{Fix}\,T$:
$\|x_{k+1} - T(x_{k+1})\| \le (1 - \alpha_k)\|x_{k+1} - x_k\| + 2 D_0(x_0, v, \xi) \alpha_k$. -/
theorem halpern_residual_succ_le_initAnchorBound
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E}
    (hT : LipschitzWith 1 T) (v : E) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : E) {ξ : E} (hξ : ξ ∈ Function.fixedPoints T) (k : ℕ) :
    ‖halpernIter T v α x₀ (k + 1) - T (halpernIter T v α x₀ (k + 1))‖ ≤
      (1 - α k) * ‖halpernIter T v α x₀ (k + 1) - halpernIter T v α x₀ k‖ +
        2 * initAnchorBound x₀ v ξ * α k := by
  set x : ℕ → E := halpernIter T v α x₀
  obtain ⟨hα0, hα1⟩ := hα k
  have h1α : 0 ≤ 1 - α k := sub_nonneg.mpr hα1
  have hdecomp : x (k + 1) - T (x (k + 1)) =
      (1 - α k) • (T (x k) - T (x (k + 1))) + α k • (v - T (x (k + 1))) := by
    change α k • v + (1 - α k) • T (x k) - T (x (k + 1)) = _; module
  have hTlip : ‖T (x k) - T (x (k + 1))‖ ≤ ‖x (k + 1) - x k‖ := by
    rw [norm_sub_rev (x (k + 1)) (x k)]
    simpa [dist_eq_norm] using hT.dist_le_mul (x k) (x (k + 1))
  have hvT : ‖v - T (x (k + 1))‖ ≤ 2 * initAnchorBound x₀ v ξ := by
    rw [norm_sub_rev]; exact halpern_norm_apply_sub_anchor_le hT v hα x₀ hξ (k + 1)
  calc ‖x (k + 1) - T (x (k + 1))‖
      ≤ ‖(1 - α k) • (T (x k) - T (x (k + 1)))‖ + ‖α k • (v - T (x (k + 1)))‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = (1 - α k) * ‖T (x k) - T (x (k + 1))‖ + α k * ‖v - T (x (k + 1))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α, Real.norm_of_nonneg hα0]
    _ ≤ (1 - α k) * ‖x (k + 1) - x k‖ + α k * (2 * initAnchorBound x₀ v ξ) :=
        add_le_add (mul_le_mul_of_nonneg_left hTlip h1α) (mul_le_mul_of_nonneg_left hvT hα0)
    _ = (1 - α k) * ‖x (k + 1) - x k‖ + 2 * initAnchorBound x₀ v ξ * α k := by ring

private lemma le_add_two_mul_infAnchorBound
    {E : Type*} [SeminormedAddCommGroup E] {S : Set E} (hne : S.Nonempty) (x₀ v : E)
    {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ ξ ∈ S, a ≤ b + 2 * initAnchorBound x₀ v ξ * c) :
    a ≤ b + 2 * infAnchorBound S x₀ v * c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨ξ, hξ⟩ := hne; simpa using h ξ hξ
  · have : Nonempty S := hne.to_subtype
    have h2c : 0 < 2 * c := by positivity
    have hdiv : (a - b) / (2 * c) ≤ infAnchorBound S x₀ v := by
      rw [infAnchorBound_apply]
      exact le_ciInf fun ξ ↦ (div_le_iff₀ h2c).mpr (by linarith [h ξ.1 ξ.2])
    linarith [(div_le_iff₀ h2c).mp hdiv]

/-- Infimized discrete velocity recurrence for the Halpern iteration with optimal anchor-initial
constant `infAnchorBound (Function.fixedPoints T) x₀ v` for $k \ge 1$. -/
theorem halpern_vel_le_infAnchorBound
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty)
    (v : E) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    ‖halpernIter T v α x₀ (k + 1) - halpernIter T v α x₀ k‖ ≤
      (1 - α k) * ‖halpernIter T v α x₀ k - halpernIter T v α x₀ (k - 1)‖ +
        2 * infAnchorBound (Function.fixedPoints T) x₀ v * |α k - α (k - 1)| :=
  le_add_two_mul_infAnchorBound hne x₀ v (abs_nonneg _)
    fun _ hξ ↦ halpern_vel_le_initAnchorBound hT v hα x₀ hξ hk

/-- Infimized fixed-point residual bound for the Halpern iteration with constant
`infAnchorBound (Function.fixedPoints T) x₀ v`. -/
theorem halpern_residual_succ_le_infAnchorBound
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty)
    (v : E) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (x₀ : E) (k : ℕ) :
    ‖halpernIter T v α x₀ (k + 1) - T (halpernIter T v α x₀ (k + 1))‖ ≤
      (1 - α k) * ‖halpernIter T v α x₀ (k + 1) - halpernIter T v α x₀ k‖ +
        2 * infAnchorBound (Function.fixedPoints T) x₀ v * α k :=
  le_add_two_mul_infAnchorBound hne x₀ v (hα k).1
    fun _ hξ ↦ halpern_residual_succ_le_initAnchorBound hT v hα x₀ hξ k

/-- When the anchor coincides with the initial point ($v = x_0$), `maxInfDistBound S x₀ x₀`
reduces to $\mathrm{dist}(x_0, S)$. -/
theorem maxInfDistBound_self_eq_infDist {E : Type*} [SeminormedAddCommGroup E]
    (S : Set E) (x₀ : E) : maxInfDistBound S x₀ x₀ = Metric.infDist x₀ S := by
  simp [maxInfDistBound_apply]

/-- When the anchor coincides with the initial point ($v = x_0$), `infAnchorBound S x₀ x₀`
reduces to $\mathrm{dist}(x_0, S)$. -/
theorem infAnchorBound_self_eq_infDist {E : Type*} [SeminormedAddCommGroup E]
    (S : Set E) (x₀ : E) : infAnchorBound S x₀ x₀ = Metric.infDist x₀ S := by
  rw [infAnchorBound_apply, Metric.infDist_eq_iInf]
  congr 1; ext ξ; simp [dist_eq_norm]

private lemma not_summable_one_div_nat_add {c : ℝ} (hc : 0 < c) :
    ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + c)) := by
  intro hsum
  obtain ⟨N, hN⟩ := exists_nat_ge c
  have hle : ∀ k : ℕ, ((k + (N + 1) : ℕ) : ℝ)⁻¹ ≤ 1 / ((k : ℝ) + c) := fun k ↦ by
    rw [one_div]; exact inv_anti₀ (by positivity) (by push_cast; linarith)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (N + 1)).mp
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum))

/-- Counterexample on $\mathbb{R}$ refuting both the discrete velocity recurrence and Lieder's
$\alpha = 2$ non-asymptotic velocity bound when `infAnchorBound` is replaced by `maxInfDistBound`:
for $T(x) = \max\{-1, \min\{1, x\}\}$ ($\mathrm{Fix}\,T = [-1, 1]$), $x_0 = 1 \in \mathrm{Fix}\,T$,
and $v = -1 \in \mathrm{Fix}\,T$, one has `maxInfDistBound (Function.fixedPoints T) x₀ v = 0`, yet
both bounds fail at $k = 1$ for valid `IsHalpernStepSeq` schedules. -/
theorem halpern_vel_maxInfDistBound_counterexample :
    let T : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
    let x₀ : ℝ := 1
    let v : ℝ := -1
    let α₁ : ℕ → ℝ := fun k ↦ match k with
      | 0 => 1 / 10
      | 1 => 9 / 10
      | m + 2 => 1 / ((m : ℝ) + 4)
    let α₂ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    LipschitzWith 1 T ∧ (Function.fixedPoints T).Nonempty ∧
      maxInfDistBound (Function.fixedPoints T) x₀ v = 0 ∧
      IsHalpernStepSeq α₁ ∧
      ¬ (‖halpernIter T v α₁ x₀ 2 - halpernIter T v α₁ x₀ 1‖ ≤
          (1 - α₁ 1) * ‖halpernIter T v α₁ x₀ 1 - halpernIter T v α₁ x₀ 0‖ +
            2 * maxInfDistBound (Function.fixedPoints T) x₀ v * |α₁ 1 - α₁ 0|) ∧
      IsHalpernStepSeq α₂ ∧
      ¬ (((1 : ℝ) + 2) ^ 2 * ‖halpernIter T v α₂ x₀ 2 - halpernIter T v α₂ x₀ 1‖ ^ 2 ≤
          (2 * (6 + Real.pi ^ 2) / 3) * maxInfDistBound (Function.fixedPoints T) x₀ v ^ 2 +
            ‖v + T x₀ - (2 : ℝ) • x₀‖ ^ 2 - ‖T x₀ - v‖ ^ 2) := by
  intro T x₀ v α₁ α₂
  have hT_lip : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, T]
    calc |max (-1) (min 1 x) - max (-1) (min 1 y)|
        ≤ max |(-1 : ℝ) - (-1)| |min 1 x - min 1 y| := abs_max_sub_max_le_max _ _ _ _
      _ = |min 1 x - min 1 y| := by simp
      _ ≤ max |(1 : ℝ) - 1| |x - y| := abs_min_sub_min_le_max _ _ _ _
      _ = |x - y| := by simp
  have hx₀_fix : x₀ ∈ Function.fixedPoints T := by change max (-1 : ℝ) (min 1 1) = 1; norm_num
  have hv_fix : v ∈ Function.fixedPoints T := by change max (-1 : ℝ) (min 1 (-1)) = -1; norm_num
  have hmax_zero : maxInfDistBound (Function.fixedPoints T) x₀ v = 0 := by
    rw [maxInfDistBound_apply, Metric.infDist_zero_of_mem hx₀_fix,
      Metric.infDist_zero_of_mem hv_fix, max_self]
  have hinv_tendsto : ∀ c : ℝ, Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + c)) atTop (𝓝 0) :=
    fun c ↦ tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hα₂_halp : IsHalpernStepSeq α₂ := isHalpernStepSeq_iff_not_summable.mpr
    ⟨fun k ↦ ⟨by dsimp [α₂]; positivity,
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩,
      hinv_tendsto 2, not_summable_one_div_nat_add two_pos⟩
  have hα₁_halp : IsHalpernStepSeq α₁ := by
    rw [isHalpernStepSeq_iff_not_summable]
    refine ⟨fun k ↦ ?_, (tendsto_add_atTop_iff_nat 2).mp (hinv_tendsto 4),
      (summable_nat_add_iff 2).not.mp (not_summable_one_div_nat_add (by norm_num))⟩
    match k with
    | 0 => dsimp [α₁]; constructor <;> norm_num
    | 1 => dsimp [α₁]; constructor <;> norm_num
    | m + 2 =>
      dsimp [α₁]
      exact ⟨by positivity,
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  have hx₁_eval : halpernIter T v α₁ x₀ 0 = 1 ∧ halpernIter T v α₁ x₀ 1 = 4 / 5 ∧
      halpernIter T v α₁ x₀ 2 = -41 / 50 := by
    have h1 : halpernIter T v α₁ x₀ 1 = 4 / 5 := by
      rw [halpernIter_succ, halpernIter_zero, hx₀_fix]; dsimp [α₁, v]; norm_num
    have h2 : halpernIter T v α₁ x₀ 2 = -41 / 50 := by
      rw [halpernIter_succ, h1, show T (4 / 5) = 4 / 5 by dsimp [T]; norm_num]
      dsimp [α₁, v]; norm_num
    exact ⟨rfl, h1, h2⟩
  have hx₂_eval : halpernIter T v α₂ x₀ 1 = 0 ∧ halpernIter T v α₂ x₀ 2 = -1 / 3 := by
    have h1 : halpernIter T v α₂ x₀ 1 = 0 := by
      rw [halpernIter_succ, halpernIter_zero, hx₀_fix]; dsimp [α₂, v]; norm_num
    have h2 : halpernIter T v α₂ x₀ 2 = -1 / 3 := by
      rw [halpernIter_succ, h1, show T 0 = 0 by dsimp [T]; norm_num]; dsimp [α₂, v]; norm_num
    exact ⟨h1, h2⟩
  refine ⟨hT_lip, ⟨x₀, hx₀_fix⟩, hmax_zero, hα₁_halp, ?_, hα₂_halp, ?_⟩
  · rw [hx₁_eval.1, hx₁_eval.2.1, hx₁_eval.2.2, hmax_zero]; dsimp [α₁]; norm_num
  · have hTx₀ : T x₀ = 1 := hx₀_fix
    rw [hx₂_eval.1, hx₂_eval.2, hmax_zero, hTx₀]; dsimp [x₀, v]; norm_num

/-- **Strong convergence of the Halpern iteration under asymptotic regularity** for
$\alpha_k \in [0, 1]$ with $\alpha_k \to 0$ and $\sum_{k=0}^\infty \alpha_k = +\infty$:
if $T$ is $1$-Lipschitz with $\mathrm{Fix}\,T \ne \emptyset$ and $\|x_k - T(x_k)\| \to 0$,
then `halpernIter T v α x₀` converges strongly to $\pi_{\mathrm{Fix}\,T}(v)$. -/
theorem halpern_tendsto_nearestPointProj_of_Icc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty) (v : H)
    {α : ℕ → ℝ} (hα_Icc : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : ¬ Summable α) (x₀ : H)
    (hres : Tendsto (fun k ↦ ‖halpernIter T v α x₀ k - T (halpernIter T v α x₀ k)‖)
      atTop (𝓝 0)) :
    Tendsto (halpernIter T v α x₀) atTop
      (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  set x : ℕ → H := halpernIter T v α x₀
  set ξStar : H := Metric.nearestPointProj (Function.fixedPoints T) v
  have hξ_mem : ξStar ∈ Function.fixedPoints T := nearestPointProj_fixedPoints_mem hT hne v
  set D : ℝ := initAnchorBound x₀ v ξStar
  have hD_nn : 0 ≤ D := initAnchorBound_nonneg x₀ v ξStar
  have hx_bd : ∀ k, ‖x k - ξStar‖ ≤ D :=
    halpern_norm_sub_le_initAnchorBound hT v hα_Icc x₀ hξ_mem
  have hrange_bd : Bornology.IsBounded (Set.range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨D + ‖ξStar‖, fun _ ⟨k, hk⟩ ↦ by
      rw [← hk, show x k = (x k - ξStar) + ξStar by abel]
      exact (norm_add_le _ _).trans (add_le_add (hx_bd k) le_rfl)⟩
  let s : ℕ → ℝ := fun k ↦ ⟪x k - ξStar, v - ξStar⟫_ℝ
  have hs_abs : ∀ k, |s k| ≤ D * ‖v - ξStar‖ := fun k ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx_bd k) (norm_nonneg _))
  have hs_bdd_above : IsBoundedUnder (· ≤ ·) atTop s :=
    isBoundedUnder_of ⟨D * ‖v - ξStar‖, fun k ↦ le_of_abs_le (hs_abs k)⟩
  have hs_cobdd : IsCoboundedUnder (· ≤ ·) atTop s :=
    isCoboundedUnder_le_of_eventually_le (x := -(D * ‖v - ξStar‖)) atTop
      (Eventually.of_forall fun k ↦ neg_le_of_abs_le (hs_abs k))
  have hs_limsup : Filter.limsup s atTop ≤ 0 := by
    have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded
        TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hrange_bd
    have hres_vec : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hres
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hfreq : ∃ᶠ k in atTop, Filter.limsup s atTop - ε < s k :=
      frequently_lt_of_lt_limsup hs_cobdd (by linarith)
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨xHat, ψ, hψ_mono, hxHat_weak⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun n ↦ x (φ n)) fun n ↦ mem_range_self _
    have hxHat_fix : xHat ∈ Function.fixedPoints T :=
      hT.isWeaklyDemiclosedAtZero (fun n ↦ x (φ (ψ n))) xHat hxHat_weak
        (hres_vec.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    have hs_sub : Tendsto (fun n ↦ s (φ (ψ n))) atTop (𝓝 ⟪xHat - ξStar, v - ξStar⟫_ℝ) := by
      have heval := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxHat_weak)
        (innerSL ℝ (v - ξStar))).sub_const ⟪v - ξStar, ξStar⟫_ℝ
      rw [show innerSL ℝ (v - ξStar) xHat - ⟪v - ξStar, ξStar⟫_ℝ = ⟪xHat - ξStar, v - ξStar⟫_ℝ by
        rw [innerSL_apply_apply, ← inner_sub_right, real_inner_comm]] at heval
      exact heval.congr fun n ↦ by
        dsimp only [s]; rw [innerSL_apply_apply, ← inner_sub_right, real_inner_comm]
    have hle_lim : Filter.limsup s atTop - ε ≤ ⟪xHat - ξStar, v - ξStar⟫_ℝ :=
      ge_of_tendsto hs_sub (Eventually.of_forall fun n ↦ (hφ_lt (ψ n)).le)
    linarith [inner_sub_nearestPointProj_fixedPoints_le_zero hT hne v hxHat_fix]
  let r : ℕ → ℝ := fun k ↦ D * ((3 / 2 : ℝ) * D * α k + ‖x k - T (x k)‖)
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by
    dsimp [r]; have := (hα_Icc k).1; have := norm_nonneg (x k - T (x k)); positivity
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using ((hα_zero.const_mul ((3 / 2 : ℝ) * D)).add hres).const_mul D
  let b : ℕ → ℝ := fun k ↦ s k + r k
  have hb_bdd : IsBoundedUnder (· ≤ ·) atTop b := by
    obtain ⟨Bs, hBs⟩ := hs_bdd_above
    obtain ⟨Br, hBr⟩ := hr_lim.isBoundedUnder_le
    refine ⟨Bs + Br, ?_⟩
    rw [eventually_map] at hBs hBr ⊢
    filter_upwards [hBs, hBr] with k hsk hrk using add_le_add hsk hrk
  have hb_cobdd : IsCoboundedUnder (· ≤ ·) atTop b :=
    isCoboundedUnder_le_of_eventually_le (x := -(D * ‖v - ξStar‖)) atTop
      (Eventually.of_forall fun k ↦ by dsimp [b]; linarith [neg_le_of_abs_le (hs_abs k), hr_nn k])
  have hb_limsup : Filter.limsup b atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine limsup_le_of_le hb_cobdd ?_
    filter_upwards [eventually_lt_of_limsup_lt (hs_limsup.trans_lt (half_pos hε)) hs_bdd_above,
      hr_lim.eventually (Iio_mem_nhds (half_pos hε))] with k hsk hrk
    dsimp [b]; linarith
  have hrec : ∀ k, ‖x (k + 1) - ξStar‖ ^ 2 / 2 ≤
      (1 - α k) * (‖x k - ξStar‖ ^ 2 / 2) + α k * b k + 0 := fun k ↦ by
    have h := halpern_half_norm_sub_sq_succ_le hT v hα_Icc x₀ hξ_mem k
    dsimp only [b, s, r, x, D] at h ⊢; linarith
  have hhalf_zero : Tendsto (fun k ↦ ‖x k - ξStar‖ ^ 2 / 2) atTop (𝓝 0) :=
    xu_tendsto_zero_of_isBoundedUnder_of_summable (fun _ ↦ by positivity) hα_Icc hα_div
      hb_bdd hb_limsup summable_zero hrec
  have hsq_zero : Tendsto (fun k ↦ ‖x k - ξStar‖ ^ 2) atTop (𝓝 0) := by
    have h2 := hhalf_zero.const_mul 2
    rw [mul_zero] at h2
    exact h2.congr fun k ↦ mul_div_cancel₀ _ two_ne_zero
  have hnorm_zero : Tendsto (fun k ↦ ‖x k - ξStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_zero
    rw [Function.comp_def, Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero

/-- **Strong convergence of the Halpern iteration under asymptotic regularity**: on any real
Hilbert space, if $T$ is $1$-Lipschitz with $\mathrm{Fix}\,T \ne \emptyset$, $\alpha$ satisfies
`IsHalpernStepSeq`, and $\|x_k - T(x_k)\| \to 0$, then `halpernIter T v α x₀` converges strongly
to $\pi_{\mathrm{Fix}\,T}(v)$. -/
theorem halpern_tendsto_nearestPointProj_of_tendsto_residual_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty) (v : H)
    {α : ℕ → ℝ} (hα : IsHalpernStepSeq α) (x₀ : H)
    (hres : Tendsto (fun k ↦ ‖halpernIter T v α x₀ k - T (halpernIter T v α x₀ k)‖)
      atTop (𝓝 0)) :
    Tendsto (halpernIter T v α x₀) atTop
      (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  obtain ⟨hα_Ioo, hα_zero, _⟩ := isHalpernStepSeq_iff.mp hα
  exact halpern_tendsto_nearestPointProj_of_Icc hT hne v
    (fun k ↦ ⟨(hα_Ioo k).1.le, (hα_Ioo k).2.le⟩) hα_zero hα.not_summable x₀ hres

private lemma halpern_residual_zero_of_vel_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty) (v : H)
    {α : ℕ → ℝ} (hα_Icc : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hα_zero : Tendsto α atTop (𝓝 0))
    (x₀ : H)
    (hvel_zero : Tendsto (fun k ↦ ‖halpernIter T v α x₀ (k + 1) - halpernIter T v α x₀ k‖)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖halpernIter T v α x₀ k - T (halpernIter T v α x₀ k)‖) atTop (𝓝 0) := by
  set D₁ : ℝ := infAnchorBound (Function.fixedPoints T) x₀ v
  have hres_succ : Tendsto (fun k ↦ ‖halpernIter T v α x₀ (k + 1) -
      T (halpernIter T v α x₀ (k + 1))‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ ‖halpernIter T v α x₀ (k + 1) - halpernIter T v α x₀ k‖ +
        2 * D₁ * α k) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hvel_zero.add (hα_zero.const_mul (2 * D₁))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    have h := halpern_residual_succ_le_infAnchorBound hT hne v hα_Icc x₀ k
    have hle1 : (1 - α k) * ‖halpernIter T v α x₀ (k + 1) - halpernIter T v α x₀ k‖ ≤
        ‖halpernIter T v α x₀ (k + 1) - halpernIter T v α x₀ k‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hα_Icc k).1])
    dsimp only [D₁] at h ⊢; linarith
  exact (tendsto_add_atTop_iff_nat 1).mp hres_succ

/-- **Halpern strong convergence under bounded variation for generalized step sequences**
$\alpha_k \in [0, 1]$ with $\alpha_k \to 0$, $\sum_k \alpha_k = +\infty$, and
$\sum_k |\alpha_{k+1} - \alpha_k| < +\infty$: $\|x_k - T(x_k)\| \to 0$ and
$x_k \to \pi_{\mathrm{Fix}\,T}(v)$ strongly. -/
theorem halpern_tendsto_residual_zero_and_nearestPointProj_of_Icc_summable_diff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty) (v : H)
    {α : ℕ → ℝ} (hα_Icc : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : ¬ Summable α) (x₀ : H) (hbv : Summable (fun k ↦ |α (k + 1) - α k|)) :
    Tendsto (fun k ↦ ‖halpernIter T v α x₀ k - T (halpernIter T v α x₀ k)‖) atTop (𝓝 0) ∧
      Tendsto (halpernIter T v α x₀) atTop
        (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  set x : ℕ → H := halpernIter T v α x₀
  set D₁ : ℝ := infAnchorBound (Function.fixedPoints T) x₀ v
  have hD₁_nn : 0 ≤ D₁ := infAnchorBound_nonneg (Function.fixedPoints T) x₀ v
  have hα_shift_div : ¬ Summable (fun k ↦ α (k + 1)) := (summable_nat_add_iff 1).not.mpr hα_div
  have hvel_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    refine xu_tendsto_zero_of_isBoundedUnder_of_summable (fun _ ↦ norm_nonneg _)
      (fun k ↦ hα_Icc (k + 1)) hα_shift_div isBoundedUnder_const (by rw [Filter.limsup_const])
      (hbv.mul_left (2 * D₁)) fun k ↦ ?_
    have hv := halpern_vel_le_infAnchorBound hT hne v hα_Icc x₀ (Nat.le_add_left 1 k)
    dsimp only [x, D₁] at hv ⊢; simp only [Nat.add_sub_cancel] at hv; linarith
  have hres := halpern_residual_zero_of_vel_zero hT hne v hα_Icc hα_zero x₀ hvel_zero
  exact ⟨hres, halpern_tendsto_nearestPointProj_of_Icc hT hne v hα_Icc hα_zero hα_div x₀ hres⟩

/-- **Halpern strong convergence under bounded variation or vanishing relative step differences**:
if $T : H \to H$ is $1$-Lipschitz on a real Hilbert space with $\mathrm{Fix}\,T \ne \emptyset$,
$\alpha$ satisfies `IsHalpernStepSeq`, and either $\sum_k |\alpha_{k+1} - \alpha_k| < +\infty$ or
$\lim_{k \to +\infty} |\alpha_{k+1} - \alpha_k| / \alpha_{k+1} = 0$, then
$\|x_k - T(x_k)\| \to 0$ and $x_k \to \pi_{\mathrm{Fix}\,T}(v)$ strongly. -/
theorem halpern_tendsto_residual_zero_and_nearestPointProj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty) (v : H)
    {α : ℕ → ℝ} (hα : IsHalpernStepSeq α) (x₀ : H)
    (hcond : Summable (fun k ↦ |α (k + 1) - α k|) ∨
      Tendsto (fun k ↦ |α (k + 1) - α k| / α (k + 1)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖halpernIter T v α x₀ k - T (halpernIter T v α x₀ k)‖) atTop (𝓝 0) ∧
      Tendsto (halpernIter T v α x₀) atTop
        (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  obtain ⟨hα_Ioo, hα_zero, _⟩ := isHalpernStepSeq_iff.mp hα
  have hα_Icc : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨(hα_Ioo k).1.le, (hα_Ioo k).2.le⟩
  rcases hcond with hbv | hlim
  · exact halpern_tendsto_residual_zero_and_nearestPointProj_of_Icc_summable_diff
      hT hne v hα_Icc hα_zero hα.not_summable x₀ hbv
  · set x : ℕ → H := halpernIter T v α x₀
    set D₁ : ℝ := infAnchorBound (Function.fixedPoints T) x₀ v
    let b : ℕ → ℝ := fun k ↦ 2 * D₁ * (|α (k + 1) - α k| / α (k + 1))
    have hb_lim : Tendsto b atTop (𝓝 0) := by simpa [b] using hlim.const_mul (2 * D₁)
    have hvel_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
      refine xu_tendsto_zero_of_isBoundedUnder_of_summable (fun _ ↦ norm_nonneg _)
        (fun k ↦ hα_Icc (k + 1)) ((summable_nat_add_iff 1).not.mpr hα.not_summable)
        hb_lim.isBoundedUnder_le (by rw [hb_lim.limsup_eq]) summable_zero fun k ↦ ?_
      have hv := halpern_vel_le_infAnchorBound hT hne v hα_Icc x₀ (Nat.le_add_left 1 k)
      have hid : α (k + 1) * b k = 2 * D₁ * |α (k + 1) - α k| := by
        dsimp [b]; field_simp [(hα_Ioo (k + 1)).1.ne']
      dsimp only [x, D₁] at hv ⊢
      simp only [Nat.add_sub_cancel] at hv
      linarith
    have hres := halpern_residual_zero_of_vel_zero hT hne v hα_Icc hα_zero x₀ hvel_zero
    exact ⟨hres, halpern_tendsto_nearestPointProj_of_tendsto_residual_zero hT hne v hα x₀ hres⟩

/-- Logical independence (incomparability) of Wittmann's bounded-variation condition
$\sum_{k \ge 0} |\alpha_{k+1} - \alpha_k| < +\infty$ and Xu's vanishing relative-difference
condition $\lim_{k \to +\infty} |\alpha_{k+1} - \alpha_k| / \alpha_{k+1} = 0$ within the class
`IsHalpernStepSeq`. -/
theorem halpern_bv_and_rel_diff_incomparable :
    (∃ α : ℕ → ℝ, IsHalpernStepSeq α ∧ Summable (fun k ↦ |α (k + 1) - α k|) ∧
      ¬ Tendsto (fun k ↦ |α (k + 1) - α k| / α (k + 1)) atTop (𝓝 0)) ∧
    (∃ α : ℕ → ℝ, IsHalpernStepSeq α ∧
      Tendsto (fun k ↦ |α (k + 1) - α k| / α (k + 1)) atTop (𝓝 0) ∧
      ¬ Summable (fun k ↦ |α (k + 1) - α k|)) := by
  constructor
  · let α : ℕ → ℝ := fun k ↦ 1 / (2 : ℝ) ^ Nat.log 2 (k + 2)
    have hlog_ge_one : ∀ k : ℕ, 1 ≤ Nat.log 2 (k + 2) := fun k ↦ by
      have := Nat.log_mono_right (b := 2) (show 2 ^ 1 ≤ k + 2 by omega)
      rwa [Nat.log_pow one_lt_two 1] at this
    have hα_Ioo : ∀ k : ℕ, α k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
      dsimp [α]
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ Nat.log 2 (k + 2) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hlog_ge_one k)
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hα_anti : Antitone α := fun i j hij ↦ by
      dsimp [α]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.log_mono_right (by omega)))
    have hα_lim : Tendsto α atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hpow_lim.eventually (Iio_mem_nhds hε))
      refine ⟨2 ^ M, fun k hk ↦ ?_⟩
      have hlog_ge : M ≤ Nat.log 2 (k + 2) := by
        have := Nat.log_mono_right (b := 2) (show 2 ^ M ≤ k + 2 by omega)
        rwa [Nat.log_pow one_lt_two M] at this
      have hle : α k ≤ (1 / 2 : ℝ) ^ M := by
        dsimp [α]
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlog_ge)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hα_Ioo k).1]
      exact hle.trans_lt (hM M le_rfl)
    have hα_nsum : ¬ Summable α := fun hsum ↦ by
      refine not_summable_one_div_nat_add two_pos (Summable.of_nonneg_of_le
        (fun k ↦ by positivity) (fun k ↦ ?_) hsum)
      dsimp [α]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.pow_log_le_self 2 (show k + 2 ≠ 0 by omega)
    have hα_bv : Summable (fun k ↦ |α (k + 1) - α k|) := by
      refine summable_of_sum_range_le (c := α 0) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
      have heq : ∀ k ∈ Finset.range N, |α (k + 1) - α k| = α k - α (k + 1) := fun k _ ↦ by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hα_anti (Nat.le_succ k)))]
      rw [Finset.sum_congr rfl heq, Finset.sum_range_sub' α N]
      linarith [(hα_Ioo N).1]
    have hnot_rel : ¬ Tendsto (fun k ↦ |α (k + 1) - α k| / α (k + 1)) atTop (𝓝 0) := by
      intro hrel
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hrel.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      set m : ℕ := N + 2
      have hpow_ge : 4 ≤ 2 ^ m :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
      set k : ℕ := 2 ^ m - 3
      have hk_ge : N ≤ k := by
        have hlt : m < 2 ^ m := Nat.lt_pow_self one_lt_two
        omega
      have hk2 : k + 2 = 2 ^ m - 1 := by omega
      have hk1_2 : k + 1 + 2 = 2 ^ m := by omega
      have hlog_k : Nat.log 2 (k + 2) = m - 1 := by
        rw [hk2]
        have h1 : m - 1 ≤ Nat.log 2 (2 ^ m - 1) := by
          have hle_pow : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
            have hm : 2 ^ m = 2 * 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
            have hp : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 two_pos
            omega
          have := Nat.log_mono_right (b := 2) hle_pow
          rwa [Nat.log_pow one_lt_two] at this
        have h2 : Nat.log 2 (2 ^ m - 1) < m :=
          Nat.log_lt_of_lt_pow (by omega) (by omega)
        omega
      have hlog_k1 : Nat.log 2 (k + 1 + 2) = m := by rw [hk1_2, Nat.log_pow one_lt_two]
      have hval : |α (k + 1) - α k| / α (k + 1) = 1 := by
        dsimp [α]
        rw [hlog_k1, hlog_k]
        set qn : ℕ := m - 1
        have hmq : m = qn + 1 := by omega
        rw [hmq, pow_succ]
        set p : ℝ := (2 : ℝ) ^ qn
        have hp_pos : 0 < p := by dsimp [p]; positivity
        have habs : |1 / (p * 2) - 1 / p| = 1 / (p * 2) := by
          rw [show 1 / (p * 2) - 1 / p = -(1 / (p * 2)) by field_simp; ring,
            abs_neg, abs_of_pos (by positivity)]
        rw [habs]; field_simp
      linarith [hN k hk_ge]
    exact ⟨α, isHalpernStepSeq_iff_not_summable.mpr ⟨hα_Ioo, hα_lim, hα_nsum⟩, hα_bv, hnot_rel⟩
  · let u : ℕ → ℝ := fun k ↦ ((k / 2 : ℕ) : ℝ) + 9
    let α : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (u k) + if k % 2 = 1 then 1 / u k else 0
    have hu_ge : ∀ k : ℕ, (9 : ℝ) ≤ u k := fun k ↦ by
      dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) (k / 2)]
    have hsqrt_ge : ∀ k : ℕ, (3 : ℝ) ≤ Real.sqrt (u k) := fun k ↦ by
      have h9 : (3 : ℝ) ^ 2 ≤ u k := by linarith [hu_ge k]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using Real.sqrt_le_sqrt h9
    have hbonus_Icc : ∀ k : ℕ, (if k % 2 = 1 then 1 / u k else 0) ∈ Set.Icc 0 (1 / u k) :=
      fun k ↦ by
        have : 0 ≤ 1 / u k := div_nonneg zero_le_one (by linarith [hu_ge k])
        split_ifs <;> exact ⟨by positivity, by linarith⟩
    have hα_Ioo : ∀ k : ℕ, α k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
      have hs3 := hsqrt_ge k
      have hb := hbonus_Icc k
      have h1 : 1 / Real.sqrt (u k) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hs3
      have h2 : 1 / u k ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (hu_ge k)
      have hpos : 0 < 1 / Real.sqrt (u k) := div_pos one_pos (by linarith)
      dsimp [α]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hsqrt_lim : Tendsto (fun k : ℕ ↦ 1 / Real.sqrt (u k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop <| Filter.tendsto_atTop.mpr fun B ↦ by
        filter_upwards [eventually_ge_atTop (2 * ⌈max B 0 ^ 2⌉₊)] with k hk
        have hdiv_ge : ⌈max B 0 ^ 2⌉₊ ≤ k / 2 := by omega
        have hu_B : max B 0 ^ 2 ≤ u k := by
          have := Nat.le_ceil (max B 0 ^ 2)
          have : (⌈max B 0 ^ 2⌉₊ : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
          dsimp [u]; linarith
        calc B ≤ max B 0 := le_max_left _ _
          _ = Real.sqrt (max B 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt (u k) := Real.sqrt_le_sqrt hu_B
    have hα_lim : Tendsto α atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hα_Ioo k).1.le) (fun k ↦ (?_ : α k ≤ 2 * (1 / Real.sqrt (u k))))
        (by simpa using hsqrt_lim.const_mul 2)
      have hb := (hbonus_Icc k).2
      have hsq := Real.mul_self_sqrt (by linarith [hu_ge k] : 0 ≤ u k)
      have hs_le : Real.sqrt (u k) ≤ u k := by nlinarith [hsqrt_ge k]
      have hinv : 1 / u k ≤ 1 / Real.sqrt (u k) :=
        one_div_le_one_div_of_le (by linarith [hsqrt_ge k]) hs_le
      dsimp [α]; linarith
    have hα_nsum : ¬ Summable α := fun hsum ↦ by
      have heven : Summable (fun m : ℕ ↦ α (2 * m)) :=
        hsum.comp_injective fun _ _ h ↦ by omega
      refine not_summable_one_div_nat_add (by norm_num : (0 : ℝ) < 9) ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) heven
      have hm_div : (2 * m) / 2 = m := Nat.mul_div_right m two_pos
      have hm_u : u (2 * m) = (m : ℝ) + 9 := by dsimp [u]; rw [hm_div]
      have hs_le : Real.sqrt (u (2 * m)) ≤ u (2 * m) := by
        nlinarith [Real.mul_self_sqrt (by linarith [hu_ge (2 * m)] : 0 ≤ u (2 * m)),
          hsqrt_ge (2 * m)]
      have h1 : 1 / ((m : ℝ) + 9) ≤ 1 / Real.sqrt (u (2 * m)) := by
        rw [← hm_u]; exact one_div_le_one_div_of_le (by linarith [hsqrt_ge (2 * m)]) hs_le
      have hb := (hbonus_Icc (2 * m)).1
      dsimp [α]; linarith
    have hrel_lim : Tendsto (fun k ↦ |α (k + 1) - α k| / α (k + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ div_nonneg (abs_nonneg _) (hα_Ioo (k + 1)).1.le)
        (fun k ↦ (?_ : _ ≤ 4 * (1 / Real.sqrt (u k)))) (by simpa using hsqrt_lim.const_mul 4)
      have hu_step : u k ≤ u (k + 1) ∧ u (k + 1) ≤ u k + 1 := by
        dsimp [u]
        have h1 : k / 2 ≤ (k + 1) / 2 := Nat.div_le_div_right (Nat.le_succ k)
        have h2 : (k + 1) / 2 ≤ k / 2 + 1 := by omega
        exact ⟨by exact_mod_cast Nat.add_le_add_right h1 9, by
          have : (((k + 1) / 2 : ℕ) : ℝ) ≤ ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
          linarith⟩
      have hsqrt_succ_le : Real.sqrt (u (k + 1)) ≤ Real.sqrt (u k) + 1 := by
        have hsq : u (k + 1) ≤ (Real.sqrt (u k) + 1) ^ 2 := by
          have := Real.sq_sqrt (by linarith [hu_ge k] : 0 ≤ u k)
          have := hsqrt_ge k
          nlinarith [hu_step.2]
        simpa [Real.sqrt_sq (by linarith [hsqrt_ge k] : 0 ≤ Real.sqrt (u k) + 1)] using
          Real.sqrt_le_sqrt hsq
      have hdiff_s : |1 / Real.sqrt (u (k + 1)) - 1 / Real.sqrt (u k)| ≤ 1 / u k := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
          (by linarith [hsqrt_ge k]) (Real.sqrt_le_sqrt hu_step.1)))]
        have hs0 : 0 < Real.sqrt (u k) := by linarith [hsqrt_ge k]
        have hs1 : 0 < Real.sqrt (u (k + 1)) := by linarith [hsqrt_ge (k + 1)]
        rw [div_sub_div _ _ hs0.ne' hs1.ne', one_mul, mul_one,
          div_le_div_iff₀ (mul_pos hs0 hs1) (by linarith [hu_ge k])]
        have hsq := Real.mul_self_sqrt (by linarith [hu_ge k] : 0 ≤ u k)
        have hmono : u k ≤ Real.sqrt (u k) * Real.sqrt (u (k + 1)) := by
          have := Real.sqrt_le_sqrt hu_step.1; nlinarith
        nlinarith
      have hdiff_b : |(if (k + 1) % 2 = 1 then 1 / u (k + 1) else 0) -
          (if k % 2 = 1 then 1 / u k else 0)| ≤ 1 / u k := by
        have hb0 := hbonus_Icc k
        have hb1 := hbonus_Icc (k + 1)
        have hinv_le : 1 / u (k + 1) ≤ 1 / u k :=
          one_div_le_one_div_of_le (by linarith [hu_ge k]) hu_step.1
        rw [abs_le]; constructor <;> linarith [hb0.1, hb0.2, hb1.1, hb1.2]
      have hnum : |α (k + 1) - α k| ≤ 2 / u k := by
        have hsp : α (k + 1) - α k = (1 / Real.sqrt (u (k + 1)) - 1 / Real.sqrt (u k)) +
            ((if (k + 1) % 2 = 1 then 1 / u (k + 1) else 0) -
              (if k % 2 = 1 then 1 / u k else 0)) := by dsimp [α]; ring
        rw [hsp]
        linarith [(abs_add_le _ _).trans (add_le_add hdiff_s hdiff_b),
          show 1 / u k + 1 / u k = 2 / u k by ring]
      have hden : 1 / (2 * Real.sqrt (u k)) ≤ α (k + 1) := by
        have hs2 : Real.sqrt (u (k + 1)) ≤ 2 * Real.sqrt (u k) := by linarith [hsqrt_ge k]
        have h1 : 1 / (2 * Real.sqrt (u k)) ≤ 1 / Real.sqrt (u (k + 1)) :=
          one_div_le_one_div_of_le (by linarith [hsqrt_ge (k + 1)]) hs2
        dsimp [α]; linarith [(hbonus_Icc (k + 1)).1]
      calc |α (k + 1) - α k| / α (k + 1)
          ≤ (2 / u k) / (1 / (2 * Real.sqrt (u k))) :=
            div_le_div₀ (div_nonneg zero_le_two (by linarith [hu_ge k])) hnum
              (div_pos one_pos (by linarith [hsqrt_ge k])) hden
        _ = 4 * (1 / Real.sqrt (u k)) := by
            have hsq := Real.mul_self_sqrt (by linarith [hu_ge k] : 0 ≤ u k)
            have hs_ne : Real.sqrt (u k) ≠ 0 := by linarith [hsqrt_ge k]
            nth_rw 1 [← hsq]; field_simp; ring
    have hnot_bv : ¬ Summable (fun k ↦ |α (k + 1) - α k|) := fun hbv ↦ by
      have heven : Summable (fun m : ℕ ↦ |α (2 * m + 1) - α (2 * m)|) :=
        hbv.comp_injective fun _ _ h ↦ by omega
      refine not_summable_one_div_nat_add (by norm_num : (0 : ℝ) < 9) (heven.congr fun m ↦ ?_)
      dsimp [α, u]
      rw [Nat.mul_div_right m two_pos, show (2 * m + 1) / 2 = m by omega,
        show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega]
      simp only [one_div, ↓reduceIte, zero_ne_one, add_zero, add_sub_cancel_left, abs_inv,
        inv_inj, abs_eq_self]
      positivity
    exact ⟨α, isHalpernStepSeq_iff_not_summable.mpr ⟨hα_Ioo, hα_lim, hα_nsum⟩, hrel_lim, hnot_bv⟩

/-- Verification of `IsHalpernStepSeq` for the sub-unit power-law step schedule
$\alpha_k = \frac{\alpha - 1}{(k + b)^q}$ when $0 < q < 1$, $\alpha > 1$, $b > 0$, and
$\alpha - 1 < b^q$. -/
theorem isHalpernStepSeq_rpow {q α b : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hα : 1 < α)
    (hb : 0 < b) (hαb : α - 1 < b ^ q) :
    IsHalpernStepSeq (fun k : ℕ ↦ (α - 1) / ((k : ℝ) + b) ^ q) := by
  have hc : 0 < α - 1 := sub_pos.mpr hα
  rw [isHalpernStepSeq_iff_not_summable]
  refine ⟨fun k ↦ ?_, tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop hq₀).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
    fun hsum ↦ ?_⟩
  · have hpow : b ^ q ≤ ((k : ℝ) + b) ^ q :=
      Real.rpow_le_rpow hb.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hq₀.le
    have hden : 0 < ((k : ℝ) + b) ^ q := Real.rpow_pos_of_pos (by positivity) q
    exact ⟨div_pos hc hden, (div_lt_one hden).mpr (hαb.trans_le hpow)⟩
  · refine not_summable_one_div_nat_add (c := b + 1) (by positivity) <|
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hsum.mul_left (α - 1)⁻¹)
    have hkb1 : 1 ≤ (k : ℝ) + (b + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrpow_le : ((k : ℝ) + b) ^ q ≤ (k : ℝ) + (b + 1) :=
      (Real.rpow_le_rpow (by positivity) (by linarith) hq₀.le).trans <|
        (Real.rpow_le_rpow_of_exponent_le hkb1 hq₁.le).trans_eq (Real.rpow_one _)
    rw [show (α - 1)⁻¹ * ((α - 1) / ((k : ℝ) + b) ^ q) = 1 / ((k : ℝ) + b) ^ q by
      field_simp [hc.ne']]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) q) hrpow_le

/-- **Explicit convergence rates and strong convergence for power-law Halpern step sizes**
($0 < q < 1$): for $\alpha_k = \frac{\alpha - 1}{(k + b)^q}$ with $0 < q < 1$, $\alpha > 1$,
$b > 0$, and $\alpha - 1 < b^q$, the Halpern iterates satisfy
$\|x_{k+1} - x_k\| = O((k + b + 1)^{-1})$, $\|x_{k+1} - T(x_{k+1})\| = O((k + b)^{-q})$, and
$x_k \to \pi_{\mathrm{Fix}\,T}(v)$ strongly. -/
theorem halpern_rpow_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty) (v x₀ : H)
    {q α b : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hα : 1 < α) (hb : 0 < b) (hαb : α - 1 < b ^ q) :
    let x := halpernIter T v (fun k : ℕ ↦ (α - 1) / ((k : ℝ) + b) ^ q) x₀
    ((fun k : ℕ ↦ ‖x (k + 1) - x k‖) =O[atTop] (fun k : ℕ ↦ 1 / ((k : ℝ) + b + 1))) ∧
      ((fun k : ℕ ↦ ‖x (k + 1) - T (x (k + 1))‖) =O[atTop]
        (fun k : ℕ ↦ 1 / ((k : ℝ) + b) ^ q)) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  intro x
  set s : ℕ → ℝ := fun k ↦ (α - 1) / ((k : ℝ) + b) ^ q
  have hs_halp : IsHalpernStepSeq s := isHalpernStepSeq_rpow hq₀ hq₁ hα hb hαb
  obtain ⟨hs_Ioo, _, _⟩ := isHalpernStepSeq_iff.mp hs_halp
  have hs_Icc : ∀ k, s k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨(hs_Ioo k).1.le, (hs_Ioo k).2.le⟩
  have hc : 0 < α - 1 := sub_pos.mpr hα
  set D₁ : ℝ := infAnchorBound (Function.fixedPoints T) x₀ v
  have hD₁_nn : 0 ≤ D₁ := infAnchorBound_nonneg (Function.fixedPoints T) x₀ v
  let ξ : ℕ → ℝ := fun k ↦ ‖x k - x (k - 1)‖
  have hdiff_le : ∀ k ≥ 1, |s k - s (k - 1)| ≤
      q * (α - 1) / (((k : ℝ) + b) ^ q * ((k : ℝ) + b - 1)) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]
    set u : ℝ := (m : ℝ) + b
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu1_eq : (((m + 1 : ℕ) : ℝ) + b) = u + 1 := by dsimp [u]; push_cast; ring
    have huq_pos : 0 < u ^ q := Real.rpow_pos_of_pos hu_pos q
    have hu1q_pos : 0 < (u + 1) ^ q := Real.rpow_pos_of_pos (by linarith) q
    have hgm : (u + 1) ^ q ≤ u ^ q * (1 + q / u) := by
      have h1 := Real.geom_mean_le_arith_mean2_weighted hq₀.le (sub_nonneg.mpr hq₁.le)
        (by positivity : 0 ≤ 1 + 1 / u) zero_le_one (add_sub_cancel q 1)
      rw [Real.one_rpow, mul_one] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 huq_pos.le
      rwa [← Real.mul_rpow hu_pos.le (by positivity), show u * (1 + 1 / u) = u + 1 by field_simp,
        show q * (1 + 1 / u) + (1 - q) * 1 = 1 + q / u by ring] at hmul
    have hs_anti : s (m + 1) ≤ s m := by
      dsimp [s]; rw [hu1_eq]
      exact div_le_div_of_nonneg_left hc.le huq_pos
        (Real.rpow_le_rpow hu_pos.le (by linarith) hq₀.le)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_anti)]
    dsimp [s]
    rw [hu1_eq, add_sub_cancel_right, show (m : ℝ) + b = u from rfl,
      show (α - 1) / u ^ q - (α - 1) / (u + 1) ^ q =
        (α - 1) * ((u + 1) ^ q - u ^ q) / ((u + 1) ^ q * u ^ q) by field_simp,
      div_le_div_iff₀ (mul_pos hu1q_pos huq_pos) (mul_pos hu1q_pos hu_pos)]
    have hdiff_u : (u + 1) ^ q - u ^ q ≤ q * u ^ q / u := by
      linarith [show u ^ q * (1 + q / u) = u ^ q + q * u ^ q / u by ring]
    have hmul_r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_u hc.le)
      (mul_pos hu1q_pos hu_pos).le
    have hrhs_eq : (α - 1) * (q * u ^ q / u) * ((u + 1) ^ q * u) =
        q * (α - 1) * ((u + 1) ^ q * u ^ q) := by field_simp
    linarith
  have hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - (α - 1) / ((k : ℝ) + b) ^ q) * ξ k +
      (2 * q * (α - 1) * D₁) / (((k : ℝ) + b) ^ q * ((k : ℝ) + b - 1)) := by
    intro k hk
    have hvel := halpern_vel_le_infAnchorBound hT hne v hs_Icc x₀ hk
    have hmul := mul_le_mul_of_nonneg_left (hdiff_le k hk) (by positivity : 0 ≤ 2 * D₁)
    dsimp only [ξ, x, s, D₁] at hvel ⊢
    simp only [Nat.add_sub_cancel] at hvel ⊢
    linarith [show 2 * D₁ * (q * (α - 1) / (((k : ℝ) + b) ^ q * ((k : ℝ) + b - 1))) =
      (2 * q * (α - 1) * D₁) / (((k : ℝ) + b) ^ q * ((k : ℝ) + b - 1)) by ring]
  obtain ⟨C, hC_nn, hC⟩ := MonotoneEquation.polyak_exists_bound_of_rpow_lt_one
    (ξ := ξ) (c := α - 1) (d := 2 * q * (α - 1) * D₁)
    (fun _ _ ↦ norm_nonneg _) hb (by positivity) hq₀ hq₁ hc hαb hrec
  have hvel_le_all : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ C * (1 / ((k : ℝ) + b + 1)) := fun k ↦ by
    have hk1 := hC (k + 1) (Nat.succ_pos k)
    dsimp only [ξ] at hk1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hk1
    exact hk1.trans_eq (by ring)
  have hvel_O : (fun k : ℕ ↦ ‖x (k + 1) - x k‖) =O[atTop]
      (fun k : ℕ ↦ 1 / ((k : ℝ) + b + 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Eventually.of_forall fun k ↦ ?_⟩
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hvel_le_all k
  have hres_le_all : ∀ k : ℕ, ‖x (k + 1) - T (x (k + 1))‖ ≤
      (C + 2 * D₁ * (α - 1)) * (1 / ((k : ℝ) + b) ^ q) := fun k ↦ by
    have hres_k := halpern_residual_succ_le_infAnchorBound hT hne v hs_Icc x₀ k
    have h1s : (1 - s k) * ‖x (k + 1) - x k‖ ≤ ‖x (k + 1) - x k‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hs_Icc k).1])
    have hkb1 : 1 ≤ (k : ℝ) + b + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrpow_le : ((k : ℝ) + b) ^ q ≤ (k : ℝ) + b + 1 :=
      (Real.rpow_le_rpow (by positivity) (by linarith) hq₀.le).trans <|
        (Real.rpow_le_rpow_of_exponent_le hkb1 hq₁.le).trans_eq (Real.rpow_one _)
    have hinv_le : 1 / ((k : ℝ) + b + 1) ≤ 1 / ((k : ℝ) + b) ^ q :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) q) hrpow_le
    have hv := (hvel_le_all k).trans (mul_le_mul_of_nonneg_left hinv_le hC_nn)
    dsimp only [x, D₁, s] at hres_k ⊢
    linarith [show C * (1 / ((k : ℝ) + b) ^ q) + 2 * D₁ * ((α - 1) / ((k : ℝ) + b) ^ q) =
      (C + 2 * D₁ * (α - 1)) * (1 / ((k : ℝ) + b) ^ q) by ring]
  have hres_O : (fun k : ℕ ↦ ‖x (k + 1) - T (x (k + 1))‖) =O[atTop]
      (fun k : ℕ ↦ 1 / ((k : ℝ) + b) ^ q) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C + 2 * D₁ * (α - 1), Eventually.of_forall fun k ↦ ?_⟩
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) q))]
    exact hres_le_all k
  have hres_succ_zero : Tendsto (fun k : ℕ ↦ ‖x (k + 1) - T (x (k + 1))‖) atTop (𝓝 0) := by
    have hinv_zero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + b) ^ q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop hq₀).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hres_le_all
      (by simpa using hinv_zero.const_mul (C + 2 * D₁ * (α - 1)))
  have hres_zero : Tendsto (fun k : ℕ ↦ ‖x k - T (x k)‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hres_succ_zero
  exact ⟨hvel_O, hres_O,
    halpern_tendsto_nearestPointProj_of_tendsto_residual_zero hT hne v hs_halp x₀ hres_zero⟩

/-- Verification of `IsHalpernStepSeq` for the inverse-linear step schedule
$\alpha_k = \frac{\alpha - 1}{k + \alpha}$ when $\alpha > 1$. -/
theorem isHalpernStepSeq_inv_linear {α : ℝ} (hα : 1 < α) :
    IsHalpernStepSeq (fun k : ℕ ↦ (α - 1) / ((k : ℝ) + α)) := by
  have hc : 0 < α - 1 := sub_pos.mpr hα
  rw [isHalpernStepSeq_iff_not_summable]
  refine ⟨fun k ↦ ?_, tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), fun hsum ↦ ?_⟩
  · have hden : 0 < (k : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨div_pos hc hden, (div_lt_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  · refine not_summable_one_div_nat_add (c := α) (by linarith) <|
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hsum.mul_left (α - 1)⁻¹)
    rw [show (α - 1)⁻¹ * ((α - 1) / ((k : ℝ) + α)) = 1 / ((k : ℝ) + α) by field_simp [hc.ne']]

/-- **Non-asymptotic squared-velocity bound for Lieder's step schedule $\alpha_k = \frac{1}{k + 2}$
with general anchor $v$**: on any real inner product space, if $T$ is $1$-Lipschitz with
$\mathrm{Fix}\,T \ne \emptyset$, then for every $k \in \mathbb{N}$,
$(k + 2)^2 \|x_{k+1} - x_k\|^2 \le \frac{2(6 + \pi^2)}{3} D_{\inf}(x_0, v; \mathrm{Fix}\,T)^2 +
\|v + T(x_0) - 2 x_0\|^2 - \|T(x_0) - v\|^2$. -/
theorem halpern_lieder_vel_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty)
    (v x₀ : H) (k : ℕ) :
    let x := halpernIter T v (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) x₀
    ((k : ℝ) + 2) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 ≤
      (2 * (6 + Real.pi ^ 2) / 3) * infAnchorBound (Function.fixedPoints T) x₀ v ^ 2 +
        ‖v + T x₀ - (2 : ℝ) • x₀‖ ^ 2 - ‖T x₀ - v‖ ^ 2 := by
  intro x
  have hα_Icc : ∀ n : ℕ, (1 / ((n : ℝ) + 2)) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hcoco := isCocoercive_one_half_id_sub_of_lipschitzWith_one hT
  rw [isCocoercive_iff] at hcoco
  have hstep_lin : ∀ n : ℕ, ((n : ℝ) + 2) • x (n + 1) = v + ((n : ℝ) + 1) • T (x n) := fun n ↦ by
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hx_n : x (n + 1) =
        (1 / ((n : ℝ) + 2)) • v + (1 - 1 / ((n : ℝ) + 2)) • T (x n) := rfl
    have hmul := congrArg (((n : ℝ) + 2) • ·) hx_n
    rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel hn2, one_smul] at hmul
    rwa [show ((n : ℝ) + 2) * (1 - 1 / ((n : ℝ) + 2)) = (n : ℝ) + 1 by field_simp [hn2]; ring]
      at hmul
  have hpointwise : ∀ ξ ∈ Function.fixedPoints T,
      ((k : ℝ) + 2) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 ≤
        (2 * (6 + Real.pi ^ 2) / 3) * initAnchorBound x₀ v ξ ^ 2 +
          ‖v + T x₀ - (2 : ℝ) • x₀‖ ^ 2 - ‖T x₀ - v‖ ^ 2 := by
    intro ξ hξ
    set D₀ : ℝ := initAnchorBound x₀ v ξ
    let E : ℕ → ℝ := fun m ↦
      ((m : ℝ) + 2) ^ 2 * ‖x (m + 1) - x m‖ ^ 2 / 2 - ‖T (x m) - v‖ ^ 2 / 2
    have hE_diff : ∀ m : ℕ,
        E (m + 1) - E m ≤ 2 * D₀ ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := fun m ↦ by
      set j : ℝ := (m : ℝ) + 1
      have hj_pos : 0 < j := by dsimp [j]; positivity
      have hj_ne : j ≠ 0 := hj_pos.ne'
      set A : H := (j + 1) • (x (m + 1) - x m)
      set A_next : H := (j + 2) • (x (m + 2) - x (m + 1))
      set u : H := x (m + 1) - x m
      set d : H := (x (m + 1) - T (x (m + 1))) - (x m - T (x m))
      set w : H := (1 / j) • (x (m + 1) - v)
      have hlieder_m : T (x m) - x (m + 1) = w := by
        have h2 : j • (T (x m) - x (m + 1)) = x (m + 1) - v := by
          dsimp [j]
          calc ((m : ℝ) + 1) • (T (x m) - x (m + 1))
              = (v + ((m : ℝ) + 1) • T (x m)) - ((m : ℝ) + 2) • x (m + 1) + (x (m + 1) - v) := by
                module
            _ = x (m + 1) - v := by rw [← hstep_lin m, sub_self, zero_add]
        have h3 := congrArg ((1 / j) • ·) h2
        rwa [smul_smul, one_div_mul_cancel hj_ne, one_smul] at h3
      have hTv_m : (j + 1) • w = T (x m) - v := by
        dsimp [w]
        have h2 : (j + 1) • (x (m + 1) - v) = j • (T (x m) - v) := by
          dsimp [j]
          calc ((m : ℝ) + 1 + 1) • (x (m + 1) - v)
              = ((m : ℝ) + 2) • x (m + 1) - (((m : ℝ) + 2) • v) := by module
            _ = (v + ((m : ℝ) + 1) • T (x m)) - (((m : ℝ) + 2) • v) := by rw [hstep_lin m]
            _ = ((m : ℝ) + 1) • (T (x m) - v) := by module
        rw [smul_comm, h2, smul_smul, one_div_mul_cancel hj_ne, one_smul]
      have hA_diff : A_next - A = -((j + 1) • d) + w := by
        have h1 := hstep_lin (m + 1); push_cast at h1
        have hlin : A_next - A = -((j + 1) • d) + (T (x m) - x (m + 1)) := by
          dsimp [A_next, A, d, j]
          have h1' : ((m : ℝ) + 1 + 2) • x (m + 2) = v + ((m : ℝ) + 1 + 1) • T (x (m + 1)) := by
            simpa [add_assoc] using h1
          rw [smul_sub, h1', smul_sub, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, hstep_lin m]
          module
        rw [hlin, hlieder_m]
      have hnorm_diff : ‖A_next‖ ^ 2 / 2 - ‖A‖ ^ 2 / 2 =
          ⟪A, A_next - A⟫_ℝ + ‖A_next - A‖ ^ 2 / 2 := by
        nth_rw 1 [show A_next = A + (A_next - A) by abel]; rw [norm_add_sq_real]; ring
      have hexp : ⟪A, A_next - A⟫_ℝ + ‖A_next - A‖ ^ 2 / 2 =
          (j + 1) ^ 2 * (‖d‖ ^ 2 / 2 - ⟪d, u⟫_ℝ) +
            ⟪T (x (m + 1)) - T (x m), T (x m) - v⟫_ℝ + ‖w‖ ^ 2 / 2 := by
        have hud : u - d = T (x (m + 1)) - T (x m) := by dsimp [u, d]; abel
        rw [hA_diff, show A = (j + 1) • u from rfl, ← hTv_m, ← hud]
        generalize w = w', u = u', d = d'
        rw [norm_add_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ j + 1),
          mul_pow]
        simp only [inner_add_right, inner_neg_right, inner_neg_left, inner_sub_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm d' u']
        ring
      have hcoco_le : (j + 1) ^ 2 * (‖d‖ ^ 2 / 2 - ⟪d, u⟫_ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
          (by have := hcoco (x (m + 1)) (x m); dsimp [d, u]; linarith)
      have hpol : ⟪T (x (m + 1)) - T (x m), T (x m) - v⟫_ℝ ≤
          ‖T (x (m + 1)) - v‖ ^ 2 / 2 - ‖T (x m) - v‖ ^ 2 / 2 := by
        have hsq := norm_add_sq_real (T (x (m + 1)) - T (x m)) (T (x m) - v)
        rw [show T (x (m + 1)) - T (x m) + (T (x m) - v) = T (x (m + 1)) - v by abel] at hsq
        linarith [sq_nonneg ‖T (x (m + 1)) - T (x m)‖]
      have hw_le : ‖w‖ ^ 2 / 2 ≤ 2 * D₀ ^ 2 * (1 / j ^ 2) := by
        have hxv_sq := pow_le_pow_left₀ (norm_nonneg _)
          (halpern_norm_sub_anchor_le hT v hα_Icc x₀ hξ (m + 1)) 2
        dsimp [w]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow]
        have := mul_le_mul_of_nonneg_left hxv_sq (by positivity : 0 ≤ (1 / j ^ 2) / 2)
        dsimp only [D₀] at this ⊢; linarith
      have hA_norm : ‖A‖ ^ 2 = ((m : ℝ) + 2) ^ 2 * ‖x (m + 1) - x m‖ ^ 2 := by
        dsimp [A, u, j]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
          show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      have hA_next_norm : ‖A_next‖ ^ 2 =
          (((m + 1 : ℕ) : ℝ) + 2) ^ 2 * ‖x (m + 2) - x (m + 1)‖ ^ 2 := by
        dsimp [A_next, j]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; push_cast; ring_nf
      have hj_cast : ((m + 1 : ℕ) : ℝ) = j := by dsimp [j]; push_cast; rfl
      dsimp [E]; rw [← hA_norm, ← hA_next_norm, hj_cast]; linarith
    have htel : E k - E 0 ≤ 2 * D₀ ^ 2 * ∑ m ∈ Finset.range k, 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Finset.sum_range_sub E k, Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ hE_diff m
    have hzeta_le : ∑ m ∈ Finset.range k, 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      rw [show ∑ m ∈ Finset.range k, 1 / ((m + 1 : ℕ) : ℝ) ^ 2 =
        ∑ n ∈ (Finset.range k).image (fun m : ℕ ↦ m + 1), 1 / (n : ℝ) ^ 2 by
          rw [Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab)], ← hasSum_zeta_two.tsum_eq]
      exact hasSum_zeta_two.summable.sum_le_tsum _ fun _ _ ↦ by positivity
    have hE0 : 2 * E 0 = ‖v + T x₀ - (2 : ℝ) • x₀‖ ^ 2 - ‖T x₀ - v‖ ^ 2 := by
      have hx1 : (2 : ℝ) • (x 1 - x 0) = v + T x₀ - (2 : ℝ) • x₀ := by
        have h0 := hstep_lin 0; simp only [Nat.cast_zero, zero_add, one_smul] at h0
        rw [smul_sub, h0]; rfl
      have hsq1 : 4 * ‖x 1 - x 0‖ ^ 2 = ‖v + T x₀ - (2 : ℝ) • x₀‖ ^ 2 := by
        rw [← hx1, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
      dsimp [E]; change 2 * (_ - ‖T x₀ - v‖ ^ 2 / 2) = _; norm_num; linarith
    have hTk_le : ‖T (x k) - v‖ ^ 2 ≤ 4 * D₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (halpern_norm_apply_sub_anchor_le hT v hα_Icc x₀ hξ k) 2
      dsimp only [x, D₀] at hsq ⊢; linarith
    have hmul_zeta := mul_le_mul_of_nonneg_left hzeta_le (by positivity : 0 ≤ 2 * D₀ ^ 2)
    have hEk : 2 * E k = ((k : ℝ) + 2) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 - ‖T (x k) - v‖ ^ 2 := by
      dsimp [E]; ring
    linarith [show (2 * (6 + Real.pi ^ 2) / 3) * D₀ ^ 2 =
      4 * D₀ ^ 2 + 2 * (2 * D₀ ^ 2 * (Real.pi ^ 2 / 6)) by ring]
  set B : ℝ := ((k : ℝ) + 2) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 -
    (‖v + T x₀ - (2 : ℝ) • x₀‖ ^ 2 - ‖T x₀ - v‖ ^ 2)
  set c : ℝ := 2 * (6 + Real.pi ^ 2) / 3
  have hc_pos : 0 < c := by dsimp [c]; positivity
  by_cases hB : B ≤ 0
  · have : 0 ≤ c * infAnchorBound (Function.fixedPoints T) x₀ v ^ 2 := by positivity
    dsimp only [B, c] at hB this ⊢; linarith
  · push Not at hB
    have : Nonempty (Function.fixedPoints T) := hne.to_subtype
    have hsqrt_le : Real.sqrt (B / c) ≤ infAnchorBound (Function.fixedPoints T) x₀ v := by
      rw [infAnchorBound_apply]
      refine le_ciInf fun ξ ↦ ?_
      have hp := hpointwise ξ.1 ξ.2
      have hdiv : B / c ≤ initAnchorBound x₀ v ξ.1 ^ 2 :=
        (div_le_iff₀' hc_pos).mpr (by dsimp only [B, c] at hp ⊢; linarith)
      exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (initAnchorBound_nonneg x₀ v ξ.1))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (div_nonneg hB.le hc_pos.le), div_le_iff₀' hc_pos] at hsq
    dsimp only [B, c] at hsq ⊢; linarith

/-- **Self-anchored Lieder squared-velocity bound ($v = x_0$)**: when the anchor equals the initial
point $x_0$, the boundary terms cancel identically and the constant depends solely on
$\mathrm{dist}(x_0, \mathrm{Fix}\,T)$:
$(k + 2)^2 \|x_{k+1} - x_k\|^2 \le \frac{2(6 + \pi^2)}{3}\,\mathrm{dist}(x_0, \mathrm{Fix}\,T)^2$.
-/
theorem halpern_lieder_self_vel_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty) (x₀ : H) (k : ℕ) :
    let x := halpernIter T x₀ (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) x₀
    ((k : ℝ) + 2) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 ≤
      (2 * (6 + Real.pi ^ 2) / 3) * Metric.infDist x₀ (Function.fixedPoints T) ^ 2 := by
  intro x
  have h := halpern_lieder_vel_sq_le hT hne x₀ x₀ k
  have hcancel : x₀ + T x₀ - (2 : ℝ) • x₀ = T x₀ - x₀ := by rw [two_smul]; abel
  dsimp only [x] at h ⊢
  rwa [hcancel, add_sub_cancel_right, infAnchorBound_self_eq_infDist] at h

/-- **Explicit convergence rates and strong convergence for inverse-linear Halpern step sizes**:
for $\alpha > 1$ and $\alpha_k = \frac{\alpha - 1}{k + \alpha}$, the Halpern iterates satisfy
$\|x_{k+1} - x_k\| = O(k^{-\min\{\alpha - 1, 1\}})$,
$\|x_{k+1} - T(x_{k+1})\| = O(k^{-\min\{\alpha - 1, 1\}})$, and $x_k \to \pi_{\mathrm{Fix}\,T}(v)$
strongly. -/
theorem halpern_inv_linear_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) (hne : (Function.fixedPoints T).Nonempty)
    (v x₀ : H) {α : ℝ} (hα : 1 < α) :
    let x := halpernIter T v (fun k : ℕ ↦ (α - 1) / ((k : ℝ) + α)) x₀
    ((fun k : ℕ ↦ ‖x (k + 1) - x k‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1)) ∧
      ((fun k : ℕ ↦ ‖x (k + 1) - T (x (k + 1))‖) =O[atTop]
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1)) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  intro x
  set s : ℕ → ℝ := fun k ↦ (α - 1) / ((k : ℝ) + α)
  have hs_halp : IsHalpernStepSeq s := isHalpernStepSeq_inv_linear hα
  obtain ⟨hs_Ioo, _, _⟩ := isHalpernStepSeq_iff.mp hs_halp
  have hs_Icc : ∀ k, s k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨(hs_Ioo k).1.le, (hs_Ioo k).2.le⟩
  have hc : 0 < α - 1 := sub_pos.mpr hα
  have hp_pos : 0 < min (α - 1) 1 := lt_min hc zero_lt_one
  have hp_le_one : min (α - 1) 1 ≤ 1 := min_le_right _ _
  set D₁ : ℝ := infAnchorBound (Function.fixedPoints T) x₀ v
  have hD₁_nn : 0 ≤ D₁ := infAnchorBound_nonneg (Function.fixedPoints T) x₀ v
  let ξ : ℕ → ℝ := fun k ↦ ‖x k - x (k - 1)‖
  have hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - (α - 1) / ((k : ℝ) + α)) * ξ k +
      (2 * (α - 1) * D₁) / (((k : ℝ) + α) * ((k : ℝ) + α - 1)) := by
    intro k hk
    have hvel := halpern_vel_le_infAnchorBound hT hne v hs_Icc x₀ hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel] at hvel ⊢
    have hm1 : (((m + 1 : ℕ) : ℝ) + α - 1) = (m : ℝ) + α := by push_cast; ring
    have hden1 : 0 < ((m + 1 : ℕ) : ℝ) + α := by positivity
    have hden0 : 0 < (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have habs_s : |s (m + 1) - s m| =
        (α - 1) / ((((m + 1 : ℕ) : ℝ) + α) * ((m : ℝ) + α)) := by
      dsimp [s]
      have hle_s : (α - 1) / (((m + 1 : ℕ) : ℝ) + α) ≤ (α - 1) / ((m : ℝ) + α) :=
        div_le_div_of_nonneg_left hc.le hden0 (by push_cast; linarith)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_s),
        div_sub_div _ _ hden0.ne' hden1.ne']
      congr 1 <;> [push_cast; skip] <;> ring
    dsimp only [ξ, x, D₁] at hvel ⊢
    rw [habs_s] at hvel
    rw [hm1]
    calc ‖x (m + 2) - x (m + 1)‖
        ≤ (1 - s (m + 1)) * ‖x (m + 1) - x m‖ +
            2 * D₁ * ((α - 1) / ((((m + 1 : ℕ) : ℝ) + α) * ((m : ℝ) + α))) := hvel
      _ = (1 - (α - 1) / (((m + 1 : ℕ) : ℝ) + α)) * ‖x (m + 1) - x m‖ +
            (2 * (α - 1) * D₁) / ((((m + 1 : ℕ) : ℝ) + α) * ((m : ℝ) + α)) := by
          dsimp [s]; ring
  have hvel_bound : ∃ C ≥ 0, ∀ k ≥ 1,
      ‖x (k + 1) - x k‖ ≤ C * (1 / (k : ℝ) ^ min (α - 1) 1) := by
    rcases lt_trichotomy (α - 1) 1 with h_lt | h_eq | h_gt
    · rw [min_eq_left h_lt.le]
      obtain ⟨C, hC_nn, hC⟩ := MonotoneEquation.polyak_exists_bound_of_lt_one
        (ξ := ξ) (b := α) (c := α - 1) (d := 2 * (α - 1) * D₁)
        (fun _ _ ↦ norm_nonneg _) (by linarith) (by positivity) hc h_lt hrec
      refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 := hC (k + 1) (Nat.succ_pos k)
      dsimp only [ξ] at hk1
      calc ‖x (k + 1) - x k‖
          ≤ C / (((k + 1 : ℕ) : ℝ) + α) ^ (α - 1) := hk1
        _ ≤ C / (k : ℝ) ^ (α - 1) :=
            div_le_div_of_nonneg_left hC_nn (Real.rpow_pos_of_pos hk_pos _)
              (Real.rpow_le_rpow hk_pos.le (by push_cast; linarith) hc.le)
        _ = C * (1 / (k : ℝ) ^ (α - 1)) := by ring
    · have hα2 : α = 2 := by linarith
      rw [h_eq, min_self]
      set M : ℝ := (2 * (6 + Real.pi ^ 2) / 3) * D₁ ^ 2 +
        ‖v + T x₀ - (2 : ℝ) • x₀‖ ^ 2 - ‖T x₀ - v‖ ^ 2
      refine ⟨Real.sqrt (max M 0), Real.sqrt_nonneg _, fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hs_eq : s = fun n : ℕ ↦ 1 / ((n : ℝ) + 2) := by
        funext n; dsimp [s]; rw [hα2]; norm_num
      have hx_eq : x = halpernIter T v (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) x₀ := by
        dsimp [x]; rw [← hs_eq]
      have hl := halpern_lieder_vel_sq_le hT hne v x₀ k
      rw [← hx_eq] at hl
      have hsq : (((k : ℝ) + 2) * ‖x (k + 1) - x k‖) ^ 2 ≤ max M 0 := by
        rw [mul_pow]; exact hl.trans (le_max_left M 0)
      have hprod_le := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))] at hprod_le
      have hdiv : ‖x (k + 1) - x k‖ ≤ Real.sqrt (max M 0) / ((k : ℝ) + 2) :=
        (le_div_iff₀' (by positivity)).mpr hprod_le
      calc ‖x (k + 1) - x k‖
          ≤ Real.sqrt (max M 0) / ((k : ℝ) + 2) := hdiv
        _ ≤ Real.sqrt (max M 0) / (k : ℝ) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hk_pos (by linarith)
        _ = Real.sqrt (max M 0) * (1 / (k : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    · rw [min_eq_right h_gt.le]
      obtain ⟨C, hC_nn, hC⟩ := MonotoneEquation.polyak_exists_bound_of_one_lt
        (ξ := ξ) (b := α) (c := α - 1) (d := 2 * (α - 1) * D₁)
        (fun _ _ ↦ norm_nonneg _) (by linarith) (by positivity) h_gt (by linarith) hrec
      refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 := hC (k + 1) (Nat.succ_pos k)
      dsimp only [ξ] at hk1
      calc ‖x (k + 1) - x k‖
          ≤ C / (((k + 1 : ℕ) : ℝ) + α) := hk1
        _ ≤ C / (k : ℝ) := div_le_div_of_nonneg_left hC_nn hk_pos (by push_cast; linarith)
        _ = C * (1 / (k : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
  obtain ⟨C, hC_nn, hC⟩ := hvel_bound
  have hvel_O : (fun k : ℕ ↦ ‖x (k + 1) - x k‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg k) _))]
    exact hC k hk
  have hres_bound : ∀ k ≥ 1, ‖x (k + 1) - T (x (k + 1))‖ ≤
      (C + 2 * D₁ * (α - 1)) * (1 / (k : ℝ) ^ min (α - 1) 1) := by
    intro k hk
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hres_k := halpern_residual_succ_le_infAnchorBound hT hne v hs_Icc x₀ k
    have h1s : (1 - s k) * ‖x (k + 1) - x k‖ ≤ ‖x (k + 1) - x k‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hs_Icc k).1])
    have hrpow_le : (k : ℝ) ^ min (α - 1) 1 ≤ (k : ℝ) + α := by
      calc (k : ℝ) ^ min (α - 1) 1
          ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1_real hp_le_one
        _ = (k : ℝ) := Real.rpow_one _
        _ ≤ (k : ℝ) + α := by linarith
    have hs_le : s k ≤ (α - 1) * (1 / (k : ℝ) ^ min (α - 1) 1) := by
      dsimp [s]; rw [mul_one_div]
      exact div_le_div_of_nonneg_left hc.le
        (Real.rpow_pos_of_pos (by linarith) _) hrpow_le
    have hmul_s := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 2 * D₁)
    have hv := hC k hk
    dsimp only [x, D₁, s] at hres_k hmul_s ⊢
    linarith [show C * (1 / (k : ℝ) ^ min (α - 1) 1) +
      2 * D₁ * ((α - 1) * (1 / (k : ℝ) ^ min (α - 1) 1)) =
      (C + 2 * D₁ * (α - 1)) * (1 / (k : ℝ) ^ min (α - 1) 1) by ring]
  have hres_O : (fun k : ℕ ↦ ‖x (k + 1) - T (x (k + 1))‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C + 2 * D₁ * (α - 1), eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg k) _))]
    exact hres_bound k hk
  have hres_succ_zero : Tendsto (fun k : ℕ ↦ ‖x (k + 1) - T (x (k + 1))‖) atTop (𝓝 0) := by
    have hinv_zero : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp_pos).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, hres_bound⟩)
      (by simpa using hinv_zero.const_mul (C + 2 * D₁ * (α - 1)))
  have hres_zero : Tendsto (fun k : ℕ ↦ ‖x k - T (x k)‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hres_succ_zero
  exact ⟨hvel_O, hres_O,
    halpern_tendsto_nearestPointProj_of_tendsto_residual_zero hT hne v hs_halp x₀ hres_zero⟩

end HalpernConvergence

end Papers.arxiv_2406_00852
