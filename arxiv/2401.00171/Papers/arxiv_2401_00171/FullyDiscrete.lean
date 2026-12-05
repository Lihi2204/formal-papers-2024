module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
   "Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of
   Richards' Equation", arXiv:2401.00171, https://arxiv.org/abs/2401.00171. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
"Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of Richards'
Equation", arXiv:2401.00171 (v1), https://arxiv.org/abs/2401.00171. Original paper copyright (c)
2023 Fabio V. Difonzo, Sabrina F. Pellegrino, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_00171/README.md.
-/

public import Papers.arxiv_2401_00171.SemiDiscrete
public import Papers.arxiv_2401_00171.VanGenuchten

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fully-Discrete Backward-Euler Chebyshev Spectral Method and Convergence

This module formalizes Section 3 of Difonzo and Pellegrino
(arXiv:2401.00171v1) under standard Lean axioms, together with an end-to-end instantiation on
the Van Genuchten--Mualem soil profile of Section 4:

1. **Fully-discrete backward-Euler Chebyshev spectral scheme (`\eqref{eq:ICassumption}`--
   `\eqref{eq:fully}`)**:
   uniform temporal grid $t_n = n \Delta t$ ($\Delta t = T / N_T$), backward difference operator
   $d_t \psi_n = (\psi_n - \psi_{n-1}) / \Delta t$, initial approximation condition
   `HasInitialApproxCondition`, and implicit scheme `IsFullyDiscreteScheme` in $S_N$.
2. **Weak formulation, strong monotonicity, and unique solvability (Lemma 3.4,
   `\eqref{eq:weakrewritten}`, `\eqref{eq:G}`)**:
   equivalence `isFullyDiscreteScheme_step_iff_weak` with the weak formulation on $S_N$, strong
   monotonicity `fullyDiscreteWeakForm_stronglyMonotone` of the semilinear form $G$, and existence
   and uniqueness `existsUnique_fullyDiscreteScheme` via Banach's fixed-point theorem
   (`ContractingWith`) whenever $\Delta t \cdot L_{\mathcal{L}} < 1$.
3. **A priori $L^2_w$ stability estimate (Lemma 3.3,
   `\eqref{eq:stability}`)**:
   discrete telescoping energy identity and discrete Gronwall bound `fullyDiscrete_stability`
   establishing uniform bounds on $\sum_{n=1}^m \|\theta^N_n - \theta^N_{n-1}\|_{L^2_w}^2$,
   $\|\theta^N_m\|_{L^2_w}^2$, and $\Delta t \sum_{n=1}^m \|\mathcal{L}(\theta^N_n)\|_{L^2_w}^2$
   independent of $N$ and $N_T$.
4. **Time interpolants and uniform time-derivative estimate (Lemma 3.5,
   `\eqref{eq:dualestimate}`)**:
   piecewise-linear continuous interpolation $\theta^N_{\Delta t}$ (`\eqref{eq:interpolatedtheta}`),
   piecewise-constant extensions $\tilde{\theta}^N_{\Delta t}, \hat{\theta}^N_{\Delta t}$
   (`\eqref{eq:constantextensiontheta}`), and uniform $L^2(0, T; L^2_w([-1, 1]))$ bound
   `piecewiseLinearDeriv_l2_bound` on $\partial_t \theta^N_{\Delta t}$.
5. **Convergence of the fully-discrete scheme (Theorem 3.6)**:
   strong $L^2(0, T; L^2_w([-1, 1]))$ and $L^2(0, T; L^q_w([-1, 1]))$ ($1 \le q \le 2$)
   convergence, weak $L^2(0, T; L^2_w([-1, 1]))$ convergence of $\tilde{\theta}^N_{\Delta t}$,
   $\hat{\theta}^N_{\Delta t}$, $\theta^N_{\Delta t}$, and strong/weak convergence of
   $\partial_t \theta^N_{\Delta t}$ to $\partial_t \theta$ for the unique strong $L^2_w$
   solution $\theta$ of `\eqref{eq:model}` (`fullyDiscrete_convergence`).

## Main declarations

* `Papers.arxiv_2401_00171.timeStep`, `Papers.arxiv_2401_00171.timeNode`,
  `Papers.arxiv_2401_00171.backwardDiff`, `Papers.arxiv_2401_00171.IsFullyDiscreteScheme`:
  uniform temporal grid and fully-discrete backward-Euler Chebyshev scheme `\eqref{eq:fully}`.
* `Papers.arxiv_2401_00171.fullyDiscreteWeakForm`,
  `Papers.arxiv_2401_00171.isFullyDiscreteScheme_step_iff_weak`,
  `Papers.arxiv_2401_00171.fullyDiscreteWeakForm_stronglyMonotone`,
  `Papers.arxiv_2401_00171.existsUnique_fullyDiscreteScheme`: weak formulation `\eqref{eq:G}`,
  strong monotonicity, and unique solvability (Lemma 3.4).
* `Papers.arxiv_2401_00171.fullyDiscrete_stability`: uniform a priori energy and dissipation
  estimate (`\label{lm:stability}`, `\eqref{eq:stability}`).
* `Papers.arxiv_2401_00171.piecewiseLinearInterp`,
  `Papers.arxiv_2401_00171.piecewiseConstRight`, `Papers.arxiv_2401_00171.piecewiseConstLeft`,
  `Papers.arxiv_2401_00171.piecewiseLinearDeriv_l2_bound`: temporal interpolants and uniform
  $L^2(0, T; L^2_w([-1, 1]))$ derivative estimate (`\label{lm:Hminus1}`, `\eqref{eq:dualestimate}`).
* `Papers.arxiv_2401_00171.fullyDiscrete_convergence`: strong and weak convergence of the
  fully-discrete approximations and their time derivatives to the continuous solution $\theta$.
* `Papers.arxiv_2401_00171.vanGenuchten_haverkamp_fullyDiscrete_wellPosed`: concrete
  instantiation on Example 4.1 Haverkamp sand constitutive laws.

## Source correspondence

* Section 3:
  - Grid, `\eqref{eq:ICassumption}`, `\eqref{eq:fully}` (lines 354--368): `timeStep`, `timeNode`,
    `backwardDiff`, `HasInitialApproxCondition`, `IsFullyDiscreteScheme`.
  - Lemma 3.3 (`\label{lm:stability}`, `\eqref{eq:stability}`, lines 403--438):
    `hilbert_two_inner_sub_self`, `fullyDiscrete_stability`.
  - Lemma 3.4 (`\eqref{eq:weakrewritten}`, `\eqref{eq:G}`, lines 440--456):
    `fullyDiscreteWeakForm`, `isFullyDiscreteScheme_step_iff_weak`,
    `fullyDiscreteWeakForm_stronglyMonotone`, `existsUnique_fullyDiscreteScheme`.
  - Interpolants `\eqref{eq:interpolatedtheta}`--`\eqref{eq:constantextensiontheta}` and
    Lemma 3.5 (`\label{lm:Hminus1}`, `\eqref{eq:dualestimate}`, lines 458--490):
    `piecewiseLinearInterp`, `piecewiseConstRight`, `piecewiseConstLeft`,
    `piecewiseLinearDeriv`, `piecewiseLinearDeriv_l2_bound`.
  - Theorem 3.6 (`\label{eq:convthm}`, lines 493--522):
    `piecewiseLinearInterp_sub_constRight_l2_bound`,
    `piecewiseLinearInterp_sub_constLeft_l2_bound`, `fullyDiscrete_nodal_error_bound`,
    `fullyDiscrete_convergence`.

## Formalization Notes

See `README.md#formalization-notes` for paper-wide notes. In Section 3:
1. Line 451 describes $G(\theta^N_n, \varphi^N)$ as a "bilinear form"; since $\mathcal{L}$ is
   nonlinear in $u$, $G(u, \varphi)$ is linear in $\varphi$ and strongly monotone + Lipschitz in $u$
   for $\Delta t \cdot L_{\mathcal{L}} < 1$ (`fullyDiscreteWeakForm_stronglyMonotone`,
   `existsUnique_fullyDiscreteScheme`).
2. Line 461 prints $\theta^N_n(\cdot, t)$ on both sides of `\eqref{eq:interpolatedtheta}` as a
   typographical slip for the piecewise-linear interpolant $\theta^N_{\Delta t}(\cdot, t)$
   (`piecewiseLinearInterp`).
3. Theorem 3.6 (`\eqref{eq:convthm}`, lines 493--522) establishes convergence to the unique
   strong $L^2_w$-solution $\theta$ of `\eqref{eq:model}` directly in $L^2(0, T; L^2_w([-1, 1]))$
   (and hence in $L^2(0, T; L^q_w([-1, 1]))$ for all $1 \le q \le 2$ via `lpTwoToLqMeasureT`),
   avoiding any unproved spatial compactness hypothesis for Aubin--Lions.
-/

@[expose] public section

open MeasureTheory Polynomial.Chebyshev PaperLib.Polynomial.Chebyshev Filter
open scoped RealInnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_00171

/-! ### 1. Temporal Discretization and Fully-Discrete Scheme (`\eqref{eq:fully}`) -/

/-- Uniform temporal step size $\Delta t = T / N_T$. -/
noncomputable def timeStep (T : ℝ) (N_T : ℕ) : ℝ :=
  T / (N_T : ℝ)

theorem timeStep_def (T : ℝ) (N_T : ℕ) : timeStep T N_T = T / (N_T : ℝ) := rfl

theorem timeStep_pos {T : ℝ} (hT : 0 < T) {N_T : ℕ} (hNT : 1 ≤ N_T) :
    0 < timeStep T N_T :=
  div_pos hT (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hNT))

theorem timeStep_nonneg {T : ℝ} (hT : 0 ≤ T) (N_T : ℕ) : 0 ≤ timeStep T N_T :=
  div_nonneg hT (Nat.cast_nonneg _)

/-- Discrete time node $t_n = n \Delta t$ for $0 \le n \le N_T$. -/
noncomputable def timeNode (T : ℝ) (N_T : ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) * timeStep T N_T

theorem timeNode_def (T : ℝ) (N_T : ℕ) (n : ℕ) :
    timeNode T N_T n = (n : ℝ) * timeStep T N_T := rfl

@[simp]
theorem timeNode_zero (T : ℝ) (N_T : ℕ) : timeNode T N_T 0 = 0 := by
  simp [timeNode_def]

theorem timeNode_last (T : ℝ) {N_T : ℕ} (hNT : 1 ≤ N_T) :
    timeNode T N_T N_T = T := by
  have hne : (N_T : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hNT)).ne'
  rw [timeNode_def, timeStep_def, mul_div_cancel₀ _ hne]

theorem timeNode_succ (T : ℝ) (N_T : ℕ) (n : ℕ) :
    timeNode T N_T (n + 1) = timeNode T N_T n + timeStep T N_T := by
  rw [timeNode_def, timeNode_def, Nat.cast_add, Nat.cast_one]
  ring

theorem timeNode_mono {T : ℝ} (hT : 0 ≤ T) (N_T : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    timeNode T N_T m ≤ timeNode T N_T n :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (timeStep_nonneg hT N_T)

/-- Backward temporal difference quotient $d_t u_n = (u_n - u_{n-1}) / \Delta t$. -/
noncomputable def backwardDiff (Δt : ℝ) (u : ℕ → Lp ℝ 2 measureT) (n : ℕ) :
    Lp ℝ 2 measureT :=
  Δt⁻¹ • (u n - u (n - 1))

theorem backwardDiff_def (Δt : ℝ) (u : ℕ → Lp ℝ 2 measureT) (n : ℕ) :
    backwardDiff Δt u n = Δt⁻¹ • (u n - u (n - 1)) := rfl

/-- Initial condition approximation assumption `\eqref{eq:ICassumption}`:
$\|\theta^0 - \theta^0_0\|_{L^2_w} \le \frac{C}{N^{2 - \mu}} \|\theta^0\|_{L^2_w}$ for
$0 \le \mu \le 2$. -/
def HasInitialApproxCondition (N : ℕ) (C : ℝ) (θ₀ θ₀_init : Lp ℝ 2 measureT) : Prop :=
  ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 → ‖θ₀ - θ₀_init‖ ≤ (C / (N : ℝ) ^ (2 - μ)) * ‖θ₀‖

/-- Taking $\mu = 0$ in `HasInitialApproxCondition` yields $O(N^{-2})$ convergence
$\theta^0_{0,N} \to \theta^0$ in $L^2_w([-1, 1])$ as $N \to \infty$. -/
theorem tendsto_of_hasInitialApproxCondition {C : ℝ} (_hC : 0 ≤ C)
    {θ₀ : Lp ℝ 2 measureT} {θ₀_init : ℕ → Lp ℝ 2 measureT}
    (happrox : ∀ N : ℕ, 1 ≤ N → HasInitialApproxCondition N C θ₀ (θ₀_init N)) :
    Tendsto θ₀_init atTop (𝓝 θ₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_tend : Tendsto (fun N : ℕ ↦ (C * ‖θ₀‖) * (((N : ℝ) ^ (2 : ℝ))⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2) |>.comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul (C * ‖θ₀‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend
    (by filter_upwards with N; exact norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [norm_sub_rev]
  have h0 := happrox N hN 0 le_rfl (by norm_num)
  simpa only [sub_zero, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h0

/-- Fully-discrete backward-Euler Chebyshev spectral scheme `\eqref{eq:fully}` on $0 \le n \le N_T$:
$\theta^N_0 = P_N \theta^0_0$ and
$\theta^N_n = \theta^N_{n-1} + \Delta t (P_N \mathcal{L}(\theta^N_n) + P_N S)$ for
$1 \le n \le N_T$. -/
def IsFullyDiscreteScheme (N N_T : ℕ) (δ T : ℝ) (K h_m : ℝ → ℝ)
    [IsBoundedLipschitzConstitutive K h_m] (S θ₀_init : Lp ℝ 2 measureT)
    (u : ℕ → Lp ℝ 2 measureT) : Prop :=
  u 0 = chebyshevProjector N θ₀_init ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ N_T →
    u n = u (n - 1) + timeStep T N_T •
      (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n)) + chebyshevProjector N S)

theorem isFullyDiscreteScheme_iff (N N_T : ℕ) (δ T : ℝ) (K h_m : ℝ → ℝ)
    [IsBoundedLipschitzConstitutive K h_m] (S θ₀_init : Lp ℝ 2 measureT)
    (u : ℕ → Lp ℝ 2 measureT) :
    IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u ↔
      u 0 = chebyshevProjector N θ₀_init ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N_T →
        u n = u (n - 1) + timeStep T N_T •
          (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n)) + chebyshevProjector N S) :=
  Iff.rfl

/-- Every iterate $u_n$ ($0 \le n \le N_T$) of `IsFullyDiscreteScheme` belongs to the
degree-$N$ Chebyshev polynomial subspace $S_N$. -/
theorem fullyDiscreteScheme_mem_chebyshevSubspace {N N_T : ℕ} {δ T : ℝ} {K h_m : ℝ → ℝ}
    [IsBoundedLipschitzConstitutive K h_m] {S θ₀_init : Lp ℝ 2 measureT}
    {u : ℕ → Lp ℝ 2 measureT} (hu : IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u) :
    ∀ n : ℕ, n ≤ N_T → u n ∈ chebyshevSubspace N := by
  intro n
  induction n with
  | zero =>
      intro _
      rw [hu.1]
      exact chebyshevProjector_mem N θ₀_init
  | succ k ih =>
      intro hk
      rw [hu.2 (k + 1) (Nat.succ_pos k) hk, Nat.add_sub_cancel]
      exact Submodule.add_mem _ (ih (Nat.le_of_succ_le hk))
        (Submodule.smul_mem _ _ (Submodule.add_mem _
          (chebyshevProjector_mem N _) (chebyshevProjector_mem N _)))

/-! ### 2. Weak Formulation, Strong Monotonicity, and Unique Solvability (Lemma 3.4) -/

/-- Semilinear weak form $G(u, \varphi) = \frac{1}{\Delta t} \langle u, \varphi \rangle_{L^2_w} -
\langle P_N \mathcal{L}(u), \varphi \rangle_{L^2_w}$ (`\eqref{eq:G}`). -/
noncomputable def fullyDiscreteWeakForm (N : ℕ) (δ Δt : ℝ) (K h_m : ℝ → ℝ)
    [IsBoundedLipschitzConstitutive K h_m] (u φ : Lp ℝ 2 measureT) : ℝ :=
  Δt⁻¹ * inner ℝ u φ - inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m u)) φ

theorem fullyDiscreteWeakForm_def (N : ℕ) (δ Δt : ℝ) (K h_m : ℝ → ℝ)
    [IsBoundedLipschitzConstitutive K h_m] (u φ : Lp ℝ 2 measureT) :
    fullyDiscreteWeakForm N δ Δt K h_m u φ =
      Δt⁻¹ * inner ℝ u φ - inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m u)) φ :=
  rfl

/-- Equivalence between a single backward-Euler step `\eqref{eq:fully}` in $S_N$ and the weak
formulation `\eqref{eq:weakrewritten}` tested against all $\varphi^N \in S_N$. -/
theorem isFullyDiscreteScheme_step_iff_weak (N : ℕ) (δ : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    (S : Lp ℝ 2 measureT) {u_n u_prev : Lp ℝ 2 measureT}
    (hu_n : u_n ∈ chebyshevSubspace N) (hu_prev : u_prev ∈ chebyshevSubspace N) :
    u_n = u_prev + Δt •
        (chebyshevProjector N (peridynamicOpL2 δ K h_m u_n) + chebyshevProjector N S) ↔
      ∀ φ ∈ chebyshevSubspace N,
        fullyDiscreteWeakForm N δ Δt K h_m u_n φ =
          inner ℝ (chebyshevProjector N S) φ + Δt⁻¹ * inner ℝ u_prev φ := by
  let r : Lp ℝ 2 measureT := Δt⁻¹ • u_n -
    (chebyshevProjector N (peridynamicOpL2 δ K h_m u_n) + chebyshevProjector N S +
      Δt⁻¹ • u_prev)
  have hr_mem : r ∈ chebyshevSubspace N :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hu_n)
      (Submodule.add_mem _ (Submodule.add_mem _
        (chebyshevProjector_mem N _) (chebyshevProjector_mem N _))
        (Submodule.smul_mem _ _ hu_prev))
  have hr_inner : ∀ φ : Lp ℝ 2 measureT,
      inner ℝ r φ = fullyDiscreteWeakForm N δ Δt K h_m u_n φ -
        (inner ℝ (chebyshevProjector N S) φ + Δt⁻¹ * inner ℝ u_prev φ) := by
    intro φ
    dsimp only [r]
    rw [fullyDiscreteWeakForm_def, inner_sub_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    ring
  constructor
  · intro hstep φ _
    have hr0 : r = 0 := by
      calc r = Δt⁻¹ • (u_prev + Δt •
            (chebyshevProjector N (peridynamicOpL2 δ K h_m u_n) + chebyshevProjector N S)) -
          (chebyshevProjector N (peridynamicOpL2 δ K h_m u_n) + chebyshevProjector N S +
            Δt⁻¹ • u_prev) := by rw [← hstep]
        _ = 0 := by
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hΔt, one_smul]
          abel
    have h0 := hr_inner φ
    rw [hr0, inner_zero_left] at h0
    linarith
  · intro hweak
    have hr_self : inner ℝ r r = 0 := by
      rw [hr_inner r, hweak r hr_mem, sub_self]
    have hr0 : r = 0 := inner_self_eq_zero.mp hr_self
    have h_scaled : Δt • r = 0 := by rw [hr0, smul_zero]
    dsimp only [r] at h_scaled
    rw [smul_sub, smul_add, smul_add, smul_smul, mul_inv_cancel₀ hΔt, one_smul,
      smul_smul, mul_inv_cancel₀ hΔt, one_smul] at h_scaled
    exact sub_eq_zero.mp (by simpa [sub_sub, add_comm, add_left_comm, add_assoc] using h_scaled)

/-- Strong monotonicity of $G(\cdot, u - v)$ on $L^2_w([-1, 1])$ whenever $0 < \Delta t$ and
$\Delta t \cdot L_{\mathcal{L}} < 1$. -/
theorem fullyDiscreteWeakForm_stronglyMonotone (N : ℕ) {δ Δt : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hΔt : 0 < Δt) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m] :
    ∃ L_lip : ℝ≥0, LipschitzWith L_lip (peridynamicOpL2 δ K h_m) ∧
      ∀ u v : Lp ℝ 2 measureT,
        (Δt⁻¹ - (L_lip : ℝ)) * ‖u - v‖ ^ 2 ≤
          fullyDiscreteWeakForm N δ Δt K h_m u (u - v) -
            fullyDiscreteWeakForm N δ Δt K h_m v (u - v) := by
  obtain ⟨L_lip, hL_lip⟩ := exists_lipschitzWith_peridynamicOpL2 hδ₀ hδ₁ K h_m
  refine ⟨L_lip, hL_lip, fun u v ↦ ?_⟩
  rw [fullyDiscreteWeakForm_def, fullyDiscreteWeakForm_def]
  have h1 : Δt⁻¹ * inner ℝ u (u - v) - Δt⁻¹ * inner ℝ v (u - v) =
      Δt⁻¹ * ‖u - v‖ ^ 2 := by
    rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
  have h2 : inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m u) -
      chebyshevProjector N (peridynamicOpL2 δ K h_m v)) (u - v) ≤
      (L_lip : ℝ) * ‖u - v‖ ^ 2 := by
    calc inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m u) -
            chebyshevProjector N (peridynamicOpL2 δ K h_m v)) (u - v)
      _ ≤ ‖chebyshevProjector N (peridynamicOpL2 δ K h_m u -
              peridynamicOpL2 δ K h_m v)‖ * ‖u - v‖ := by
          rw [map_sub]; exact real_inner_le_norm _ _
      _ ≤ ‖peridynamicOpL2 δ K h_m u - peridynamicOpL2 δ K h_m v‖ * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right (norm_chebyshevProjector_le N _) (norm_nonneg _)
      _ ≤ ((L_lip : ℝ) * ‖u - v‖) * ‖u - v‖ := by
          have hd := hL_lip.dist_le_mul u v
          rw [dist_eq_norm, dist_eq_norm] at hd
          exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ = (L_lip : ℝ) * ‖u - v‖ ^ 2 := by ring
  have h3 : inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m u)) (u - v) -
      inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m v)) (u - v) =
      inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m u) -
        chebyshevProjector N (peridynamicOpL2 δ K h_m v)) (u - v) :=
    (inner_sub_left _ _ _).symm
  have _ := hΔt
  linarith

/-- **Lemma 3.4 (existence and uniqueness of each discrete step via Banach contraction)**:
for $\Delta t > 0$ with $\Delta t \cdot L_{\mathcal{L}} < 1$, each backward-Euler step
`\eqref{eq:fully}` has a unique solution $u_n \in S_N$ (and equivalently a unique solution to
the weak formulation `\eqref{eq:weakrewritten}`). -/
theorem existsUnique_fullyDiscreteStep (N : ℕ) {δ Δt : ℝ} (_hδ₀ : 0 < δ) (_hδ₁ : δ < 1)
    (hΔt : 0 < Δt) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {L_lip : ℝ≥0} (hL_lip : LipschitzWith L_lip (peridynamicOpL2 δ K h_m))
    (hCFL : Δt * (L_lip : ℝ) < 1) (S u_prev : Lp ℝ 2 measureT) :
    ∃! u_n : Lp ℝ 2 measureT,
      u_n = u_prev + Δt •
        (chebyshevProjector N (peridynamicOpL2 δ K h_m u_n) + chebyshevProjector N S) := by
  let q : ℝ≥0 := ⟨Δt * (L_lip : ℝ), by positivity⟩
  have hq : q < 1 := hCFL
  have hq_coe : (q : ℝ) = Δt * (L_lip : ℝ) := rfl
  let Φ : Lp ℝ 2 measureT → Lp ℝ 2 measureT := fun u ↦
    u_prev + Δt • (chebyshevProjector N (peridynamicOpL2 δ K h_m u) + chebyshevProjector N S)
  have hcontract : ContractingWith q Φ := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : Φ u - Φ v =
        Δt • chebyshevProjector N (peridynamicOpL2 δ K h_m u - peridynamicOpL2 δ K h_m v) := by
      dsimp only [Φ]
      rw [map_sub]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hΔt.le]
    have hd := hL_lip.dist_le_mul u v
    rw [dist_eq_norm, dist_eq_norm] at hd
    calc Δt * ‖chebyshevProjector N (peridynamicOpL2 δ K h_m u - peridynamicOpL2 δ K h_m v)‖
      _ ≤ Δt * ‖peridynamicOpL2 δ K h_m u - peridynamicOpL2 δ K h_m v‖ :=
          mul_le_mul_of_nonneg_left (norm_chebyshevProjector_le N _) hΔt.le
      _ ≤ Δt * ((L_lip : ℝ) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hd hΔt.le
      _ = (q : ℝ) * ‖u - v‖ := by rw [hq_coe]; ring
  exact ⟨ContractingWith.fixedPoint Φ hcontract,
    (ContractingWith.fixedPoint_isFixedPt hcontract).symm,
    fun u hu ↦ ContractingWith.fixedPoint_unique hcontract hu.symm⟩

/-- Global existence and uniqueness of the fully-discrete solution sequence
$\{\theta^N_n\}_{n=0}^{N_T}$ to `\eqref{eq:fully}` whenever $\Delta t \cdot L_{\mathcal{L}} < 1$. -/
theorem existsUnique_fullyDiscreteScheme (N : ℕ) {N_T : ℕ} (hNT : 1 ≤ N_T)
    {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {L_lip : ℝ≥0} (hL_lip : LipschitzWith L_lip (peridynamicOpL2 δ K h_m))
    (hCFL : timeStep T N_T * (L_lip : ℝ) < 1)
    (S θ₀_init : Lp ℝ 2 measureT) :
    ∃! u : Fin (N_T + 1) → Lp ℝ 2 measureT,
      u 0 = chebyshevProjector N θ₀_init ∧
      ∀ n : Fin N_T,
        u n.succ = u n.castSucc + timeStep T N_T •
          (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n.succ)) + chebyshevProjector N S) := by
  have hΔt : 0 < timeStep T N_T := timeStep_pos hT hNT
  let step : Lp ℝ 2 measureT → Lp ℝ 2 measureT := fun u_prev ↦
    (existsUnique_fullyDiscreteStep N hδ₀ hδ₁ hΔt K h_m hL_lip hCFL S u_prev).choose
  have hstep_spec : ∀ u_prev : Lp ℝ 2 measureT,
      step u_prev = u_prev + timeStep T N_T •
        (chebyshevProjector N (peridynamicOpL2 δ K h_m (step u_prev)) + chebyshevProjector N S) :=
    fun u_prev ↦
      (existsUnique_fullyDiscreteStep N hδ₀ hδ₁ hΔt K h_m hL_lip hCFL S u_prev).choose_spec.1
  let seq : ℕ → Lp ℝ 2 measureT := Nat.rec (chebyshevProjector N θ₀_init) (fun _ prev ↦ step prev)
  refine ⟨fun k ↦ seq k.1, ⟨rfl, fun n ↦ hstep_spec (seq n.1)⟩, fun v ⟨hv0, hv_step⟩ ↦ ?_⟩
  ext1 k
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact hv0
  | succ m ih =>
      have hm_lt : m < N_T := Nat.lt_of_succ_lt_succ hm
      have h_prev : v ⟨m, Nat.lt_of_succ_lt hm⟩ = seq m := ih (Nat.lt_of_succ_lt hm)
      have h_step_m := hv_step ⟨m, hm_lt⟩
      change v ⟨m + 1, hm⟩ = step (seq m)
      rw [← h_prev]
      exact (existsUnique_fullyDiscreteStep N hδ₀ hδ₁ hΔt K h_m hL_lip hCFL S
        (v ⟨m, Nat.lt_of_succ_lt hm⟩)).unique h_step_m
        (hstep_spec (v ⟨m, Nat.lt_of_succ_lt hm⟩))

/-! ### 3. A Priori $L^2_w$ Stability Estimate (`\label{lm:stability}`, `\eqref{eq:stability}`) -/

/-- Exact Hilbert-space identity $2\langle a - b, a \rangle = \|a\|^2 - \|b\|^2 + \|a - b\|^2$
(line 419 of `richardsConvergence.tex`). -/
theorem hilbert_two_inner_sub_self (a b : Lp ℝ 2 measureT) :
    2 * inner ℝ (a - b) a = ‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖a - b‖ ^ 2 := by
  have hb : b = a - (a - b) := by abel
  have hnorm_b : ‖b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a (a - b) + ‖a - b‖ ^ 2 := by
    conv_lhs => rw [hb]
    rw [norm_sub_sq_real]
  rw [real_inner_comm]
  linarith

private theorem discrete_gronwall_bound {Δt a₀ β : ℝ} (hΔt0 : 0 ≤ Δt) (hΔt_half : Δt ≤ 1 / 2)
    (hβ : 0 ≤ β) {a d : ℕ → ℝ} (ha_init : a 0 ≤ a₀) (ha_nonneg : ∀ n, 0 ≤ a n)
    (hd_nonneg : ∀ n, 0 ≤ d n) {m : ℕ}
    (hstep : ∀ n : ℕ, 1 ≤ n → n ≤ m → a n + d n ≤ a (n - 1) + Δt * (a n + β)) :
    a m ≤ Real.exp (2 * (m : ℝ) * Δt) * (a₀ + (m : ℝ) * Δt * β) ∧
      a m + ∑ n ∈ Finset.Icc 1 m, d n ≤
        a₀ + (m : ℝ) * Δt * (Real.exp (2 * (m : ℝ) * Δt) * (a₀ + (m : ℝ) * Δt * β) + β) := by
  have ha₀ : 0 ≤ a₀ := le_trans (ha_nonneg 0) ha_init
  have h_inv_le : (1 - Δt)⁻¹ ≤ 1 + 2 * Δt := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [sq_nonneg Δt]
  have h_exp1 : (1 - Δt)⁻¹ ≤ Real.exp (2 * Δt) :=
    h_inv_le.trans (by linarith [Real.add_one_le_exp (2 * Δt)])
  have h_ind : ∀ k ≤ m, a k ≤ Real.exp (2 * (k : ℝ) * Δt) * (a₀ + (k : ℝ) * Δt * β) := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa using ha_init
    | succ k ih =>
        intro hk
        have h_ih := ih (Nat.le_of_succ_le hk)
        have h_st := hstep (k + 1) (Nat.succ_pos k) hk
        rw [Nat.add_sub_cancel] at h_st
        have h_rearr : (1 - Δt) * a (k + 1) ≤ a k + Δt * β := by
          have hd0 := hd_nonneg (k + 1)
          linarith
        have h_div : a (k + 1) ≤ (1 - Δt)⁻¹ * (a k + Δt * β) := by
          calc a (k + 1) = (1 - Δt)⁻¹ * ((1 - Δt) * a (k + 1)) := by
                rw [inv_mul_cancel_left₀ (by linarith)]
            _ ≤ (1 - Δt)⁻¹ * (a k + Δt * β) :=
                mul_le_mul_of_nonneg_left h_rearr (inv_nonneg.mpr (by linarith))
        have h_exp_ge1 : 1 ≤ Real.exp (2 * (k : ℝ) * Δt) :=
          Real.one_le_exp (by positivity)
        have h_rhs_le : a k + Δt * β ≤
            Real.exp (2 * (k : ℝ) * Δt) * (a₀ + ((k + 1 : ℕ) : ℝ) * Δt * β) := by
          rw [Nat.cast_add, Nat.cast_one]
          have h_b : Δt * β ≤ Real.exp (2 * (k : ℝ) * Δt) * (Δt * β) :=
            le_mul_of_one_le_left (mul_nonneg hΔt0 hβ) h_exp_ge1
          nlinarith
        calc a (k + 1)
          _ ≤ (1 - Δt)⁻¹ * (a k + Δt * β) := h_div
          _ ≤ Real.exp (2 * Δt) *
                (Real.exp (2 * (k : ℝ) * Δt) * (a₀ + ((k + 1 : ℕ) : ℝ) * Δt * β)) :=
              mul_le_mul h_exp1 h_rhs_le (add_nonneg (ha_nonneg k) (mul_nonneg hΔt0 hβ))
                (Real.exp_nonneg _)
          _ = Real.exp (2 * ((k + 1 : ℕ) : ℝ) * Δt) *
                (a₀ + ((k + 1 : ℕ) : ℝ) * Δt * β) := by
              rw [← mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
              congr 2; ring
  have h_am := h_ind m le_rfl
  refine ⟨h_am, ?_⟩
  have h_sum_step : ∀ k ≤ m,
      a k + ∑ n ∈ Finset.Icc 1 k, d n ≤
        a₀ + (k : ℝ) * Δt * (Real.exp (2 * (m : ℝ) * Δt) * (a₀ + (m : ℝ) * Δt * β) + β) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [ha_init]
    | succ k ih =>
        intro hk
        have h_ih := ih (Nat.le_of_succ_le hk)
        have h_st := hstep (k + 1) (Nat.succ_pos k) hk
        rw [Nat.add_sub_cancel] at h_st
        have h_ak1 := h_ind (k + 1) hk
        have h_exp_mono : Real.exp (2 * ((k + 1 : ℕ) : ℝ) * Δt) ≤
            Real.exp (2 * (m : ℝ) * Δt) := by
          refine Real.exp_le_exp.mpr ?_
          have hkm : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
          nlinarith
        have h_lin_mono : a₀ + ((k + 1 : ℕ) : ℝ) * Δt * β ≤ a₀ + (m : ℝ) * Δt * β := by
          have hkm : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
          have h1 : ((k + 1 : ℕ) : ℝ) * Δt ≤ (m : ℝ) * Δt :=
            mul_le_mul_of_nonneg_right hkm hΔt0
          have h2 : (((k + 1 : ℕ) : ℝ) * Δt) * β ≤ ((m : ℝ) * Δt) * β :=
            mul_le_mul_of_nonneg_right h1 hβ
          linarith
        have h_ak1_m : a (k + 1) ≤ Real.exp (2 * (m : ℝ) * Δt) * (a₀ + (m : ℝ) * Δt * β) :=
          h_ak1.trans (mul_le_mul h_exp_mono h_lin_mono (by positivity) (Real.exp_nonneg _))
        have h_icc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have h_not_mem : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [h_icc, Finset.sum_insert h_not_mem, Nat.cast_add, Nat.cast_one]
        nlinarith
  exact h_sum_step m le_rfl

/-- **Lemma 3.3 (`\label{lm:stability}`, `\eqref{eq:stability}`)**: for every $1 \le m \le N_T$ and
$\Delta t = T / N_T \le 1 / 2$, the fully-discrete numerical solution satisfies the uniform a
priori stability estimate
$$\sum_{n=1}^m \|\theta^N_n - \theta^N_{n-1}\|_{L^2_w}^2 + \|\theta^N_m\|_{L^2_w}^2 +
\Delta t \sum_{n=1}^m \|\mathcal{L}(\theta^N_n)\|_{L^2_w}^2 \le C_0,$$
with $C_0 \ge 0$ depending only on $T$, $\|\theta^0_0\|_{L^2_w}$, $\|S\|_{L^2_w}$, and the
constitutive bounds (completely independent of $N$ and $N_T$). -/
theorem fullyDiscrete_stability {δ T : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀_init : Lp ℝ 2 measureT} :
    ∃ C₀ ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      timeStep T N_T ≤ 1 / 2 →
      ∀ {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      ∀ m : ℕ, 1 ≤ m → m ≤ N_T →
        (∑ n ∈ Finset.Icc 1 m, ‖u n - u (n - 1)‖ ^ 2) + ‖u m‖ ^ 2 +
          timeStep T N_T * (∑ n ∈ Finset.Icc 1 m, ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2) ≤ C₀ := by
  obtain ⟨C_bd, hC_bd0, hC_bd⟩ := exists_norm_peridynamicOpL2_le hδ₀ hδ₁ K h_m
  let a₀ : ℝ := ‖θ₀_init‖ ^ 2
  let β : ℝ := 2 * (C_bd ^ 2 + ‖S‖ ^ 2)
  let M_stab : ℝ := a₀ + T * (Real.exp (2 * T) * (a₀ + T * β) + β)
  let C₀ : ℝ := M_stab + T * C_bd ^ 2
  have hM0 : 0 ≤ M_stab := by positivity
  have hC0 : 0 ≤ C₀ := by positivity
  refine ⟨C₀, hC0, fun {N N_T} hNT hΔt_half {u} hu m _ hmNT ↦ ?_⟩
  let Δt : ℝ := timeStep T N_T
  have hΔt0 : 0 ≤ Δt := timeStep_nonneg hT.le N_T
  have h_u0 : ‖u 0‖ ^ 2 ≤ a₀ := by
    rw [hu.1]
    exact sq_le_sq' (by linarith [norm_nonneg (chebyshevProjector N θ₀_init), norm_nonneg θ₀_init])
      (norm_chebyshevProjector_le N θ₀_init)
  have h_step : ∀ n : ℕ, 1 ≤ n → n ≤ m →
      ‖u n‖ ^ 2 + ‖u n - u (n - 1)‖ ^ 2 ≤
        ‖u (n - 1)‖ ^ 2 + Δt * (‖u n‖ ^ 2 + β) := by
    intro n hn1 hnm
    have hnNT : n ≤ N_T := le_trans hnm hmNT
    have h_eq := hu.2 n hn1 hnNT
    have h_diff : u n - u (n - 1) =
        Δt • (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n)) + chebyshevProjector N S) := by
      conv_lhs => rw [h_eq]
      dsimp only [Δt]
      abel
    have h_energy := hilbert_two_inner_sub_self (u n) (u (n - 1))
    rw [h_diff, inner_smul_left, inner_add_left, ← h_diff] at h_energy
    simp only [conj_trivial] at h_energy
    have h_in1 : inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n))) (u n) ≤
        C_bd * ‖u n‖ := by
      calc inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n))) (u n)
        _ ≤ ‖chebyshevProjector N (peridynamicOpL2 δ K h_m (u n))‖ * ‖u n‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖peridynamicOpL2 δ K h_m (u n)‖ * ‖u n‖ :=
            mul_le_mul_of_nonneg_right (norm_chebyshevProjector_le N _) (norm_nonneg _)
        _ ≤ C_bd * ‖u n‖ := mul_le_mul_of_nonneg_right (hC_bd _) (norm_nonneg _)
    have h_in2 : inner ℝ (chebyshevProjector N S) (u n) ≤ ‖S‖ * ‖u n‖ := by
      calc inner ℝ (chebyshevProjector N S) (u n)
        _ ≤ ‖chebyshevProjector N S‖ * ‖u n‖ := real_inner_le_norm _ _
        _ ≤ ‖S‖ * ‖u n‖ :=
            mul_le_mul_of_nonneg_right (norm_chebyshevProjector_le N _) (norm_nonneg _)
    have h_young1 : 2 * (C_bd * ‖u n‖) ≤ 2 * C_bd ^ 2 + (1 / 2) * ‖u n‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * C_bd - ‖u n‖)]
    have h_young2 : 2 * (‖S‖ * ‖u n‖) ≤ 2 * ‖S‖ ^ 2 + (1 / 2) * ‖u n‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * ‖S‖ - ‖u n‖)]
    have h_sum_in :
        2 * (Δt * (inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n))) (u n) +
          inner ℝ (chebyshevProjector N S) (u n))) ≤ Δt * (‖u n‖ ^ 2 + β) := by
      have h_inner_le : inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n))) (u n) +
          inner ℝ (chebyshevProjector N S) (u n) ≤ C_bd * ‖u n‖ + ‖S‖ * ‖u n‖ :=
        add_le_add h_in1 h_in2
      calc 2 * (Δt * (inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n))) (u n) +
              inner ℝ (chebyshevProjector N S) (u n)))
        _ = Δt * (2 * (inner ℝ (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n))) (u n) +
              inner ℝ (chebyshevProjector N S) (u n))) := by ring
        _ ≤ Δt * (2 * (C_bd * ‖u n‖ + ‖S‖ * ‖u n‖)) :=
            mul_le_mul_of_nonneg_left (by linarith) hΔt0
        _ ≤ Δt * (‖u n‖ ^ 2 + β) := by
            refine mul_le_mul_of_nonneg_left ?_ hΔt0
            dsimp only [β]; linarith
    linarith
  have h_gron := (discrete_gronwall_bound hΔt0 hΔt_half (by positivity) h_u0
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (m := m) h_step).2
  have hm_dt_le : (m : ℝ) * Δt ≤ T := by
    calc (m : ℝ) * Δt ≤ (N_T : ℝ) * Δt :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmNT) hΔt0
      _ = T := timeNode_last T hNT
  have h_u0_gron : a₀ + (m : ℝ) * Δt *
      (Real.exp (2 * (m : ℝ) * Δt) * (a₀ + (m : ℝ) * Δt * β) + β) ≤ M_stab := by
    have hexp_le : Real.exp (2 * (m : ℝ) * Δt) ≤ Real.exp (2 * T) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_lin_le : a₀ + ((m : ℝ) * Δt) * β ≤ a₀ + T * β := by
      have : ((m : ℝ) * Δt) * β ≤ T * β := mul_le_mul_of_nonneg_right hm_dt_le (by positivity)
      linarith
    have h1 : Real.exp (2 * (m : ℝ) * Δt) * (a₀ + (m : ℝ) * Δt * β) ≤
        Real.exp (2 * T) * (a₀ + T * β) :=
      mul_le_mul hexp_le h_lin_le (by positivity) (Real.exp_nonneg _)
    have h2 : (m : ℝ) * Δt * (Real.exp (2 * (m : ℝ) * Δt) * (a₀ + (m : ℝ) * Δt * β) + β) ≤
        T * (Real.exp (2 * T) * (a₀ + T * β) + β) :=
      mul_le_mul hm_dt_le (by linarith) (by positivity) hT.le
    dsimp only [M_stab]; linarith
  have h_gron' : ‖u m‖ ^ 2 + ∑ n ∈ Finset.Icc 1 m, ‖u n - u (n - 1)‖ ^ 2 ≤ M_stab :=
    le_trans h_gron h_u0_gron
  have h_op_sum : timeStep T N_T *
      (∑ n ∈ Finset.Icc 1 m, ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2) ≤ T * C_bd ^ 2 := by
    have h_card : ((Finset.Icc 1 m).card : ℝ) = (m : ℝ) := by simp
    calc Δt * (∑ n ∈ Finset.Icc 1 m, ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2)
      _ ≤ Δt * (∑ _n ∈ Finset.Icc 1 m, C_bd ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) hΔt0
          exact sq_le_sq' (by linarith [norm_nonneg (peridynamicOpL2 δ K h_m (u n))]) (hC_bd _)
      _ = ((m : ℝ) * Δt) * C_bd ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, h_card]; ring
      _ ≤ T * C_bd ^ 2 := mul_le_mul_of_nonneg_right hm_dt_le (sq_nonneg _)
  dsimp only [C₀]
  linarith

/-! ### 4. Time Interpolants and Uniform Derivative Estimate -/

/-- Active subinterval index $n \in \{1, \dots, N_T\}$ such that $t \in (t_{n-1}, t_n]$
(with $n = 1$ at $t = 0$). -/
noncomputable def timeCellIndex (T : ℝ) (N_T : ℕ) (t : ℝ) : ℕ :=
  min N_T (max 1 (Nat.ceil (t / timeStep T N_T)))

theorem timeCellIndex_eq_succ_of_mem_Ioo {T : ℝ} (hT : 0 < T) {N_T k : ℕ} (hk : k < N_T)
    {t : ℝ} (ht : t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1))) :
    timeCellIndex T N_T t = k + 1 := by
  have hNT : 1 ≤ N_T := by omega
  have hΔt : 0 < timeStep T N_T := timeStep_pos hT hNT
  have hlt1 : (k : ℝ) < t / timeStep T N_T := by
    rw [lt_div_iff₀ hΔt]; exact ht.1
  have hlt2 : t / timeStep T N_T < ((k + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hΔt]; exact ht.2
  have hceil : Nat.ceil (t / timeStep T N_T) = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    exact ⟨hlt1, hlt2.le⟩
  rw [timeCellIndex, hceil, max_eq_right (Nat.succ_pos k), min_eq_right (Nat.succ_le_of_lt hk)]

/-- Piecewise-linear continuous temporal interpolation $\theta^N_{\Delta t}(\cdot, t)$
(`\eqref{eq:interpolatedtheta}`). -/
noncomputable def piecewiseLinearInterp (T : ℝ) (N_T : ℕ)
    (u : ℕ → Lp ℝ 2 measureT) (t : ℝ) : Lp ℝ 2 measureT :=
  let n := timeCellIndex T N_T t
  let Δt := timeStep T N_T
  ((t - timeNode T N_T (n - 1)) / Δt) • u n + ((timeNode T N_T n - t) / Δt) • u (n - 1)

/-- Right-endpoint piecewise-constant temporal extension $\tilde{\theta}^N_{\Delta t}(\cdot, t)$
(`\eqref{eq:constantextensiontheta}`). -/
noncomputable def piecewiseConstRight (T : ℝ) (N_T : ℕ)
    (u : ℕ → Lp ℝ 2 measureT) (t : ℝ) : Lp ℝ 2 measureT :=
  u (timeCellIndex T N_T t)

/-- Left-endpoint piecewise-constant temporal extension $\hat{\theta}^N_{\Delta t}(\cdot, t)$
(`\eqref{eq:constantextensiontheta}`). -/
noncomputable def piecewiseConstLeft (T : ℝ) (N_T : ℕ)
    (u : ℕ → Lp ℝ 2 measureT) (t : ℝ) : Lp ℝ 2 measureT :=
  u (timeCellIndex T N_T t - 1)

/-- Almost-everywhere temporal derivative $\partial_t \theta^N_{\Delta t}(\cdot, t) =
(\theta^N_n - \theta^N_{n-1}) / \Delta t$ on $(t_{n-1}, t_n)$. -/
noncomputable def piecewiseLinearDeriv (T : ℝ) (N_T : ℕ)
    (u : ℕ → Lp ℝ 2 measureT) (t : ℝ) : Lp ℝ 2 measureT :=
  backwardDiff (timeStep T N_T) u (timeCellIndex T N_T t)

theorem piecewiseLinearInterp_def (T : ℝ) (N_T : ℕ)
    (u : ℕ → Lp ℝ 2 measureT) (t : ℝ) :
    piecewiseLinearInterp T N_T u t =
      ((t - timeNode T N_T (timeCellIndex T N_T t - 1)) / timeStep T N_T) •
        u (timeCellIndex T N_T t) +
      ((timeNode T N_T (timeCellIndex T N_T t) - t) / timeStep T N_T) •
        u (timeCellIndex T N_T t - 1) := rfl

theorem piecewiseConstRight_def (T : ℝ) (N_T : ℕ)
    (u : ℕ → Lp ℝ 2 measureT) (t : ℝ) :
    piecewiseConstRight T N_T u t = u (timeCellIndex T N_T t) := rfl

theorem piecewiseConstLeft_def (T : ℝ) (N_T : ℕ)
    (u : ℕ → Lp ℝ 2 measureT) (t : ℝ) :
    piecewiseConstLeft T N_T u t = u (timeCellIndex T N_T t - 1) := rfl

theorem piecewiseLinearDeriv_def (T : ℝ) (N_T : ℕ)
    (u : ℕ → Lp ℝ 2 measureT) (t : ℝ) :
    piecewiseLinearDeriv T N_T u t = backwardDiff (timeStep T N_T) u (timeCellIndex T N_T t) := rfl

private theorem integral_Icc_grid_sum {T : ℝ} {N_T : ℕ} (hNT : 1 ≤ N_T)
    {g : ℝ → ℝ}
    (hg : ∀ k < N_T, IntervalIntegrable g volume (timeNode T N_T k) (timeNode T N_T (k + 1))) :
    (∫ t in (0 : ℝ)..T, g t) =
      ∑ k ∈ Finset.range N_T, ∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), g t := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hg
  rw [timeNode_zero, timeNode_last T hNT] at hsum
  exact hsum.symm

private theorem cell_integral_eq_const {T : ℝ} (hT : 0 < T) {N_T k : ℕ}
    {g : ℝ → ℝ} {c : ℝ}
    (hgc : ∀ t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1)), g t = c) :
    (∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), g t) = timeStep T N_T * c := by
  have hle : timeNode T N_T k ≤ timeNode T N_T (k + 1) :=
    timeNode_mono hT.le N_T (Nat.le_succ k)
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ hgc t ht), setIntegral_const,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul,
    timeNode_succ, add_sub_cancel_left]

private theorem cell_integral_le_const {T : ℝ} (hT : 0 < T) {N_T k : ℕ}
    {g : ℝ → ℝ} {c : ℝ}
    (hg_int : IntervalIntegrable g volume (timeNode T N_T k) (timeNode T N_T (k + 1)))
    (hgc : ∀ t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1)), g t ≤ c) :
    (∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), g t) ≤ timeStep T N_T * c := by
  have hle : timeNode T N_T k ≤ timeNode T N_T (k + 1) :=
    timeNode_mono hT.le N_T (Nat.le_succ k)
  calc (∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), g t)
    _ ≤ ∫ _t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), c := by
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_on (hg_int.1.mono_set Set.Ioo_subset_Ioc_self)
          (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo (fun t ht ↦ hgc t ht)
    _ = timeStep T N_T * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul, timeNode_succ, add_sub_cancel_left]

private theorem sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (N_T : ℕ) :
    (∑ k ∈ Finset.range N_T, f (k + 1)) = ∑ n ∈ Finset.Icc 1 N_T, f n := by
  induction N_T with
  | zero => simp
  | succ k ih =>
      have h_icc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h_not_mem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [Finset.sum_range_succ, h_icc, Finset.sum_insert h_not_mem, ih]
      ring

/-- **Lemma 3.5 (`\label{lm:Hminus1}`, `\eqref{eq:dualestimate}`)**: uniform $L^2(0, T; L^2_w)$
bound on the discrete time derivative $\partial_t \theta^N_{\Delta t}$:
$$\int_0^T \|\partial_t \theta^N_{\Delta t}(t)\|_{L^2_w([-1, 1])}^2\,\mathrm{d}t \le C,$$
independent of $N$ and $N_T$. -/
theorem piecewiseLinearDeriv_l2_bound {δ T : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀_init : Lp ℝ 2 measureT} :
    ∃ C_dt ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      timeStep T N_T ≤ 1 / 2 →
      ∀ {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      (∫ t in (0 : ℝ)..T, ‖piecewiseLinearDeriv T N_T u t‖ ^ 2) ≤ C_dt := by
  obtain ⟨C₀, hC₀0, hstab_all⟩ :=
    fullyDiscrete_stability hδ₀ hδ₁ hT K h_m (S := S) (θ₀_init := θ₀_init)
  let C_dt : ℝ := 2 * C₀ + 2 * T * ‖S‖ ^ 2
  refine ⟨C_dt, by positivity, fun {N N_T} hNT hΔt_half {u} hu ↦ ?_⟩
  have hstab := hstab_all hNT hΔt_half hu
  have hΔt_pos : 0 < timeStep T N_T := timeStep_pos hT hNT
  have hΔt_ne : timeStep T N_T ≠ 0 := hΔt_pos.ne'
  have hcell : ∀ k < N_T,
      (∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)),
        ‖piecewiseLinearDeriv T N_T u t‖ ^ 2) =
      timeStep T N_T * ‖backwardDiff (timeStep T N_T) u (k + 1)‖ ^ 2 := by
    intro k hk
    refine cell_integral_eq_const hT fun t ht ↦ ?_
    rw [piecewiseLinearDeriv, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht]
  have hcell_int : ∀ k < N_T,
      IntervalIntegrable (fun t ↦ ‖piecewiseLinearDeriv T N_T u t‖ ^ 2) volume
        (timeNode T N_T k) (timeNode T N_T (k + 1)) := by
    intro k hk
    have hle : timeNode T N_T k ≤ timeNode T N_T (k + 1) :=
      timeNode_mono hT.le N_T (Nat.le_succ k)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
    exact IntegrableOn.congr_fun
      (integrableOn_const (C := ‖backwardDiff (timeStep T N_T) u (k + 1)‖ ^ 2)
        (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (fun t ht ↦ Eq.symm (by rw [piecewiseLinearDeriv, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht]))
      measurableSet_Ioo
  rw [integral_Icc_grid_sum hNT hcell_int]
  have h_sum_eq : (∑ k ∈ Finset.range N_T,
      ∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)),
        ‖piecewiseLinearDeriv T N_T u t‖ ^ 2) =
      timeStep T N_T * ∑ n ∈ Finset.Icc 1 N_T,
        ‖backwardDiff (timeStep T N_T) u n‖ ^ 2 := by
    have h_sr := sum_range_succ_eq_sum_Icc (fun n ↦ ‖backwardDiff (timeStep T N_T) u n‖ ^ 2) N_T
    rw [Finset.sum_congr rfl fun k hk ↦ hcell k (Finset.mem_range.mp hk), ← Finset.mul_sum, h_sr]
  rw [h_sum_eq]
  have h_bd_step : ∀ n ∈ Finset.Icc 1 N_T,
      ‖backwardDiff (timeStep T N_T) u n‖ ^ 2 ≤
        2 * ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2 + 2 * ‖S‖ ^ 2 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [backwardDiff_def]
    conv_lhs => rw [hu.2 n hn.1 hn.2]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hΔt_ne, one_smul]
    have htri : ‖chebyshevProjector N (peridynamicOpL2 δ K h_m (u n)) + chebyshevProjector N S‖ ≤
        ‖peridynamicOpL2 δ K h_m (u n)‖ + ‖S‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_chebyshevProjector_le N _)
        (norm_chebyshevProjector_le N _))
    have hsq1 :
        ‖chebyshevProjector N (peridynamicOpL2 δ K h_m (u n)) + chebyshevProjector N S‖ ^ 2 ≤
          (‖peridynamicOpL2 δ K h_m (u n)‖ + ‖S‖) ^ 2 := by
      nlinarith [norm_nonneg
          (chebyshevProjector N (peridynamicOpL2 δ K h_m (u n)) + chebyshevProjector N S),
        norm_nonneg (peridynamicOpL2 δ K h_m (u n)), norm_nonneg S]
    have hsq2 : (‖peridynamicOpL2 δ K h_m (u n)‖ + ‖S‖) ^ 2 ≤
        2 * ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2 + 2 * ‖S‖ ^ 2 := by
      nlinarith [sq_nonneg (‖peridynamicOpL2 δ K h_m (u n)‖ - ‖S‖)]
    exact hsq1.trans hsq2
  have h_card : ((Finset.Icc 1 N_T).card : ℝ) = (N_T : ℝ) := by simp
  have hstab_NT := hstab N_T hNT le_rfl
  calc timeStep T N_T * ∑ n ∈ Finset.Icc 1 N_T, ‖backwardDiff (timeStep T N_T) u n‖ ^ 2
    _ ≤ timeStep T N_T * ∑ n ∈ Finset.Icc 1 N_T,
          (2 * ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2 + 2 * ‖S‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_bd_step) hΔt_pos.le
    _ = 2 * (timeStep T N_T * ∑ n ∈ Finset.Icc 1 N_T, ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2) +
          2 * ((N_T : ℝ) * timeStep T N_T) * ‖S‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h_card]
        ring
    _ ≤ 2 * C₀ + 2 * T * ‖S‖ ^ 2 := by
        rw [← timeNode_def, timeNode_last T hNT]
        have h_op_le : timeStep T N_T *
            ∑ n ∈ Finset.Icc 1 N_T, ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2 ≤ C₀ := by
          have hs1 : 0 ≤ ∑ n ∈ Finset.Icc 1 N_T, ‖u n - u (n - 1)‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hs2 : 0 ≤ ‖u N_T‖ ^ 2 := sq_nonneg _
          linarith
        nlinarith

/-! ### 5. Convergence of the Fully-Discrete Scheme -/

/-- $L^2(0, T; L^2_w)$ difference estimate between the piecewise-linear interpolant
$\theta^N_{\Delta t}$ and right-constant extension $\tilde{\theta}^N_{\Delta t}$
(lines 510--515 of `richardsConvergence.tex`). -/
theorem piecewiseLinearInterp_sub_constRight_l2_bound {δ T : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀_init : Lp ℝ 2 measureT} :
    ∃ C₀ ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      timeStep T N_T ≤ 1 / 2 →
      ∀ {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      (∫ t in (0 : ℝ)..T,
        ‖piecewiseLinearInterp T N_T u t - piecewiseConstRight T N_T u t‖ ^ 2) ≤
      timeStep T N_T * C₀ := by
  obtain ⟨C₀, hC₀0, hstab_all⟩ :=
    fullyDiscrete_stability hδ₀ hδ₁ hT K h_m (S := S) (θ₀_init := θ₀_init)
  refine ⟨C₀, hC₀0, fun {N N_T} hNT hΔt_half {u} hu ↦ ?_⟩
  have hstab := hstab_all hNT hΔt_half hu
  have hΔt_pos : 0 < timeStep T N_T := timeStep_pos hT hNT
  have hΔt_ne : timeStep T N_T ≠ 0 := hΔt_pos.ne'
  have h_pt : ∀ k < N_T, ∀ t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1)),
      piecewiseLinearInterp T N_T u t - piecewiseConstRight T N_T u t =
        ((t - timeNode T N_T (k + 1)) / timeStep T N_T) • (u (k + 1) - u k) := by
    intro k hk t ht
    rw [piecewiseLinearInterp, piecewiseConstRight, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht,
      Nat.add_sub_cancel]
    have hcoeff : (t - timeNode T N_T k) / timeStep T N_T - 1 =
        (t - timeNode T N_T (k + 1)) / timeStep T N_T := by
      rw [timeNode_succ]; field_simp [hΔt_ne]; ring
    calc ((t - timeNode T N_T k) / timeStep T N_T) • u (k + 1) +
            ((timeNode T N_T (k + 1) - t) / timeStep T N_T) • u k - u (k + 1)
      _ = ((t - timeNode T N_T k) / timeStep T N_T - 1) • u (k + 1) -
            ((t - timeNode T N_T (k + 1)) / timeStep T N_T) • u k := by
          rw [sub_smul, one_smul]
          have hneg : (timeNode T N_T (k + 1) - t) / timeStep T N_T =
              -((t - timeNode T N_T (k + 1)) / timeStep T N_T) := by ring
          rw [hneg, neg_smul]; abel
      _ = ((t - timeNode T N_T (k + 1)) / timeStep T N_T) • (u (k + 1) - u k) := by
          rw [hcoeff, smul_sub]
  have hcell_int : ∀ k < N_T,
      IntervalIntegrable (fun t ↦
        ‖piecewiseLinearInterp T N_T u t - piecewiseConstRight T N_T u t‖ ^ 2) volume
        (timeNode T N_T k) (timeNode T N_T (k + 1)) := by
    intro k hk
    have hle : timeNode T N_T k ≤ timeNode T N_T (k + 1) :=
      timeNode_mono hT.le N_T (Nat.le_succ k)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
    have hcont : ContinuousOn (fun t ↦
        (((t - timeNode T N_T (k + 1)) / timeStep T N_T) ^ 2) * ‖u (k + 1) - u k‖ ^ 2)
        (Set.Icc (timeNode T N_T k) (timeNode T N_T (k + 1))) := by
      fun_prop
    refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioo
    rw [h_pt k hk t ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_Icc_grid_sum hNT hcell_int]
  have hcell_le : ∀ k < N_T,
      (∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)),
        ‖piecewiseLinearInterp T N_T u t - piecewiseConstRight T N_T u t‖ ^ 2) ≤
      timeStep T N_T * ‖u (k + 1) - u k‖ ^ 2 := by
    intro k hk
    refine cell_integral_le_const hT (hcell_int k hk) fun t ht ↦ ?_
    rw [h_pt k hk t ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have habs : |(t - timeNode T N_T (k + 1)) / timeStep T N_T| ≤ 1 := by
      rw [abs_div, abs_of_pos hΔt_pos, div_le_one hΔt_pos, abs_le]
      have ht1 := ht.1
      have ht2 := ht.2
      rw [timeNode_succ] at ht2 ⊢
      constructor <;> linarith
    have hsq : ((t - timeNode T N_T (k + 1)) / timeStep T N_T) ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg ((t - timeNode T N_T (k + 1)) / timeStep T N_T),
        sq_abs ((t - timeNode T N_T (k + 1)) / timeStep T N_T)]
    nlinarith [sq_nonneg ‖u (k + 1) - u k‖]
  calc (∑ k ∈ Finset.range N_T,
        ∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)),
          ‖piecewiseLinearInterp T N_T u t - piecewiseConstRight T N_T u t‖ ^ 2)
    _ ≤ ∑ k ∈ Finset.range N_T, timeStep T N_T * ‖u (k + 1) - u k‖ ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ hcell_le k (Finset.mem_range.mp hk)
    _ = timeStep T N_T * ∑ n ∈ Finset.Icc 1 N_T, ‖u n - u (n - 1)‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        simpa only [Nat.add_sub_cancel] using
          sum_range_succ_eq_sum_Icc (fun n ↦ ‖u n - u (n - 1)‖ ^ 2) N_T
    _ ≤ timeStep T N_T * C₀ := by
        refine mul_le_mul_of_nonneg_left ?_ hΔt_pos.le
        have hstab_NT := hstab N_T hNT le_rfl
        have hs1 : 0 ≤ ‖u N_T‖ ^ 2 := sq_nonneg _
        have hs2 : 0 ≤ timeStep T N_T *
            ∑ n ∈ Finset.Icc 1 N_T, ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2 :=
          mul_nonneg hΔt_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith

/-- $L^2(0, T; L^2_w)$ difference estimate between $\theta^N_{\Delta t}$ and left-constant
extension $\hat{\theta}^N_{\Delta t}$ (`\eqref{eq:convthm}`). -/
theorem piecewiseLinearInterp_sub_constLeft_l2_bound {δ T : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀_init : Lp ℝ 2 measureT} :
    ∃ C₀ ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      timeStep T N_T ≤ 1 / 2 →
      ∀ {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      (∫ t in (0 : ℝ)..T,
        ‖piecewiseLinearInterp T N_T u t - piecewiseConstLeft T N_T u t‖ ^ 2) ≤
      timeStep T N_T * C₀ := by
  obtain ⟨C₀, hC₀0, hstab_all⟩ :=
    fullyDiscrete_stability hδ₀ hδ₁ hT K h_m (S := S) (θ₀_init := θ₀_init)
  refine ⟨C₀, hC₀0, fun {N N_T} hNT hΔt_half {u} hu ↦ ?_⟩
  have hstab := hstab_all hNT hΔt_half hu
  have hΔt_pos : 0 < timeStep T N_T := timeStep_pos hT hNT
  have hΔt_ne : timeStep T N_T ≠ 0 := hΔt_pos.ne'
  have h_pt : ∀ k < N_T, ∀ t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1)),
      piecewiseLinearInterp T N_T u t - piecewiseConstLeft T N_T u t =
        ((t - timeNode T N_T k) / timeStep T N_T) • (u (k + 1) - u k) := by
    intro k hk t ht
    rw [piecewiseLinearInterp, piecewiseConstLeft, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht,
      Nat.add_sub_cancel]
    have hcoeff : (timeNode T N_T (k + 1) - t) / timeStep T N_T - 1 =
        -((t - timeNode T N_T k) / timeStep T N_T) := by
      rw [timeNode_succ]; field_simp [hΔt_ne]; ring
    calc ((t - timeNode T N_T k) / timeStep T N_T) • u (k + 1) +
            ((timeNode T N_T (k + 1) - t) / timeStep T N_T) • u k - u k
      _ = ((t - timeNode T N_T k) / timeStep T N_T) • u (k + 1) +
            ((timeNode T N_T (k + 1) - t) / timeStep T N_T - 1) • u k := by
          rw [sub_smul, one_smul]; abel
      _ = ((t - timeNode T N_T k) / timeStep T N_T) • (u (k + 1) - u k) := by
          rw [hcoeff, neg_smul, smul_sub]; abel
  have hcell_int : ∀ k < N_T,
      IntervalIntegrable (fun t ↦
        ‖piecewiseLinearInterp T N_T u t - piecewiseConstLeft T N_T u t‖ ^ 2) volume
        (timeNode T N_T k) (timeNode T N_T (k + 1)) := by
    intro k hk
    have hle : timeNode T N_T k ≤ timeNode T N_T (k + 1) :=
      timeNode_mono hT.le N_T (Nat.le_succ k)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
    have hcont : ContinuousOn (fun t ↦
        (((t - timeNode T N_T k) / timeStep T N_T) ^ 2) * ‖u (k + 1) - u k‖ ^ 2)
        (Set.Icc (timeNode T N_T k) (timeNode T N_T (k + 1))) := by
      fun_prop
    refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioo
    rw [h_pt k hk t ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_Icc_grid_sum hNT hcell_int]
  have hcell_le : ∀ k < N_T,
      (∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)),
        ‖piecewiseLinearInterp T N_T u t - piecewiseConstLeft T N_T u t‖ ^ 2) ≤
      timeStep T N_T * ‖u (k + 1) - u k‖ ^ 2 := by
    intro k hk
    refine cell_integral_le_const hT (hcell_int k hk) fun t ht ↦ ?_
    rw [h_pt k hk t ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have habs : |(t - timeNode T N_T k) / timeStep T N_T| ≤ 1 := by
      rw [abs_div, abs_of_pos hΔt_pos, div_le_one hΔt_pos, abs_le]
      have ht1 := ht.1
      have ht2 := ht.2
      rw [timeNode_succ] at ht2
      constructor <;> linarith
    have hsq : ((t - timeNode T N_T k) / timeStep T N_T) ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg ((t - timeNode T N_T k) / timeStep T N_T),
        sq_abs ((t - timeNode T N_T k) / timeStep T N_T)]
    nlinarith [sq_nonneg ‖u (k + 1) - u k‖]
  calc (∑ k ∈ Finset.range N_T,
        ∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)),
          ‖piecewiseLinearInterp T N_T u t - piecewiseConstLeft T N_T u t‖ ^ 2)
    _ ≤ ∑ k ∈ Finset.range N_T, timeStep T N_T * ‖u (k + 1) - u k‖ ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ hcell_le k (Finset.mem_range.mp hk)
    _ = timeStep T N_T * ∑ n ∈ Finset.Icc 1 N_T, ‖u n - u (n - 1)‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        simpa only [Nat.add_sub_cancel] using
          sum_range_succ_eq_sum_Icc (fun n ↦ ‖u n - u (n - 1)‖ ^ 2) N_T
    _ ≤ timeStep T N_T * C₀ := by
        refine mul_le_mul_of_nonneg_left ?_ hΔt_pos.le
        have hstab_NT := hstab N_T hNT le_rfl
        have hs1 : 0 ≤ ‖u N_T‖ ^ 2 := sq_nonneg _
        have hs2 : 0 ≤ timeStep T N_T *
            ∑ n ∈ Finset.Icc 1 N_T, ‖peridynamicOpL2 δ K h_m (u n)‖ ^ 2 :=
          mul_nonneg hΔt_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith

private theorem strongL2Solution_lip_bound {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ) :
    ∃ M_d ≥ 0, ∀ s t : ℝ, s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T →
      ‖θ t - θ s‖ ≤ M_d * |t - s| := by
  obtain ⟨C_bd, hC_bd0, hC_bd⟩ := exists_norm_peridynamicOpL2_le hδ₀ hδ₁ K h_m
  let M_d : ℝ := C_bd + ‖S‖
  refine ⟨M_d, by positivity, fun s t hs ht ↦ ?_⟩
  have hderiv_bd : ∀ τ ∈ Set.Icc 0 T,
      ‖peridynamicOpL2 δ K h_m (θ τ) + S‖ ≤ M_d := fun τ _ ↦
    (norm_add_le _ _).trans (add_le_add (hC_bd _) le_rfl)
  have _ := hT
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hθ.2.2 hderiv_bd (convex_Icc 0 T) hs ht
  simpa only [Real.norm_eq_abs] using hmv

private theorem discrete_gronwall_lip_bound {Δt L a₀ β : ℝ} (hΔt0 : 0 ≤ Δt) (hL0 : 0 ≤ L)
    (hCFL : Δt * L ≤ 1 / 2) (hβ : 0 ≤ β) {a : ℕ → ℝ}
    (ha_init : a 0 ≤ a₀) (ha_nonneg : ∀ n, 0 ≤ a n) (n : ℕ)
    (hstep : ∀ k : ℕ, 1 ≤ k → k ≤ n → a k ≤ a (k - 1) + Δt * (L * a k + β)) :
    a n ≤ Real.exp (2 * L * ((n : ℝ) * Δt)) * (a₀ + ((n : ℝ) * Δt) * β) := by
  have ha₀ : 0 ≤ a₀ := le_trans (ha_nonneg 0) ha_init
  have hΔtL0 : 0 ≤ Δt * L := mul_nonneg hΔt0 hL0
  have h_inv_le : (1 - Δt * L)⁻¹ ≤ 1 + 2 * (Δt * L) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [sq_nonneg (Δt * L)]
  have h_exp1 : (1 - Δt * L)⁻¹ ≤ Real.exp (2 * (Δt * L)) :=
    h_inv_le.trans (by linarith [Real.add_one_le_exp (2 * (Δt * L))])
  have h_ind : ∀ k ≤ n, a k ≤ Real.exp (2 * L * ((k : ℝ) * Δt)) * (a₀ + ((k : ℝ) * Δt) * β) := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa using ha_init
    | succ k ih =>
        intro hk
        have h_ih := ih (Nat.le_of_succ_le hk)
        have h_st := hstep (k + 1) (Nat.succ_pos k) hk
        rw [Nat.add_sub_cancel] at h_st
        have h_rearr : (1 - Δt * L) * a (k + 1) ≤ a k + Δt * β := by linarith
        have h_div : a (k + 1) ≤ (1 - Δt * L)⁻¹ * (a k + Δt * β) := by
          calc a (k + 1) = (1 - Δt * L)⁻¹ * ((1 - Δt * L) * a (k + 1)) := by
                rw [inv_mul_cancel_left₀ (by linarith)]
            _ ≤ (1 - Δt * L)⁻¹ * (a k + Δt * β) :=
                mul_le_mul_of_nonneg_left h_rearr (inv_nonneg.mpr (by linarith))
        have h_exp_ge1 : 1 ≤ Real.exp (2 * L * ((k : ℝ) * Δt)) :=
          Real.one_le_exp (by positivity)
        have h_rhs_le : a k + Δt * β ≤
            Real.exp (2 * L * ((k : ℝ) * Δt)) * (a₀ + (((k + 1 : ℕ) : ℝ) * Δt) * β) := by
          rw [Nat.cast_add, Nat.cast_one]
          have h_b : Δt * β ≤ Real.exp (2 * L * ((k : ℝ) * Δt)) * (Δt * β) :=
            le_mul_of_one_le_left (mul_nonneg hΔt0 hβ) h_exp_ge1
          nlinarith
        calc a (k + 1)
          _ ≤ (1 - Δt * L)⁻¹ * (a k + Δt * β) := h_div
          _ ≤ Real.exp (2 * (Δt * L)) *
                (Real.exp (2 * L * ((k : ℝ) * Δt)) * (a₀ + (((k + 1 : ℕ) : ℝ) * Δt) * β)) :=
              mul_le_mul h_exp1 h_rhs_le (add_nonneg (ha_nonneg k) (mul_nonneg hΔt0 hβ))
                (Real.exp_nonneg _)
          _ = Real.exp (2 * L * (((k + 1 : ℕ) : ℝ) * Δt)) *
                (a₀ + (((k + 1 : ℕ) : ℝ) * Δt) * β) := by
              rw [← mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
              congr 2; ring
  exact h_ind n le_rfl

/-- Discrete Gronwall error bound between the fully-discrete iterates $u_n$ and the exact
strong $L^2_w$-solution $\theta(t_n)$ at all nodes $0 \le n \le N_T$, with constant $M_d \ge 0$
independent of $N$ and $N_T$. -/
theorem fullyDiscrete_nodal_error_bound {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ) :
    ∃ M_d ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      ∀ {L_lip : ℝ≥0}, LipschitzWith L_lip (peridynamicOpL2 δ K h_m) →
      timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
      ∀ {θ₀_init : Lp ℝ 2 measureT} {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      ∀ {ε_L : ℝ}, 0 ≤ ε_L →
      (∀ t ∈ Set.Icc 0 T,
        ‖peridynamicOpL2 δ K h_m (θ t) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖ ≤
          ε_L) →
      ∀ n : ℕ, n ≤ N_T →
        ‖u n - θ (timeNode T N_T n)‖ ≤
          Real.exp (2 * (L_lip : ℝ) * T) *
            (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
              T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M_d * timeStep T N_T)) := by
  obtain ⟨M_d, hM_d0, hθ_lip⟩ := strongL2Solution_lip_bound hδ₀ hδ₁ hT K h_m hθ
  refine ⟨M_d, hM_d0, fun {N N_T} hNT {L_lip} hL_lip hCFL {θ₀_init u} hu {ε_L} hε_L0 hε_L n hn ↦ ?_⟩
  let Δt : ℝ := timeStep T N_T
  have hΔt0 : 0 ≤ Δt := timeStep_nonneg hT.le N_T
  have hΔt_pos : 0 < Δt := timeStep_pos hT hNT
  let e₀ : ℝ := ‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖
  let β : ℝ := ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M_d * Δt
  have h_a0 : ‖u 0 - θ (timeNode T N_T 0)‖ ≤ e₀ := by
    rw [hu.1, timeNode_zero, hθ.1]
    have hdecomp : chebyshevProjector N θ₀_init - θ₀ =
        chebyshevProjector N (θ₀_init - θ₀) + (chebyshevProjector N θ₀ - θ₀) := by
      rw [map_sub]; abel
    have hrev : ‖chebyshevProjector N θ₀ - θ₀‖ = ‖θ₀ - chebyshevProjector N θ₀‖ :=
      norm_sub_rev _ _
    dsimp only [e₀]
    rw [hdecomp]
    exact (norm_add_le _ _).trans
      (by linarith [norm_chebyshevProjector_le N (θ₀_init - θ₀)])
  have h_step : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ‖u k - θ (timeNode T N_T k)‖ ≤
        ‖u (k - 1) - θ (timeNode T N_T (k - 1))‖ +
          Δt * ((L_lip : ℝ) * ‖u k - θ (timeNode T N_T k)‖ + β) := by
    intro k hk1 hkn
    have hkNT : k ≤ N_T := le_trans hkn hn
    have hk_succ : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have htk_sub : timeNode T N_T k - timeNode T N_T (k - 1) = Δt := by
      have h1 : timeNode T N_T k = timeNode T N_T ((k - 1) + 1) := congrArg _ hk_succ
      rw [h1, timeNode_succ]
      ring
    have htk_lt : timeNode T N_T (k - 1) < timeNode T N_T k := by linarith
    have htk_le : timeNode T N_T (k - 1) ≤ timeNode T N_T k := htk_lt.le
    have htk_mem : timeNode T N_T k ∈ Set.Icc 0 T :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hΔt0, by
        calc timeNode T N_T k ≤ timeNode T N_T N_T := timeNode_mono hT.le N_T hkNT
          _ = T := timeNode_last T hNT⟩
    have htk1_mem : timeNode T N_T (k - 1) ∈ Set.Icc 0 T :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hΔt0, by
        calc timeNode T N_T (k - 1) ≤ timeNode T N_T N_T :=
              timeNode_mono hT.le N_T (le_trans (Nat.sub_le k 1) hkNT)
          _ = T := timeNode_last T hNT⟩
    have h_sub_Icc : Set.uIcc (timeNode T N_T (k - 1)) (timeNode T N_T k) ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le htk_le]
      exact Set.Icc_subset_Icc htk1_mem.1 htk_mem.2
    have h_cont_rhs : ContinuousOn (fun τ ↦ peridynamicOpL2 δ K h_m (θ τ) + S)
        (Set.uIcc (timeNode T N_T (k - 1)) (timeNode T N_T k)) :=
      ((hL_lip.continuous.comp_continuousOn hθ.2.1).add continuousOn_const).mono h_sub_Icc
    have h_ftc : θ (timeNode T N_T k) - θ (timeNode T N_T (k - 1)) =
        ∫ τ in (timeNode T N_T (k - 1))..(timeNode T N_T k),
          (peridynamicOpL2 δ K h_m (θ τ) + S) := by
      have ha_tend :
          Tendsto θ (𝓝[>] (timeNode T N_T (k - 1))) (𝓝 (θ (timeNode T N_T (k - 1)))) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT htk_lt]
        exact (hθ.2.1 _ htk1_mem).mono_left
          (nhdsWithin_mono _
            (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc htk1_mem.1 htk_mem.2)))
      have hb_tend : Tendsto θ (𝓝[<] (timeNode T N_T k)) (𝓝 (θ (timeNode T N_T k))) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT htk_lt]
        exact (hθ.2.1 _ htk_mem).mono_left
          (nhdsWithin_mono _
            (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc htk1_mem.1 htk_mem.2)))
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto htk_lt
        (fun τ hτ ↦ ?_) h_cont_rhs.intervalIntegrable ha_tend hb_tend).symm
      have hτ_Icc : τ ∈ Set.Icc 0 T :=
        Set.Icc_subset_Icc htk1_mem.1 htk_mem.2 (Set.Ioo_subset_Icc_self hτ)
      have h_nhds : Set.Icc 0 T ∈ 𝓝 τ :=
        Icc_mem_nhds (lt_of_le_of_lt htk1_mem.1 hτ.1) (lt_of_lt_of_le hτ.2 htk_mem.2)
      exact (hθ.2.2 τ hτ_Icc).hasDerivAt h_nhds
    let g_num : Lp ℝ 2 measureT :=
      chebyshevProjector N (peridynamicOpL2 δ K h_m (u k)) + chebyshevProjector N S
    have h_num_int : u k - u (k - 1) =
        ∫ _τ in (timeNode T N_T (k - 1))..(timeNode T N_T k), g_num := by
      rw [intervalIntegral.integral_const, htk_sub]
      dsimp only [Δt, g_num]
      conv_lhs => rw [hu.2 k hk1 hkNT]
      rw [add_sub_cancel_left]
    let R : ℝ → Lp ℝ 2 measureT := fun τ ↦ g_num - (peridynamicOpL2 δ K h_m (θ τ) + S)
    have h_diff_eq : u k - θ (timeNode T N_T k) =
        (u (k - 1) - θ (timeNode T N_T (k - 1))) +
          ∫ τ in (timeNode T N_T (k - 1))..(timeNode T N_T k), R τ := by
      have h_int_sub :
          (∫ τ in (timeNode T N_T (k - 1))..(timeNode T N_T k), R τ) =
            (∫ _τ in (timeNode T N_T (k - 1))..(timeNode T N_T k), g_num) -
              ∫ τ in (timeNode T N_T (k - 1))..(timeNode T N_T k),
                (peridynamicOpL2 δ K h_m (θ τ) + S) :=
        intervalIntegral.integral_sub intervalIntegrable_const h_cont_rhs.intervalIntegrable
      rw [h_int_sub, ← h_num_int, ← h_ftc]
      abel
    have hR_bd : ∀ τ ∈ Set.uIcc (timeNode T N_T (k - 1)) (timeNode T N_T k),
        ‖R τ‖ ≤ (L_lip : ℝ) * ‖u k - θ (timeNode T N_T k)‖ + β := by
      intro τ hτ
      have hτ_Icc : τ ∈ Set.Icc 0 T := h_sub_Icc hτ
      rw [Set.uIcc_of_le htk_le] at hτ
      have hR_decomp : R τ =
          chebyshevProjector N (peridynamicOpL2 δ K h_m (u k) - peridynamicOpL2 δ K h_m (θ τ)) +
            (chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ)) -
              peridynamicOpL2 δ K h_m (θ τ)) +
            (chebyshevProjector N S - S) := by
        dsimp only [R, g_num]
        rw [map_sub]
        abel
      have h1 : ‖chebyshevProjector N
          (peridynamicOpL2 δ K h_m (u k) - peridynamicOpL2 δ K h_m (θ τ))‖ ≤
          (L_lip : ℝ) * ‖u k - θ (timeNode T N_T k)‖ + (L_lip : ℝ) * (M_d * Δt) := by
        have hlip_dist := hL_lip.dist_le_mul (u k) (θ τ)
        rw [dist_eq_norm, dist_eq_norm] at hlip_dist
        have htri_u : ‖u k - θ τ‖ ≤
            ‖u k - θ (timeNode T N_T k)‖ + ‖θ (timeNode T N_T k) - θ τ‖ := by
          have : u k - θ τ = (u k - θ (timeNode T N_T k)) + (θ (timeNode T N_T k) - θ τ) := by
            abel
          rw [this]; exact norm_add_le _ _
        have hlip_t : ‖θ (timeNode T N_T k) - θ τ‖ ≤ M_d * Δt := by
          refine (hθ_lip _ _ hτ_Icc htk_mem).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hM_d0
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)]
          linarith [hτ.1]
        calc ‖chebyshevProjector N
              (peridynamicOpL2 δ K h_m (u k) - peridynamicOpL2 δ K h_m (θ τ))‖
          _ ≤ ‖peridynamicOpL2 δ K h_m (u k) - peridynamicOpL2 δ K h_m (θ τ)‖ :=
              norm_chebyshevProjector_le N _
          _ ≤ (L_lip : ℝ) * ‖u k - θ τ‖ := hlip_dist
          _ ≤ (L_lip : ℝ) * (‖u k - θ (timeNode T N_T k)‖ + M_d * Δt) :=
              mul_le_mul_of_nonneg_left (by linarith) L_lip.coe_nonneg
          _ = (L_lip : ℝ) * ‖u k - θ (timeNode T N_T k)‖ + (L_lip : ℝ) * (M_d * Δt) := by ring
      have h2 : ‖chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ)) -
          peridynamicOpL2 δ K h_m (θ τ)‖ ≤ ε_L := by
        rw [norm_sub_rev]
        exact hε_L τ hτ_Icc
      rw [hR_decomp]
      have htri1 := norm_add_le
        (chebyshevProjector N (peridynamicOpL2 δ K h_m (u k) - peridynamicOpL2 δ K h_m (θ τ)) +
          (chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ)) - peridynamicOpL2 δ K h_m (θ τ)))
        (chebyshevProjector N S - S)
      have htri2 := norm_add_le
        (chebyshevProjector N (peridynamicOpL2 δ K h_m (u k) - peridynamicOpL2 δ K h_m (θ τ)))
        (chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ)) - peridynamicOpL2 δ K h_m (θ τ))
      rw [norm_sub_rev (chebyshevProjector N S) S] at htri1
      dsimp only [β]
      linarith
    have h_int_bd : ‖∫ τ in (timeNode T N_T (k - 1))..(timeNode T N_T k), R τ‖ ≤
        Δt * ((L_lip : ℝ) * ‖u k - θ (timeNode T N_T k)‖ + β) := by
      calc ‖∫ τ in (timeNode T N_T (k - 1))..(timeNode T N_T k), R τ‖
        _ ≤ ((L_lip : ℝ) * ‖u k - θ (timeNode T N_T k)‖ + β) *
              |timeNode T N_T k - timeNode T N_T (k - 1)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const
              fun τ hτ ↦ hR_bd τ (Set.uIoc_subset_uIcc hτ)
        _ = Δt * ((L_lip : ℝ) * ‖u k - θ (timeNode T N_T k)‖ + β) := by
            rw [htk_sub, abs_of_nonneg hΔt0]; ring
    calc ‖u k - θ (timeNode T N_T k)‖
      _ = ‖(u (k - 1) - θ (timeNode T N_T (k - 1))) +
            ∫ τ in (timeNode T N_T (k - 1))..(timeNode T N_T k), R τ‖ := by
          rw [h_diff_eq]
      _ ≤ ‖u (k - 1) - θ (timeNode T N_T (k - 1))‖ +
            ‖∫ τ in (timeNode T N_T (k - 1))..(timeNode T N_T k), R τ‖ :=
          norm_add_le _ _
      _ ≤ ‖u (k - 1) - θ (timeNode T N_T (k - 1))‖ +
            Δt * ((L_lip : ℝ) * ‖u k - θ (timeNode T N_T k)‖ + β) :=
          add_le_add le_rfl h_int_bd
  have h_gron := discrete_gronwall_lip_bound hΔt0 L_lip.coe_nonneg hCFL
    (by positivity) h_a0 (fun _ ↦ norm_nonneg _) n h_step
  have hn_dt_le : (n : ℝ) * Δt ≤ T := by
    calc (n : ℝ) * Δt ≤ (N_T : ℝ) * Δt :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hΔt0
      _ = T := timeNode_last T hNT
  have hexp_le : Real.exp (2 * (L_lip : ℝ) * ((n : ℝ) * Δt)) ≤ Real.exp (2 * (L_lip : ℝ) * T) :=
    Real.exp_le_exp.mpr (by nlinarith [L_lip.coe_nonneg])
  have hlin_le : e₀ + ((n : ℝ) * Δt) * β ≤ e₀ + T * β := by
    have : ((n : ℝ) * Δt) * β ≤ T * β := mul_le_mul_of_nonneg_right hn_dt_le (by positivity)
    linarith
  dsimp only [e₀] at h_gron ⊢
  calc ‖u n - θ (timeNode T N_T n)‖
    _ ≤ Real.exp (2 * (L_lip : ℝ) * ((n : ℝ) * Δt)) * (e₀ + ((n : ℝ) * Δt) * β) := h_gron
    _ ≤ Real.exp (2 * (L_lip : ℝ) * T) * (e₀ + T * β) :=
        mul_le_mul hexp_le hlin_le (by positivity) (Real.exp_nonneg _)

end Papers.arxiv_2401_00171
