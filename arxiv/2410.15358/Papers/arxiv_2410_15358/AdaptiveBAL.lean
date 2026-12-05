module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiageng Wu, Bo Jiang, Xinxin Li, Ya-Feng
   Liu, Jianhua Yuan, "A New Adaptive Balanced Augmented Lagrangian Method with Application to
   ISAC Beamforming Design", arXiv:2410.15358 (v1), https://arxiv.org/abs/2410.15358. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15358.BalancedALM
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Adaptive Balanced Augmented Lagrangian (ABAL) Method and Global Convergence

This module formalizes the proposed Adaptive Balanced Augmented Lagrangian (ABAL) algorithm
(Algorithm 1) and proves its global convergence theorem (Theorem 1) from Section II-B of
Wu et al. (`arXiv:2410.15358v1`).

## Main declarations

* `Papers.arxiv_2410_15358.projInterval`,
  `Papers.arxiv_2410_15358.abalEta`, and
  `Papers.arxiv_2410_15358.abalKappa`:
  Interval projection $\mathrm{proj}_{[\underline{\eta}, \overline{\eta}]}$, the adaptive
  primal-dual stepsize ratio $\eta_t$, and the stepsize update factor
  $\kappa_t = 1 - \omega_t + \omega_t \eta_t$, together with positivity and summability-rate bounds.
* `Papers.arxiv_2410_15358.abalResidual`,
  `Papers.arxiv_2410_15358.abalLamNext`,
  `Papers.arxiv_2410_15358.IsABALStep`,
  `Papers.arxiv_2410_15358.IsABALTrajectory`,
  `Papers.arxiv_2410_15358.abalStep_tau_zero_of_ω0`, and
  `Papers.arxiv_2410_15358.existsUnique_abalTrajectory`:
  Extrapolated primal residual $\mathbf{p}^{t+1}$, dual update $\boldsymbol{\lambda}^{t+1}$,
  single-step relation, full iterative trajectory of Algorithm 1, initial-step simplification
  $\tau_1 = \eta_0 \tau_0$ when $\omega_0 = 1$, and existence and uniqueness of the Algorithm 1
  trajectory for every proper closed convex objective $f$.
* `Papers.arxiv_2410_15358.abalShadow` and
  `Papers.arxiv_2410_15358.abal_lifted_drs_identity`:
  Lifted shadow coordinates
  $\widetilde{\mathbf{x}}^t = (\mathbf{u}^t - \tau_t \mathbf{D}^\dagger\boldsymbol{\lambda}^t,
  -\theta\tau_t\boldsymbol{\lambda}^t)$ and exact algebraic equivalence between the ABAL iteration
  and the non-stationary Douglas-Rachford splitting shadow update on the lifted problem.
* `Papers.arxiv_2410_15358.abalLyapunov`,
  `Papers.arxiv_2410_15358.abalLyapunov_step_identity`, and
  `Papers.arxiv_2410_15358.abalLyapunov_step_le`:
  Primal-dual Lyapunov functional and exact one-step quasi-Fejér dissipation inequality with respect
  to any KKT pair $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$.
* `Papers.arxiv_2410_15358.exists_tau_bounds_and_tendsto`,
  `Papers.arxiv_2410_15358.abal_trajectory_asymptotic_regularity`,
  `Papers.arxiv_2410_15358.thm_NDRS_conv`, and
  `Papers.arxiv_2410_15358.thm_NDRS_conv_from_init`:
  Positive stepsize convergence $\tau_t \to \tau_\infty > 0$, summable squared step differences,
  asymptotic primal feasibility $\mathbf{D}\mathbf{u}^t \to \mathbf{b}$, and global convergence of
  the primal-dual sequence $(\mathbf{u}^t, \boldsymbol{\lambda}^t)$ to a KKT optimal pair
  $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$ of problem (1) from any initial iterate.

## Source correspondence

* Non-stationary Douglas-Rachford derivation of ABAL in Section II-B:
  `abalShadow`, `abal_lifted_drs_identity`.
* Algorithm 1 in Section II-B:
  `projInterval`, `abalEta`, `abalKappa`, `abalResidual`, `abalLamNext`, `IsABALStep`,
  `IsABALTrajectory`, `abalStep_tau_zero_of_ω0`, `existsUnique_abalTrajectory`.
* Theorem 1 in Section II-B:
  `abalLyapunov`, `abalLyapunov_step_le`, `exists_tau_bounds_and_tendsto`,
  `abal_trajectory_asymptotic_regularity`, `thm_NDRS_conv`, `thm_NDRS_conv_primal`,
  `thm_NDRS_conv_from_init`, `abal_convergence_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_15358

open Filter Topology Matrix Complex
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace

variable {m n : ℕ}

private theorem norm_smul_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : E) : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Continuous linear map packaging `matVec D` on finite-dimensional complex Euclidean space. -/
noncomputable def matVecCLM (D : Matrix (Fin m) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := matVec D
      map_add' := matVec_add D
      map_smul' := matVec_smul_complex D }

/-- Continuity of the matrix-vector action $\mathbf{u} \mapsto \mathbf{D}\mathbf{u}$. -/
theorem continuous_matVec (D : Matrix (Fin m) (Fin n) ℂ) : Continuous (matVec D) :=
  (matVecCLM D).continuous

/-- Continuity of the adjoint matrix-vector action
$\boldsymbol{\lambda} \mapsto \mathbf{D}^\dagger\boldsymbol{\lambda}$. -/
theorem continuous_matAdjVec (D : Matrix (Fin m) (Fin n) ℂ) : Continuous (matAdjVec D) :=
  (matVecCLM Dᴴ).continuous

/-- Operator-norm bound for $\mathbf{D}\mathbf{u}$. -/
theorem norm_matVec_le (D : Matrix (Fin m) (Fin n) ℂ) (u : EuclideanSpace ℂ (Fin n)) :
    ‖matVec D u‖ ≤ ‖matVecCLM D‖ * ‖u‖ :=
  (matVecCLM D).le_opNorm u

/-- Operator-norm bound for $\mathbf{D}^\dagger\boldsymbol{\lambda}$. -/
theorem norm_matAdjVec_le (D : Matrix (Fin m) (Fin n) ℂ) (lam : EuclideanSpace ℂ (Fin m)) :
    ‖matAdjVec D lam‖ ≤ ‖matVecCLM Dᴴ‖ * ‖lam‖ :=
  (matVecCLM Dᴴ).le_opNorm lam

private theorem tendsto_matVec {α : Type*} {l : Filter α} (D : Matrix (Fin m) (Fin n) ℂ)
    {f : α → EuclideanSpace ℂ (Fin n)} {u : EuclideanSpace ℂ (Fin n)} (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun x ↦ matVec D (f x)) l (𝓝 (matVec D u)) :=
  ((continuous_matVec D).tendsto u).comp hf

private theorem tendsto_matAdjVec {α : Type*} {l : Filter α} (D : Matrix (Fin m) (Fin n) ℂ)
    {f : α → EuclideanSpace ℂ (Fin m)} {lam : EuclideanSpace ℂ (Fin m)}
    (hf : Tendsto f l (𝓝 lam)) :
    Tendsto (fun x ↦ matAdjVec D (f x)) l (𝓝 (matAdjVec D lam)) :=
  ((continuous_matAdjVec D).tendsto lam).comp hf

private theorem tendsto_matVec_zero {α : Type*} {l : Filter α} (D : Matrix (Fin m) (Fin n) ℂ)
    {f : α → EuclideanSpace ℂ (Fin n)} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun x ↦ matVec D (f x)) l (𝓝 0) := by
  have h := tendsto_matVec D hf; rwa [matVec_zero] at h

private theorem tendsto_matAdjVec_zero {α : Type*} {l : Filter α} (D : Matrix (Fin m) (Fin n) ℂ)
    {f : α → EuclideanSpace ℂ (Fin m)} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun x ↦ matAdjVec D (f x)) l (𝓝 0) := by
  have h := tendsto_matAdjVec D hf; rwa [matAdjVec_zero] at h

private theorem tendsto_sqrt_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x ↦ Real.sqrt (f x)) l (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hf; rwa [Real.sqrt_zero] at h

private theorem tendsto_sub_const_zero {α E : Type*} [TopologicalSpace E] [AddGroup E]
    [ContinuousSub E] {l : Filter α} {f : α → E} {a : E} (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun x ↦ f x - a) l (𝓝 0) := by
  have h := hf.sub (tendsto_const_nhds (x := a)); rwa [sub_self] at h

/-! ### Section 1: Adaptive Stepsize Rule, Interval Clamping, and ABAL Iteration -/

/-- Projection (clamping) of a real scalar $x$ onto the closed interval
$[\underline{\eta}, \overline{\eta}]$. -/
def projInterval (ηLow ηHigh x : ℝ) : ℝ := max ηLow (min ηHigh x)

theorem projInterval_def (ηLow ηHigh x : ℝ) :
    projInterval ηLow ηHigh x = max ηLow (min ηHigh x) := rfl

/-- The interval projection `projInterval ηLow ηHigh x` is always at least `ηLow`. -/
theorem le_projInterval (ηLow ηHigh x : ℝ) : ηLow ≤ projInterval ηLow ηHigh x :=
  le_max_left ηLow (min ηHigh x)

/-- Whenever $\underline{\eta} \le \overline{\eta}$, the interval projection
`projInterval ηLow ηHigh x` is at most `ηHigh`. -/
theorem projInterval_le {ηLow ηHigh : ℝ} (h : ηLow ≤ ηHigh) (x : ℝ) :
    projInterval ηLow ηHigh x ≤ ηHigh :=
  max_le h (min_le_left ηHigh x)

/-- Whenever $\underline{\eta} \le \overline{\eta}$, `projInterval ηLow ηHigh x` lies in
$[\underline{\eta}, \overline{\eta}]$. -/
theorem projInterval_mem_Icc {ηLow ηHigh : ℝ} (h : ηLow ≤ ηHigh) (x : ℝ) :
    projInterval ηLow ηHigh x ∈ Set.Icc ηLow ηHigh :=
  ⟨le_projInterval ηLow ηHigh x, projInterval_le h x⟩

@[simp, grind =]
theorem projInterval_eq_self {ηLow ηHigh x : ℝ} (hx : x ∈ Set.Icc ηLow ηHigh) :
    projInterval ηLow ηHigh x = x := by
  rw [projInterval, min_eq_right hx.2, max_eq_right hx.1]

/-- Adaptive primal-dual stepsize ratio $\eta_t$ from Algorithm 1:
$\eta_t = \mathrm{proj}_{[\underline{\eta}, \overline{\eta}]}\left(
\|\mathbf{u}^{t+1}\| / \sqrt{\|\mathbf{u}^{t+1} - \widetilde{\mathbf{u}}^t\|^2 +
\|\theta \tau_{t-1} \boldsymbol{\lambda}^t\|^2}\right)$. -/
noncomputable def abalEta (ηLow ηHigh θ τPrev : ℝ)
    (uTilde uNext : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) : ℝ :=
  projInterval ηLow ηHigh
    (‖uNext‖ / Real.sqrt (‖uNext - uTilde‖ ^ 2 + ‖(θ * τPrev) • lam‖ ^ 2))

theorem abalEta_def (ηLow ηHigh θ τPrev : ℝ)
    (uTilde uNext : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    abalEta ηLow ηHigh θ τPrev uTilde uNext lam =
      projInterval ηLow ηHigh
        (‖uNext‖ / Real.sqrt (‖uNext - uTilde‖ ^ 2 + ‖(θ * τPrev) • lam‖ ^ 2)) := rfl

theorem le_abalEta (ηLow ηHigh θ τPrev : ℝ)
    (uTilde uNext : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    ηLow ≤ abalEta ηLow ηHigh θ τPrev uTilde uNext lam :=
  le_projInterval _ _ _

theorem abalEta_le {ηLow ηHigh : ℝ} (h : ηLow ≤ ηHigh) (θ τPrev : ℝ)
    (uTilde uNext : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    abalEta ηLow ηHigh θ τPrev uTilde uNext lam ≤ ηHigh :=
  projInterval_le h _

/-- For $\underline{\eta} \le \overline{\eta}$, the adaptive stepsize ratio $\eta_t$ always lies
in $[\underline{\eta}, \overline{\eta}]$ (including when the denominator vanishes under real
division totalization). -/
theorem abalEta_mem_Icc {ηLow ηHigh : ℝ} (h : ηLow ≤ ηHigh) (θ τPrev : ℝ)
    (uTilde uNext : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    abalEta ηLow ηHigh θ τPrev uTilde uNext lam ∈ Set.Icc ηLow ηHigh :=
  projInterval_mem_Icc h _

theorem abalEta_pos {ηLow ηHigh : ℝ} (hLow : 0 < ηLow) (θ τPrev : ℝ)
    (uTilde uNext : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    0 < abalEta ηLow ηHigh θ τPrev uTilde uNext lam :=
  lt_of_lt_of_le hLow (le_abalEta ηLow ηHigh θ τPrev uTilde uNext lam)

/-- Stepsize update factor $\kappa_t = 1 - \omega_t + \omega_t \eta_t$ from Algorithm 1. -/
def abalKappa (ω η : ℝ) : ℝ := 1 - ω + ω * η

theorem abalKappa_def (ω η : ℝ) : abalKappa ω η = 1 - ω + ω * η := rfl

@[simp, grind =]
theorem abalKappa_sub_one (ω η : ℝ) : abalKappa ω η - 1 = ω * (η - 1) := by
  unfold abalKappa; ring

@[simp, grind =]
theorem abalKappa_one_left (η : ℝ) : abalKappa 1 η = η := by unfold abalKappa; ring

@[simp, grind =]
theorem abalKappa_zero_left (η : ℝ) : abalKappa 0 η = 1 := by unfold abalKappa; ring

@[simp, grind =]
theorem abalKappa_one_right (ω : ℝ) : abalKappa ω 1 = 1 := by unfold abalKappa; ring

/-- For $\omega \in (0, 1]$ and $\eta \ge \underline{\eta}$,
$\min(1, \underline{\eta}) \le \kappa(\omega, \eta)$. -/
theorem min_one_le_abalKappa {ηLow η ω : ℝ}
    (hη : ηLow ≤ η) (hω : ω ∈ Set.Ioc (0 : ℝ) 1) : min 1 ηLow ≤ abalKappa ω η := by
  rcases hω with ⟨hω0, hω1⟩
  have hm1 : min 1 ηLow ≤ 1 := min_le_left 1 ηLow
  have hm2 : min 1 ηLow ≤ η := le_trans (min_le_right 1 ηLow) hη
  unfold abalKappa; nlinarith

/-- For $\underline{\eta} > 0$, $\eta \ge \underline{\eta}$, and $\omega \in (0, 1]$, the stepsize
factor $\kappa(\omega, \eta)$ is strictly positive. -/
theorem abalKappa_pos {ηLow η ω : ℝ}
    (hLow : 0 < ηLow) (hη : ηLow ≤ η) (hω : ω ∈ Set.Ioc (0 : ℝ) 1) : 0 < abalKappa ω η :=
  lt_of_lt_of_le (lt_min zero_lt_one hLow) (min_one_le_abalKappa hη hω)

/-- For $\omega \in (0, 1]$ and $\eta \le \overline{\eta}$,
$\kappa(\omega, \eta) \le \max(1, \overline{\eta})$. -/
theorem abalKappa_le_max_one {ηHigh η ω : ℝ}
    (hη : η ≤ ηHigh) (hω : ω ∈ Set.Ioc (0 : ℝ) 1) : abalKappa ω η ≤ max 1 ηHigh := by
  rcases hω with ⟨hω0, hω1⟩
  have hM1 : 1 ≤ max 1 ηHigh := le_max_left 1 ηHigh
  have hM2 : η ≤ max 1 ηHigh := le_trans hη (le_max_right 1 ηHigh)
  unfold abalKappa; nlinarith

/-- Quantitative deviation bound for $\kappa(\omega, \eta) - 1$: for
$\eta \in [\underline{\eta}, \overline{\eta}]$ and $\omega \in (0, 1]$,
$|\kappa(\omega, \eta) - 1| \le \max(|1 - \underline{\eta}|, |\overline{\eta} - 1|) \omega$. -/
theorem abs_abalKappa_sub_one_le {ηLow ηHigh η ω : ℝ}
    (hη : η ∈ Set.Icc ηLow ηHigh) (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    |abalKappa ω η - 1| ≤ max |1 - ηLow| |ηHigh - 1| * ω := by
  rcases hη with ⟨hη1, hη2⟩
  rcases hω with ⟨hω0, _⟩
  have hη_abs : |η - 1| ≤ max |1 - ηLow| |ηHigh - 1| := by
    rw [abs_le]
    refine ⟨?_, le_trans (le_trans (by linarith) (le_abs_self (ηHigh - 1))) (le_max_right _ _)⟩
    have h1 : 1 - η ≤ |1 - ηLow| := le_trans (by linarith) (le_abs_self (1 - ηLow))
    have h2 : |1 - ηLow| ≤ max |1 - ηLow| |ηHigh - 1| := le_max_left _ _
    linarith
  rw [abalKappa_sub_one, abs_mul, abs_of_pos hω0, mul_comm]
  exact mul_le_mul_of_nonneg_right hη_abs hω0.le

/-- Quantitative bound on $\max(0, \kappa(\omega, \eta)^2 - 1)$ in terms of $\omega$: for
$\underline{\eta} > 0$, $\eta \in [\underline{\eta}, \overline{\eta}]$, and $\omega \in (0, 1]$,
$\max(0, \kappa(\omega, \eta)^2 - 1) \le
((1 + \max(1, \overline{\eta})) \max(|1 - \underline{\eta}|, |\overline{\eta} - 1|)) \omega$. -/
theorem max_zero_abalKappa_sq_sub_one_le {ηLow ηHigh η ω : ℝ}
    (hLow : 0 < ηLow) (hη : η ∈ Set.Icc ηLow ηHigh) (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    max 0 ((abalKappa ω η) ^ 2 - 1) ≤
      ((1 + max 1 ηHigh) * max |1 - ηLow| |ηHigh - 1|) * ω := by
  have hκ_pos : 0 < abalKappa ω η := abalKappa_pos hLow hη.1 hω
  have hκ_le : abalKappa ω η ≤ max 1 ηHigh := abalKappa_le_max_one hη.2 hω
  have h_abs := abs_abalKappa_sub_one_le hη hω
  have h_nonneg : 0 ≤ ((1 + max 1 ηHigh) * max |1 - ηLow| |ηHigh - 1|) * ω := by
    refine mul_nonneg (mul_nonneg ?_ (le_trans (abs_nonneg _) (le_max_left _ _))) hω.1.le
    linarith [le_max_left (1 : ℝ) ηHigh]
  refine max_le h_nonneg ?_
  have h_factor : (abalKappa ω η) ^ 2 - 1 = (1 + abalKappa ω η) * (abalKappa ω η - 1) := by ring
  calc
    (abalKappa ω η) ^ 2 - 1
      ≤ (1 + abalKappa ω η) * |abalKappa ω η - 1| := by
        rw [h_factor]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
    _ ≤ (1 + max 1 ηHigh) * (max |1 - ηLow| |ηHigh - 1| * ω) := by
        refine mul_le_mul (by linarith) h_abs (abs_nonneg _) ?_
        linarith [le_max_left (1 : ℝ) ηHigh]
    _ = ((1 + max 1 ηHigh) * max |1 - ηLow| |ηHigh - 1|) * ω := by ring

/-- Extrapolated primal residual
$\mathbf{p}^{t+1} = \mathbf{D}(\mathbf{u}^{t+1} + \kappa_t(\mathbf{u}^{t+1} - \mathbf{u}^t)) -
\mathbf{b}$ in Algorithm 1. -/
noncomputable def abalResidual (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (κ : ℝ)
    (u uNext : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin m) :=
  matVec D (uNext + κ • (uNext - u)) - b

theorem abalResidual_def (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (κ : ℝ) (u uNext : EuclideanSpace ℂ (Fin n)) :
    abalResidual D b κ u uNext = matVec D (uNext + κ • (uNext - u)) - b := rfl

@[simp, grind =]
theorem abalResidual_one (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (u uNext : EuclideanSpace ℂ (Fin n)) :
    abalResidual D b 1 u uNext = balDualResidual D b u uNext := by
  rw [abalResidual_def, balDualResidual_def]; congr 2; rw [one_smul, two_smul, add_sub_assoc]

/-- Dual multiplier update
$\boldsymbol{\lambda}^{t+1} = \boldsymbol{\lambda}^t + \tau_t^{-1}
(\mathbf{D}\mathbf{D}^\dagger + \theta^2 \mathbf{I})^{-1}\mathbf{p}^{t+1}$ in Algorithm 1. -/
noncomputable def abalLamNext (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (θ τNext κ : ℝ)
    (u uNext : EuclideanSpace ℂ (Fin n))
    (lam : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  lam + (τNext⁻¹ : ℝ) • balNormalSolve D θ (abalResidual D b κ u uNext)

theorem abalLamNext_def (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (θ τNext κ : ℝ)
    (u uNext : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    abalLamNext D b θ τNext κ u uNext lam =
      lam + (τNext⁻¹ : ℝ) • balNormalSolve D θ (abalResidual D b κ u uNext) := rfl

/-- Normal-equation form of the ABAL dual update when $\theta \neq 0$ and $\tau_t \neq 0$:
$\boldsymbol{\lambda}^{t+1} = \mathrm{abalLamNext}(\dots)$ if and only if
$\tau_t (\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})
(\boldsymbol{\lambda}^{t+1} - \boldsymbol{\lambda}^t) = \mathbf{p}^{t+1}$. -/
theorem abalLamNext_eq_iff (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) {θ τNext : ℝ} (hθ : θ ≠ 0) (hτNext : τNext ≠ 0)
    (κ : ℝ) (u uNext : EuclideanSpace ℂ (Fin n)) (lam lamNext : EuclideanSpace ℂ (Fin m)) :
    lamNext = abalLamNext D b θ τNext κ u uNext lam ↔
      τNext • matVec (balNormalMat D θ) (lamNext - lam) = abalResidual D b κ u uNext := by
  unfold abalLamNext
  rw [← sub_eq_iff_eq_add', ← matVec_smul, matVec_balNormalMat_eq_iff D hθ]
  refine ⟨fun h ↦ by rw [h, smul_smul, mul_inv_cancel₀ hτNext, one_smul],
    fun h ↦ by rw [← h, smul_smul, inv_mul_cancel₀ hτNext, one_smul]⟩

/-- Single-step relation of the proposed ABAL method (Algorithm 1). -/
def IsABALStep (f : EuclideanSpace ℂ (Fin n) → EReal) (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (θ ηLow ηHigh ω τPrev : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m))
    (uNext : EuclideanSpace ℂ (Fin n)) (lamNext : EuclideanSpace ℂ (Fin m))
    (τNext : ℝ) : Prop :=
  let uTilde := u - τPrev • matAdjVec D lam
  let η := abalEta ηLow ηHigh θ τPrev uTilde uNext lam
  let κ := abalKappa ω η
  IsProxPoint f τPrev uTilde uNext ∧
    τNext = κ * τPrev ∧
    lamNext = abalLamNext D b θ τNext κ u uNext lam

theorem isABALStep_def (f : EuclideanSpace ℂ (Fin n) → EReal) (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (θ ηLow ηHigh ω τPrev : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m))
    (uNext : EuclideanSpace ℂ (Fin n)) (lamNext : EuclideanSpace ℂ (Fin m)) (τNext : ℝ) :
    IsABALStep f D b θ ηLow ηHigh ω τPrev u lam uNext lamNext τNext ↔
      let uTilde := u - τPrev • matAdjVec D lam
      let η := abalEta ηLow ηHigh θ τPrev uTilde uNext lam
      let κ := abalKappa ω η
      IsProxPoint f τPrev uTilde uNext ∧
        τNext = κ * τPrev ∧
        lamNext = abalLamNext D b θ τNext κ u uNext lam := Iff.rfl

/-- Full iterative trajectory predicate for the ABAL method (Algorithm 1) across
$t \in \mathbb{N}$. -/
def IsABALTrajectory (f : EuclideanSpace ℂ (Fin n) → EReal) (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (θ ηLow ηHigh : ℝ) (ω : ℕ → ℝ)
    (τ : ℕ → ℝ) (u : ℕ → EuclideanSpace ℂ (Fin n))
    (lam : ℕ → EuclideanSpace ℂ (Fin m)) : Prop :=
  ∀ t : ℕ,
    IsABALStep f D b θ ηLow ηHigh (ω t) (τ t) (u t) (lam t) (u (t + 1)) (lam (t + 1))
      (τ (t + 1))

theorem isABALTrajectory_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m))
    (θ ηLow ηHigh : ℝ) (ω : ℕ → ℝ)
    (τ : ℕ → ℝ) (u : ℕ → EuclideanSpace ℂ (Fin n))
    (lam : ℕ → EuclideanSpace ℂ (Fin m)) :
    IsABALTrajectory f D b θ ηLow ηHigh ω τ u lam ↔
      ∀ t : ℕ,
        IsABALStep f D b θ ηLow ηHigh (ω t) (τ t) (u t) (lam t) (u (t + 1)) (lam (t + 1))
          (τ (t + 1)) := Iff.rfl

/-- Lifted Douglas-Rachford shadow vector
$\widetilde{\mathbf{x}} = (\mathbf{u} - \tau \mathbf{D}^\dagger\boldsymbol{\lambda},
-\theta\tau\boldsymbol{\lambda}) \in \mathbb{C}^n \times \mathbb{C}^m$ associated with an ABAL
primal-dual pair $(\mathbf{u}, \boldsymbol{\lambda})$ at stepsize $\tau$. -/
noncomputable def abalShadow (D : Matrix (Fin m) (Fin n) ℂ) (θ τ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) :=
  (u - τ • matAdjVec D lam, -(θ * τ) • lam)

theorem abalShadow_def (D : Matrix (Fin m) (Fin n) ℂ) (θ τ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    abalShadow D θ τ u lam = (u - τ • matAdjVec D lam, -(θ * τ) • lam) := rfl

@[simp, grind =]
theorem abalShadow_fst (D : Matrix (Fin m) (Fin n) ℂ) (θ τ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    (abalShadow D θ τ u lam).1 = u - τ • matAdjVec D lam := rfl

@[simp, grind =]
theorem abalShadow_snd (D : Matrix (Fin m) (Fin n) ℂ) (θ τ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    (abalShadow D θ τ u lam).2 = -(θ * τ) • lam := rfl

/-- Exact algebraic equivalence between the ABAL dual update and the non-stationary
Douglas-Rachford splitting shadow update on the lifted affine constraint subspace
(Section II-B): in terms of $\widetilde{\mathbf{x}}^t = \mathrm{abalShadow}(\tau_{t-1},
\mathbf{u}^t, \boldsymbol{\lambda}^t)$ and
$\mathbf{x}^{t+1} = (\mathbf{u}^{t+1}, \mathbf{0})$, the projected iterate
$\mathbf{y}^{t+1} = \mathrm{liftedAffineProj}(\mathbf{D}, \theta, \mathbf{b},
(1 + \kappa_t)\mathbf{x}^{t+1} - \kappa_t\widetilde{\mathbf{x}}^t)$ satisfies
$\widetilde{\mathbf{x}}^{t+1} = \mathbf{y}^{t+1} -
\kappa_t(\mathbf{x}^{t+1} - \widetilde{\mathbf{x}}^t)$. -/
theorem abal_lifted_drs_identity (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) {θ τPrev τNext κ : ℝ}
    (hθ : θ ≠ 0) (hτNext_eq : τNext = κ * τPrev) (hτNext : τNext ≠ 0)
    (u uNext : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    let xTilde := abalShadow D θ τPrev u lam
    let xNext : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) := (uNext, 0)
    let yNext := liftedAffineProj D θ b ((1 + κ) • xNext - κ • xTilde)
    abalShadow D θ τNext uNext (abalLamNext D b θ τNext κ u uNext lam) =
      yNext - κ • (xNext - xTilde) := by
  dsimp only
  set xTilde := abalShadow D θ τPrev u lam
  set xNext : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) := (uNext, 0)
  set p := (1 + κ) • xNext - κ • xTilde
  have hp1 : p.1 = (uNext + κ • (uNext - u)) + τNext • matAdjVec D lam := by
    change (1 + κ) • uNext - κ • (u - τPrev • matAdjVec D lam) =
      (uNext + κ • (uNext - u)) + τNext • matAdjVec D lam
    rw [hτNext_eq, add_smul, one_smul, smul_sub, smul_sub, mul_smul]; abel
  have hp2 : p.2 = (θ * τNext) • lam := by
    change (1 + κ) • (0 : EuclideanSpace ℂ (Fin m)) - κ • (-(θ * τPrev) • lam) =
      (θ * τNext) • lam
    rw [smul_zero, zero_sub, smul_smul, ← neg_smul, hτNext_eq]; congr 1; ring
  have hres :
      liftedAffineResidual D θ b p =
        abalResidual D b κ u uNext + τNext • matVec (balNormalMat D θ) lam := by
    rw [liftedAffineResidual_def, abalResidual_def,
      hp1, hp2, matVec_add, matVec_smul, matVec_balNormalMat, smul_add, smul_smul, smul_smul]
    have hθ2 : θ * (θ * τNext) = τNext * θ ^ 2 := by ring
    rw [hθ2]; abel
  have hd :
      balNormalSolve D θ (liftedAffineResidual D θ b p) =
        τNext • abalLamNext D b θ τNext κ u uNext lam := by
    rw [hres, balNormalSolve_add, balNormalSolve_smul, balNormalSolve_matVec_balNormalMat D hθ,
      abalLamNext_def, smul_add, smul_smul, mul_inv_cancel₀ hτNext, one_smul, add_comm]
  have hdiff : p - κ • (xNext - xTilde) = xNext := by
    dsimp [p]; rw [add_smul, one_smul, smul_sub]; abel
  have hdiff1 : p.1 - (κ • (xNext - xTilde)).1 = uNext := congr_arg Prod.fst hdiff
  have hdiff2 : p.2 - (κ • (xNext - xTilde)).2 = 0 := congr_arg Prod.snd hdiff
  refine Prod.ext ?_ ?_
  · change uNext - τNext • matAdjVec D (abalLamNext D b θ τNext κ u uNext lam) =
      (p.1 - matAdjVec D (balNormalSolve D θ (liftedAffineResidual D θ b p))) -
        (κ • (xNext - xTilde)).1
    rw [hd, matAdjVec_smul, sub_right_comm, hdiff1]
  · change -(θ * τNext) • abalLamNext D b θ τNext κ u uNext lam =
      (p.2 - θ • balNormalSolve D θ (liftedAffineResidual D θ b p)) -
        (κ • (xNext - xTilde)).2
    rw [hd, smul_smul, sub_right_comm, hdiff2, zero_sub, ← neg_smul]

/-! ### Section 2: One-Step Quasi-Fejér Lyapunov Inequality -/

/-- Primal-dual Lyapunov distance functional
$V_\tau(\mathbf{u}, \boldsymbol{\lambda}; \mathbf{u}^*, \boldsymbol{\lambda}^*) =
\|(\mathbf{u} - \mathbf{u}^*) - \tau \mathbf{D}^\dagger(\boldsymbol{\lambda} -
\boldsymbol{\lambda}^*)\|^2 + (\theta\tau)^2 \|\boldsymbol{\lambda} - \boldsymbol{\lambda}^*\|^2$
measuring the squared Euclidean distance between the lifted shadow vectors of
$(\mathbf{u}, \boldsymbol{\lambda})$ and $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$. -/
noncomputable def abalLyapunov (D : Matrix (Fin m) (Fin n) ℂ) (θ τ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) : ℝ :=
  ‖(u - uStar) - τ • matAdjVec D (lam - lamStar)‖ ^ 2 +
    (θ * τ) ^ 2 * ‖lam - lamStar‖ ^ 2

theorem abalLyapunov_def (D : Matrix (Fin m) (Fin n) ℂ) (θ τ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) :
    abalLyapunov D θ τ u lam uStar lamStar =
      ‖(u - uStar) - τ • matAdjVec D (lam - lamStar)‖ ^ 2 +
        (θ * τ) ^ 2 * ‖lam - lamStar‖ ^ 2 := rfl

theorem abalLyapunov_nonneg (D : Matrix (Fin m) (Fin n) ℂ) (θ τ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) :
    0 ≤ abalLyapunov D θ τ u lam uStar lamStar :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

@[simp, grind =]
theorem abalLyapunov_self (D : Matrix (Fin m) (Fin n) ℂ) (θ τ : ℝ)
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) :
    abalLyapunov D θ τ uStar lamStar uStar lamStar = 0 := by simp [abalLyapunov]

/-- The Lyapunov functional `abalLyapunov` coincides with the squared distance in
$\mathbb{C}^n \times \mathbb{C}^m$ between the lifted shadow vectors
`abalShadow D θ τ u lam` and `abalShadow D θ τ uStar lamStar`. -/
theorem abalLyapunov_eq_shadow_dist_sq (D : Matrix (Fin m) (Fin n) ℂ) (θ τ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) :
    abalLyapunov D θ τ u lam uStar lamStar =
      ‖(abalShadow D θ τ u lam).1 - (abalShadow D θ τ uStar lamStar).1‖ ^ 2 +
        ‖(abalShadow D θ τ u lam).2 - (abalShadow D θ τ uStar lamStar).2‖ ^ 2 := by
  unfold abalLyapunov abalShadow; dsimp only
  have h1 :
      (u - τ • matAdjVec D lam) - (uStar - τ • matAdjVec D lamStar) =
        (u - uStar) - τ • matAdjVec D (lam - lamStar) := by
    rw [matAdjVec_sub, smul_sub]; abel
  have h2 : -(θ * τ) • lam - -(θ * τ) • lamStar = (-(θ * τ)) • (lam - lamStar) := by
    rw [← smul_sub]
  rw [h1, h2, norm_smul_sq, neg_sq]

/-- Exact one-step quadratic identity for the ABAL Lyapunov functional along a single step with
$\tau_t = \kappa_t \tau_{t-1}$, $\theta \neq 0$, $\tau_{t-1} \neq 0$, and $\tau_t \neq 0$,
relative to any primal-feasible reference pair $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$ with
$\mathbf{D}\mathbf{u}^* = \mathbf{b}$. -/
theorem abalLyapunov_step_identity (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) {θ τPrev τNext κ : ℝ}
    (hθ : θ ≠ 0) (hτPrev : τPrev ≠ 0) (hτNext_eq : τNext = κ * τPrev) (hτNext : τNext ≠ 0)
    (u uNext uStar : EuclideanSpace ℂ (Fin n))
    (lam lamNext lamStar : EuclideanSpace ℂ (Fin m))
    (hLamNext : lamNext = abalLamNext D b θ τNext κ u uNext lam)
    (hFeas : matVec D uStar = b) :
    let b₁ := (τPrev⁻¹ : ℝ) • ((u - τPrev • matAdjVec D lam) - uNext) + matAdjVec D lamStar
    let b₂ := -θ • (lam - lamStar)
    abalLyapunov D θ τNext uNext lamNext uStar lamStar +
        ‖κ • (u - uNext) + τNext • matAdjVec D (lamNext - lam)‖ ^ 2 +
        (θ * τNext) ^ 2 * ‖lamNext - lam‖ ^ 2 =
      ‖uNext - uStar‖ ^ 2 + κ ^ 2 * (τPrev ^ 2 * (‖b₁‖ ^ 2 + ‖b₂‖ ^ 2)) := by
  dsimp only
  set a := uNext - uStar
  set b₁ := (τPrev⁻¹ : ℝ) • ((u - τPrev • matAdjVec D lam) - uNext) + matAdjVec D lamStar
  set b₂ := -θ • (lam - lamStar)
  set c₁ := matAdjVec D (lamNext - lamStar)
  set c₂ := θ • (lamNext - lamStar)
  have hτPrev_b₁ : τPrev • b₁ = (u - uNext) - τPrev • matAdjVec D (lam - lamStar) := by
    dsimp [b₁]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hτPrev, one_smul, matAdjVec_sub, smul_sub]; abel
  have h_sum₁ :
      τNext • (b₁ + c₁) = κ • (u - uNext) + τNext • matAdjVec D (lamNext - lam) := by
    rw [smul_add, hτNext_eq, mul_smul, hτPrev_b₁, smul_sub, ← mul_smul, ← hτNext_eq]
    dsimp [c₁]
    rw [matAdjVec_sub, matAdjVec_sub, matAdjVec_sub, smul_sub, smul_sub, smul_sub, smul_sub]; abel
  have h_sum₂ : b₂ + c₂ = θ • (lamNext - lam) := by
    dsimp [b₂, c₂]; rw [neg_smul, smul_sub, smul_sub, smul_sub]; abel
  have h_diss₁ :
      ‖κ • (u - uNext) + τNext • matAdjVec D (lamNext - lam)‖ ^ 2 = τNext ^ 2 * ‖b₁ + c₁‖ ^ 2 := by
    rw [← h_sum₁, norm_smul_sq]
  have h_diss₂ : (θ * τNext) ^ 2 * ‖lamNext - lam‖ ^ 2 = τNext ^ 2 * ‖b₂ + c₂‖ ^ 2 := by
    rw [h_sum₂, norm_smul_sq]; ring
  have h_lyap_next :
      abalLyapunov D θ τNext uNext lamNext uStar lamStar =
        ‖a‖ ^ 2 - 2 * τNext * ⟪a, c₁⟫_ℝ + τNext ^ 2 * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
    unfold abalLyapunov
    have hc2_norm : (θ * τNext) ^ 2 * ‖lamNext - lamStar‖ ^ 2 = τNext ^ 2 * ‖c₂‖ ^ 2 := by
      dsimp [c₂]; rw [norm_smul_sq]; ring
    change ‖a - τNext • c₁‖ ^ 2 + (θ * τNext) ^ 2 * ‖lamNext - lamStar‖ ^ 2 =
      ‖a‖ ^ 2 - 2 * τNext * ⟪a, c₁⟫_ℝ + τNext ^ 2 * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2)
    rw [hc2_norm, norm_sub_sq_real, real_inner_smul_right, norm_smul_sq]; ring
  have h_normal := (abalLamNext_eq_iff D b hθ hτNext κ u uNext lam lamNext).mp hLamNext
  have h_res_eq : abalResidual D b κ u uNext = matVec D (a - κ • (u - uNext)) := by
    rw [abalResidual_def, ← hFeas, ← matVec_sub]; congr 1; dsimp [a]; rw [smul_sub, smul_sub]; abel
  have h_mat_eq : matVec D (a - τNext • (b₁ + c₁)) = (τNext * θ) • (b₂ + c₂) := by
    have h_lhs : matVec D (a - τNext • (b₁ + c₁)) =
        abalResidual D b κ u uNext - τNext • matVec D (matAdjVec D (lamNext - lam)) := by
      rw [h_sum₁, ← sub_sub, matVec_sub, matVec_smul, ← h_res_eq]
    have h_rhs : (τNext * θ) • (b₂ + c₂) = τNext • ((θ ^ 2 : ℝ) • (lamNext - lam)) := by
      rw [h_sum₂, smul_smul, smul_smul]; congr 1; ring
    rw [h_lhs, h_rhs, ← h_normal, matVec_balNormalMat, smul_add, add_sub_cancel_left]
  have h_inner_a_c₁ : ⟪a, c₁⟫_ℝ = τNext * (⟪b₁ + c₁, c₁⟫_ℝ + ⟪b₂ + c₂, c₂⟫_ℝ) := by
    have h1 : ⟪a - τNext • (b₁ + c₁), c₁⟫_ℝ = ⟪(τNext * θ) • (b₂ + c₂), lamNext - lamStar⟫_ℝ := by
      dsimp [c₁]; rw [← inner_matVec_real, h_mat_eq]
    rw [inner_sub_left, real_inner_smul_left] at h1
    have h2 : ⟪(τNext * θ) • (b₂ + c₂), lamNext - lamStar⟫_ℝ = τNext * ⟪b₂ + c₂, c₂⟫_ℝ := by
      dsimp [c₂]; rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    linarith
  have h_sq₁ : ‖c₁‖ ^ 2 + ‖b₁ + c₁‖ ^ 2 - 2 * ⟪b₁ + c₁, c₁⟫_ℝ = ‖b₁‖ ^ 2 := by
    have hsub := norm_sub_sq_real (b₁ + c₁) c₁; rw [add_sub_cancel_right] at hsub; linarith
  have h_sq₂ : ‖c₂‖ ^ 2 + ‖b₂ + c₂‖ ^ 2 - 2 * ⟪b₂ + c₂, c₂⟫_ℝ = ‖b₂‖ ^ 2 := by
    have hsub := norm_sub_sq_real (b₂ + c₂) c₂; rw [add_sub_cancel_right] at hsub; linarith
  rw [h_lyap_next, h_diss₁, h_diss₂, h_inner_a_c₁, hτNext_eq]
  linear_combination (κ * τPrev) ^ 2 * h_sq₁ + (κ * τPrev) ^ 2 * h_sq₂

/-- One-step quasi-Fejér Lyapunov dissipation inequality for Algorithm 1:
for any step $(\mathbf{u}^t, \boldsymbol{\lambda}^t, \tau_{t-1}) \to
(\mathbf{u}^{t+1}, \boldsymbol{\lambda}^{t+1}, \tau_t)$ of Algorithm 1 with
$\tau_{t-1} > 0$, $\kappa_t > 0$, $\theta \neq 0$, and any KKT pair
$(\mathbf{u}^*, \boldsymbol{\lambda}^*)$,
$V_{\tau_t}(\mathbf{u}^{t+1}, \boldsymbol{\lambda}^{t+1}) +
\|\kappa_t(\mathbf{u}^t - \mathbf{u}^{t+1}) +
\tau_t \mathbf{D}^\dagger(\boldsymbol{\lambda}^{t+1} - \boldsymbol{\lambda}^t)\|^2 +
(\theta\tau_t)^2 \|\boldsymbol{\lambda}^{t+1} - \boldsymbol{\lambda}^t\|^2
\le (1 + \max(0, \kappa_t^2 - 1)) V_{\tau_{t-1}}(\mathbf{u}^t, \boldsymbol{\lambda}^t)$. -/
theorem abalLyapunov_step_le {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {θ τPrev τNext κ : ℝ}
    (hθ : θ ≠ 0) (hτPrev : 0 < τPrev) (hκ : 0 < κ) (hτNext_eq : τNext = κ * τPrev)
    {u uNext uStar : EuclideanSpace ℂ (Fin n)}
    {lam lamNext lamStar : EuclideanSpace ℂ (Fin m)}
    (hProx : IsProxPoint f τPrev (u - τPrev • matAdjVec D lam) uNext)
    (hLamNext : lamNext = abalLamNext D b θ τNext κ u uNext lam)
    (hKKT : IsKKTPair f D b uStar lamStar) :
    abalLyapunov D θ τNext uNext lamNext uStar lamStar +
        ‖κ • (u - uNext) + τNext • matAdjVec D (lamNext - lam)‖ ^ 2 +
        (θ * τNext) ^ 2 * ‖lamNext - lam‖ ^ 2 ≤
      (1 + max 0 (κ ^ 2 - 1)) * abalLyapunov D θ τPrev u lam uStar lamStar := by
  have hτNext_pos : 0 < τNext := by rw [hτNext_eq]; exact mul_pos hκ hτPrev
  set a := uNext - uStar
  set b₁ := (τPrev⁻¹ : ℝ) • ((u - τPrev • matAdjVec D lam) - uNext) + matAdjVec D lamStar
  set b₂ := -θ • (lam - lamStar)
  have hid := abalLyapunov_step_identity D b hθ hτPrev.ne' hτNext_eq hτNext_pos.ne'
    u uNext uStar lam lamNext lamStar hLamNext hKKT.feasible
  dsimp only at hid
  have hτPrev_b₁ : τPrev • b₁ = (u - uNext) - τPrev • matAdjVec D (lam - lamStar) := by
    dsimp [b₁]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hτPrev.ne', one_smul, matAdjVec_sub, smul_sub]; abel
  have h_lyap_prev :
      abalLyapunov D θ τPrev u lam uStar lamStar =
        ‖a‖ ^ 2 + 2 * τPrev * ⟪a, b₁⟫_ℝ + τPrev ^ 2 * (‖b₁‖ ^ 2 + ‖b₂‖ ^ 2) := by
    unfold abalLyapunov
    have h1 : (u - uStar) - τPrev • matAdjVec D (lam - lamStar) = a + τPrev • b₁ := by
      rw [hτPrev_b₁]; dsimp [a]; abel
    have h2 : (θ * τPrev) ^ 2 * ‖lam - lamStar‖ ^ 2 = τPrev ^ 2 * ‖b₂‖ ^ 2 := by
      dsimp [b₂]; rw [norm_smul_sq, neg_sq]; ring
    rw [h1, h2, norm_add_sq_real, real_inner_smul_right, norm_smul_sq]; ring
  have h_mono : 0 ≤ ⟪a, b₁⟫_ℝ := by
    have hm := erealSubdifferential_monotonicity hProx hKKT.subdiff
    have hb₁_eq :
        (τPrev⁻¹ : ℝ) • (u - τPrev • matAdjVec D lam - uNext) - -matAdjVec D lamStar = b₁ := by
      dsimp [b₁]; abel
    rw [hb₁_eq, real_inner_comm] at hm; exact hm
  have h_inner_nonneg : 0 ≤ 2 * τPrev * ⟪a, b₁⟫_ℝ := by positivity
  have h_b_nonneg : 0 ≤ τPrev ^ 2 * (‖b₁‖ ^ 2 + ‖b₂‖ ^ 2) := by positivity
  have h_a_nonneg : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have h_one_le : 1 ≤ 1 + max 0 (κ ^ 2 - 1) := by linarith [le_max_left (0 : ℝ) (κ ^ 2 - 1)]
  have h_κ_le : κ ^ 2 ≤ 1 + max 0 (κ ^ 2 - 1) := by linarith [le_max_right (0 : ℝ) (κ ^ 2 - 1)]
  rw [hid, h_lyap_prev]; nlinarith

/-! ### Section 3: Stepsize Convergence and Asymptotic Regularity Along ABAL Trajectories -/

/-- Adaptive stepsize ratio sequence $\eta_t$ along a trajectory
$(\tau_t, \mathbf{u}^t, \boldsymbol{\lambda}^t)$ of Algorithm 1. -/
noncomputable def abalTrajEta (D : Matrix (Fin m) (Fin n) ℂ) (θ ηLow ηHigh : ℝ)
    (τ : ℕ → ℝ) (u : ℕ → EuclideanSpace ℂ (Fin n))
    (lam : ℕ → EuclideanSpace ℂ (Fin m)) (t : ℕ) : ℝ :=
  abalEta ηLow ηHigh θ (τ t) (u t - τ t • matAdjVec D (lam t)) (u (t + 1)) (lam t)

/-- Stepsize update factor sequence $\kappa_t = 1 - \omega_t + \omega_t \eta_t$ along a
trajectory $(\tau_t, \mathbf{u}^t, \boldsymbol{\lambda}^t)$ of Algorithm 1. -/
noncomputable def abalTrajKappa (D : Matrix (Fin m) (Fin n) ℂ) (θ ηLow ηHigh : ℝ)
    (ω τ : ℕ → ℝ) (u : ℕ → EuclideanSpace ℂ (Fin n))
    (lam : ℕ → EuclideanSpace ℂ (Fin m)) (t : ℕ) : ℝ :=
  abalKappa (ω t) (abalTrajEta D θ ηLow ηHigh τ u lam t)

/-- One-step dissipation quantity
$D_t = \|\kappa_t(\mathbf{u}^t - \mathbf{u}^{t+1}) +
\tau_{t+1} \mathbf{D}^\dagger(\boldsymbol{\lambda}^{t+1} - \boldsymbol{\lambda}^t)\|^2 +
(\theta\tau_{t+1})^2 \|\boldsymbol{\lambda}^{t+1} - \boldsymbol{\lambda}^t\|^2$
along an ABAL trajectory. -/
noncomputable def abalTrajDissipation (D : Matrix (Fin m) (Fin n) ℂ) (θ ηLow ηHigh : ℝ)
    (ω τ : ℕ → ℝ) (u : ℕ → EuclideanSpace ℂ (Fin n))
    (lam : ℕ → EuclideanSpace ℂ (Fin m)) (t : ℕ) : ℝ :=
  let κ := abalTrajKappa D θ ηLow ηHigh ω τ u lam t
  ‖κ • (u t - u (t + 1)) + τ (t + 1) • matAdjVec D (lam (t + 1) - lam t)‖ ^ 2 +
    (θ * τ (t + 1)) ^ 2 * ‖lam (t + 1) - lam t‖ ^ 2

theorem abalTrajDissipation_nonneg (D : Matrix (Fin m) (Fin n) ℂ) (θ ηLow ηHigh : ℝ)
    (ω τ : ℕ → ℝ) (u : ℕ → EuclideanSpace ℂ (Fin n))
    (lam : ℕ → EuclideanSpace ℂ (Fin m)) (t : ℕ) :
    0 ≤ abalTrajDissipation D θ ηLow ηHigh ω τ u lam t :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Along any ABAL trajectory with $\tau_0 > 0$, $\underline{\eta} > 0$, and
$\omega_t \in (0, 1]$, every stepsize $\tau_t$ is strictly positive. -/
theorem IsABALTrajectory.tau_pos {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {θ ηLow ηHigh : ℝ} {ω τ : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℂ (Fin n)} {lam : ℕ → EuclideanSpace ℂ (Fin m)}
    (hTraj : IsABALTrajectory f D b θ ηLow ηHigh ω τ u lam)
    (hτ0 : 0 < τ 0) (hLow : 0 < ηLow) (hω : ∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ t : ℕ, 0 < τ t := by
  intro t
  induction t with
  | zero => exact hτ0
  | succ t ih =>
    have hκ_pos : 0 < abalTrajKappa D θ ηLow ηHigh ω τ u lam t :=
      abalKappa_pos hLow (le_abalEta _ _ _ _ _ _ _) (hω t)
    rw [(hTraj t).2.1]; exact mul_pos hκ_pos ih

/-- When $\omega_0 = 1$ (as in the initialization remark of Algorithm 1), the initial stepsize
factor satisfies $\kappa_0 = \eta_0$, so $\tau_1 = \eta_0 \tau_0$. -/
theorem abalStep_tau_zero_of_ω0 {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {θ ηLow ηHigh : ℝ} {ω τ : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℂ (Fin n)} {lam : ℕ → EuclideanSpace ℂ (Fin m)}
    (hTraj : IsABALTrajectory f D b θ ηLow ηHigh ω τ u lam)
    (hω0 : ω 0 = 1) :
    τ 1 = abalTrajEta D θ ηLow ηHigh τ u lam 0 * τ 0 := by
  have h0 := (hTraj 0).2.1
  rw [hω0, abalKappa_one_left] at h0
  exact h0

/-- Existence and uniqueness of the Algorithm 1 trajectory for any proper closed convex
objective $f : \mathbb{C}^n \to \mathbb{R} \cup \{\pm\infty\}$, any linear constraint
$\mathbf{D}\mathbf{u} = \mathbf{b}$, positive $\underline{\eta}$ and $\tau_0$, weights
$\omega_t \in (0, 1]$, and arbitrary initial primal-dual iterate
$(\mathbf{u}^0, \boldsymbol{\lambda}^0)$. -/
theorem existsUnique_abalTrajectory {f : EuclideanSpace ℂ (Fin n) → EReal}
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℂ (Fin n) × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m))
    {θ ηLow ηHigh : ℝ} (hLow : 0 < ηLow)
    {ω : ℕ → ℝ} (hω : ∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1)
    {τ0 : ℝ} (hτ0 : 0 < τ0)
    (u0 : EuclideanSpace ℂ (Fin n)) (lam0 : EuclideanSpace ℂ (Fin m)) :
    ∃! traj : ℕ → ℝ × EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m),
      traj 0 = (τ0, u0, lam0) ∧
        IsABALTrajectory f D b θ ηLow ηHigh ω
          (fun t ↦ (traj t).1) (fun t ↦ (traj t).2.1) (fun t ↦ (traj t).2.2) := by
  let step : ℕ → {s : ℝ × EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) // 0 < s.1} →
      {s : ℝ × EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) // 0 < s.1} := fun t s ↦
    let uTilde := s.1.2.1 - s.1.1 • matAdjVec D s.1.2.2
    let uNext := TauCeti.proximalMap f (⟨s.1.1, s.2.le⟩ : NNReal) uTilde
    let κ := abalKappa (ω t) (abalEta ηLow ηHigh θ s.1.1 uTilde uNext s.1.2.2)
    let τNext := κ * s.1.1
    ⟨(τNext, uNext, abalLamNext D b θ τNext κ s.1.2.1 uNext s.1.2.2),
      mul_pos (abalKappa_pos hLow (le_abalEta _ _ _ _ _ _ _) (hω t)) s.2⟩
  let seq : ℕ → {s : ℝ × EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) // 0 < s.1} :=
    fun t ↦ Nat.rec ⟨(τ0, u0, lam0), hτ0⟩ step t
  let traj : ℕ → ℝ × EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) := fun t ↦ (seq t).1
  have hTraj :
      IsABALTrajectory f D b θ ηLow ηHigh ω
        (fun t ↦ (traj t).1) (fun t ↦ (traj t).2.1) (fun t ↦ (traj t).2.2) := fun t ↦
    ⟨isProxPoint_proximalMap hf_prop hf_conv hf_lsc (seq t).2 _, rfl, rfl⟩
  refine ⟨traj, ⟨rfl, hTraj⟩, fun traj' ⟨h0', hTraj'⟩ ↦ funext fun t ↦ ?_⟩
  induction t with
  | zero => exact h0'
  | succ t ih =>
    have hst' := hTraj' t
    have hst := hTraj t
    dsimp only at hst' hst
    rw [ih] at hst'
    have huNext : (traj' (t + 1)).2.1 = (traj (t + 1)).2.1 :=
      eq_of_isProxPoint hst'.1 hst.1 (seq t).2
    have hτNext : (traj' (t + 1)).1 = (traj (t + 1)).1 := by rw [hst'.2.1, hst.2.1, huNext]
    have hlamNext : (traj' (t + 1)).2.2 = (traj (t + 1)).2.2 := by
      rw [hst'.2.2, hst.2.2, huNext, hτNext]
    exact Prod.ext hτNext (Prod.ext huNext hlamNext)

private theorem abs_log_le_inv_mul_abs_sub_one {c x : ℝ}
    (hc_pos : 0 < c) (hc_le_one : c ≤ 1) (hcx : c ≤ x) :
    |Real.log x| ≤ c⁻¹ * |x - 1| := by
  have hx_pos : 0 < x := lt_of_lt_of_le hc_pos hcx
  rcases le_total 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (sub_nonneg.mpr hx1)]
    exact le_trans (by linarith [Real.log_le_sub_one_of_pos hx_pos])
      (mul_le_mul_of_nonneg_right ((one_le_inv₀ hc_pos).mpr hc_le_one) (sub_nonneg.mpr hx1))
  · rw [abs_of_nonpos (Real.log_nonpos hx_pos.le hx1), ← Real.log_inv,
      abs_of_nonpos (sub_nonpos.mpr hx1), neg_sub]
    have h_inv_sub : x⁻¹ - 1 = x⁻¹ * (1 - x) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ hx_pos.ne']
    exact le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos))
      (h_inv_sub ▸ mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hcx) (sub_nonneg.mpr hx1))

/-- Along any ABAL trajectory under the stepsize assumptions of Theorem 1
($\tau_0 > 0$, $0 < \underline{\eta} \le \overline{\eta}$, $\omega_t \in (0, 1]$, and
$\sum_{t=0}^\infty \omega_t < \infty$), the adaptive stepsizes $\tau_t$ are uniformly bounded
away from $0$ and $\infty$, converge to a strictly positive limit $\tau_\infty > 0$, and have
summable step variations $\sum_{t=0}^\infty |\tau_{t+1} - \tau_t| < \infty$. -/
theorem exists_tau_bounds_and_tendsto {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {θ ηLow ηHigh : ℝ} {ω τ : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℂ (Fin n)} {lam : ℕ → EuclideanSpace ℂ (Fin m)}
    (hTraj : IsABALTrajectory f D b θ ηLow ηHigh ω τ u lam)
    (hτ0 : 0 < τ 0) (hLow : 0 < ηLow) (hLowHigh : ηLow ≤ ηHigh)
    (hω : ∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : Summable ω) :
    ∃ τMin τMax τInf : ℝ,
      0 < τMin ∧ τMin ≤ τInf ∧ τInf ≤ τMax ∧
        (∀ t, τMin ≤ τ t ∧ τ t ≤ τMax) ∧
        Tendsto τ atTop (𝓝 τInf) ∧
        Summable (fun t ↦ |τ (t + 1) - τ t|) := by
  have hτ_pos : ∀ t, 0 < τ t := hTraj.tau_pos hτ0 hLow hω
  set κ := abalTrajKappa D θ ηLow ηHigh ω τ u lam
  set c := min 1 ηLow
  have hc_pos : 0 < c := lt_min zero_lt_one hLow
  have hη_mem : ∀ t, abalTrajEta D θ ηLow ηHigh τ u lam t ∈ Set.Icc ηLow ηHigh :=
    fun t ↦ abalEta_mem_Icc hLowHigh θ (τ t) _ _ _
  have hκ_ge_c : ∀ t, c ≤ κ t := fun t ↦ min_one_le_abalKappa (hη_mem t).1 (hω t)
  have hκ_pos : ∀ t, 0 < κ t := fun t ↦ lt_of_lt_of_le hc_pos (hκ_ge_c t)
  have hstep : ∀ t, τ (t + 1) = κ t * τ t := fun t ↦ (hTraj t).2.1
  have h_abs_log_sum : Summable (fun t ↦ |Real.log (κ t)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ by
      calc |Real.log (κ t)| ≤ c⁻¹ * |κ t - 1| :=
            abs_log_le_inv_mul_abs_sub_one hc_pos (min_le_left 1 ηLow) (hκ_ge_c t)
        _ ≤ c⁻¹ * (max |1 - ηLow| |ηHigh - 1| * ω t) :=
            mul_le_mul_of_nonneg_left (abs_abalKappa_sub_one_le (hη_mem t) (hω t)) (by positivity)
        _ = (c⁻¹ * max |1 - ηLow| |ηHigh - 1|) * ω t := by ring)
      (hω_sum.mul_left _)
  have h_log_sum : Summable (fun t ↦ Real.log (κ t)) := h_abs_log_sum.of_abs
  have h_log_tau :
      ∀ t, Real.log (τ t) = Real.log (τ 0) + ∑ j ∈ Finset.range t, Real.log (κ j) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hstep t, Real.log_mul (hκ_pos t).ne' (hτ_pos t).ne', ih, Finset.sum_range_succ]; ring
  set S := ∑' j, |Real.log (κ j)|
  set L := Real.log (τ 0) + ∑' j, Real.log (κ j)
  set τMin := Real.exp (Real.log (τ 0) - S)
  set τMax := Real.exp (Real.log (τ 0) + S)
  set τInf := Real.exp L
  have h_tau_bounds : ∀ t, τMin ≤ τ t ∧ τ t ≤ τMax := fun t ↦ by
    have h_abs_sum : |∑ j ∈ Finset.range t, Real.log (κ j)| ≤ S :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (h_abs_log_sum.sum_le_tsum (Finset.range t) (fun _ _ ↦ abs_nonneg _))
    rw [abs_le] at h_abs_sum
    refine ⟨?_, ?_⟩ <;> rw [← Real.exp_log (hτ_pos t), h_log_tau t] <;>
      exact Real.exp_le_exp.mpr (by linarith)
  have h_tendsto_tau : Tendsto τ atTop (𝓝 τInf) :=
    ((Real.continuous_exp.tendsto L).comp
      ((tendsto_const_nhds.add h_log_sum.hasSum.tendsto_sum_nat).congr
        (fun t ↦ (h_log_tau t).symm))).congr (fun t ↦ Real.exp_log (hτ_pos t))
  have h_diff_sum : Summable (fun t ↦ |τ (t + 1) - τ t|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ by
      have h_eq : τ (t + 1) - τ t = (κ t - 1) * τ t := by rw [hstep t]; ring
      rw [h_eq, abs_mul, abs_of_pos (hτ_pos t)]
      calc |κ t - 1| * τ t ≤ (max |1 - ηLow| |ηHigh - 1| * ω t) * τMax :=
            mul_le_mul (abs_abalKappa_sub_one_le (hη_mem t) (hω t)) (h_tau_bounds t).2
              (hτ_pos t).le (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (hω t).1.le)
        _ = (τMax * max |1 - ηLow| |ηHigh - 1|) * ω t := by ring)
      (hω_sum.mul_left _)
  exact ⟨τMin, τMax, τInf, Real.exp_pos _,
    ge_of_tendsto' h_tendsto_tau (fun t ↦ (h_tau_bounds t).1),
    le_of_tendsto' h_tendsto_tau (fun t ↦ (h_tau_bounds t).2),
    h_tau_bounds, h_tendsto_tau, h_diff_sum⟩

/-- Multiplicative-to-additive quasi-Fejér convergence lemma for nonnegative real sequences:
if $0 \le V_t$, $0 \le D_t$, $0 \le \nu_t$ with $\sum_{t=0}^\infty \nu_t < \infty$, and
$V_{t+1} + D_t \le (1 + \nu_t) V_t$ for all $t$, then $V_t \le \exp(\sum_j \nu_j) V_0$,
$\sum_{t=0}^\infty D_t < \infty$, and $V_t$ converges to a finite nonnegative limit. -/
theorem quasiFejer_mult_dissipation {V D ν : ℕ → ℝ}
    (hV : ∀ t, 0 ≤ V t) (hD : ∀ t, 0 ≤ D t) (hν : ∀ t, 0 ≤ ν t)
    (hν_sum : Summable ν) (hstep : ∀ t, V (t + 1) + D t ≤ (1 + ν t) * V t) :
    (∀ t, V t ≤ Real.exp (∑' j, ν j) * V 0) ∧
      Summable D ∧
      ∃ l ≥ 0, Tendsto V atTop (𝓝 l) := by
  have hV_prod : ∀ t, V t ≤ (∏ j ∈ Finset.range t, (1 + ν j)) * V 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      calc V (t + 1) ≤ (1 + ν t) * V t := le_trans (le_add_of_nonneg_right (hD t)) (hstep t)
        _ ≤ (1 + ν t) * ((∏ j ∈ Finset.range t, (1 + ν j)) * V 0) :=
            mul_le_mul_of_nonneg_left ih (by linarith [hν t])
        _ = (∏ j ∈ Finset.range (t + 1), (1 + ν j)) * V 0 := by rw [Finset.prod_range_succ]; ring
  have h_prod_exp :
      ∀ t, ∏ j ∈ Finset.range t, (1 + ν j) ≤ Real.exp (∑ j ∈ Finset.range t, ν j) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
      exact mul_le_mul ih (by linarith [Real.add_one_le_exp (ν t)]) (by linarith [hν t])
        (Real.exp_pos _).le
  have hV_bound : ∀ t, V t ≤ Real.exp (∑' j, ν j) * V 0 := fun t ↦
    le_trans (hV_prod t) (mul_le_mul_of_nonneg_right (le_trans (h_prod_exp t)
      (Real.exp_le_exp.mpr (hν_sum.sum_le_tsum (Finset.range t) (fun j _ ↦ hν j)))) (hV 0))
  set M := Real.exp (∑' j, ν j) * V 0
  set ε : ℕ → ℝ := fun t ↦ ν t * M
  have hε_nonneg : ∀ t, 0 ≤ ε t := fun t ↦ mul_nonneg (hν t) (mul_nonneg (Real.exp_pos _).le (hV 0))
  have hε_sum : Summable ε := hν_sum.mul_right M
  have h_add_step : ∀ t, V (t + 1) + D t ≤ V t + ε t := fun t ↦ by
    have := mul_le_mul_of_nonneg_left (hV_bound t) (hν t); linarith [hstep t]
  have h_tele :
      ∀ N, V N + ∑ t ∈ Finset.range N, D t ≤ V 0 + ∑ t ∈ Finset.range N, ε t := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith [h_add_step N, ih]
  have hD_sum : Summable D := summable_of_sum_range_le hD (c := V 0 + ∑' t, ε t) fun N ↦ by
    linarith [h_tele N, hV N, hε_sum.sum_le_tsum (Finset.range N) (fun t _ ↦ hε_nonneg t)]
  set W : ℕ → ℝ := fun t ↦ V t - ∑ j ∈ Finset.range t, ε j
  have hW_anti : Antitone W := antitone_nat_of_succ_le fun t ↦ by
    dsimp [W]; rw [Finset.sum_range_succ]; linarith [h_add_step t, hD t]
  have hW_bdd : BddBelow (Set.range W) := ⟨-(∑' j, ε j), by
    rintro _ ⟨t, rfl⟩; dsimp [W]
    linarith [hV t, hε_sum.sum_le_tsum (Finset.range t) (fun j _ ↦ hε_nonneg j)]⟩
  have hV_tendsto : Tendsto V atTop (𝓝 ((⨅ t, W t) + ∑' j, ε j)) :=
    ((tendsto_atTop_ciInf hW_anti hW_bdd).add hε_sum.hasSum.tendsto_sum_nat).congr
      (fun t ↦ sub_add_cancel (V t) _)
  exact ⟨hV_bound, hD_sum, ⟨(⨅ t, W t) + ∑' j, ε j, ge_of_tendsto' hV_tendsto hV, hV_tendsto⟩⟩

/-- Along any ABAL trajectory under the stepsize assumptions of Theorem 1 and relative to any
KKT pair $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$, the Lyapunov sequence
$V_{\tau_t}(\mathbf{u}^t, \boldsymbol{\lambda}^t; \mathbf{u}^*, \boldsymbol{\lambda}^*)$ is
uniformly bounded and converges to a finite nonnegative limit, and the one-step dissipation
sequence `abalTrajDissipation` is summable. -/
theorem abalLyapunov_trajectory_convergence {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {θ ηLow ηHigh : ℝ} {ω τ : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℂ (Fin n)} {lam : ℕ → EuclideanSpace ℂ (Fin m)}
    {uStar : EuclideanSpace ℂ (Fin n)} {lamStar : EuclideanSpace ℂ (Fin m)}
    (hTraj : IsABALTrajectory f D b θ ηLow ηHigh ω τ u lam)
    (hKKT : IsKKTPair f D b uStar lamStar)
    (hτ0 : 0 < τ 0) (hθ : 0 < θ) (hLow : 0 < ηLow) (hLowHigh : ηLow ≤ ηHigh)
    (hω : ∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : Summable ω) :
    (∃ M ≥ 0, ∀ t, abalLyapunov D θ (τ t) (u t) (lam t) uStar lamStar ≤ M) ∧
      Summable (abalTrajDissipation D θ ηLow ηHigh ω τ u lam) ∧
      ∃ l ≥ 0,
        Tendsto (fun t ↦ abalLyapunov D θ (τ t) (u t) (lam t) uStar lamStar)
          atTop (𝓝 l) := by
  have hτ_pos : ∀ t, 0 < τ t := hTraj.tau_pos hτ0 hLow hω
  set κ := abalTrajKappa D θ ηLow ηHigh ω τ u lam
  set ν : ℕ → ℝ := fun t ↦ max 0 ((κ t) ^ 2 - 1)
  have hη_mem : ∀ t, abalTrajEta D θ ηLow ηHigh τ u lam t ∈ Set.Icc ηLow ηHigh :=
    fun t ↦ abalEta_mem_Icc hLowHigh θ (τ t) _ _ _
  have hκ_pos : ∀ t, 0 < κ t := fun t ↦ abalKappa_pos hLow (hη_mem t).1 (hω t)
  have hν_nonneg : ∀ t, 0 ≤ ν t := fun t ↦ le_max_left 0 _
  have hν_le : ∀ t, ν t ≤ ((1 + max 1 ηHigh) * max |1 - ηLow| |ηHigh - 1|) * ω t :=
    fun t ↦ max_zero_abalKappa_sq_sub_one_le hLow (hη_mem t) (hω t)
  have hν_sum : Summable ν :=
    Summable.of_nonneg_of_le hν_nonneg hν_le
      (hω_sum.mul_left ((1 + max 1 ηHigh) * max |1 - ηLow| |ηHigh - 1|))
  set V : ℕ → ℝ := fun t ↦ abalLyapunov D θ (τ t) (u t) (lam t) uStar lamStar
  set Diss := abalTrajDissipation D θ ηLow ηHigh ω τ u lam
  have hV_nonneg : ∀ t, 0 ≤ V t :=
    fun t ↦ abalLyapunov_nonneg D θ (τ t) (u t) (lam t) uStar lamStar
  have hD_nonneg : ∀ t, 0 ≤ Diss t :=
    fun t ↦ abalTrajDissipation_nonneg D θ ηLow ηHigh ω τ u lam t
  have h_step : ∀ t, V (t + 1) + Diss t ≤ (1 + ν t) * V t := fun t ↦ by
    have hst := hTraj t
    have hle := abalLyapunov_step_le hθ.ne' (hτ_pos t) (hκ_pos t) hst.2.1 hst.1 hst.2.2 hKKT
    dsimp [V, Diss, abalTrajDissipation, κ, ν]; linarith
  obtain ⟨hV_bound, hD_sum, hl⟩ :=
    quasiFejer_mult_dissipation hV_nonneg hD_nonneg hν_nonneg hν_sum h_step
  exact ⟨⟨Real.exp (∑' j, ν j) * V 0,
    mul_nonneg (Real.exp_pos _).le (hV_nonneg 0), hV_bound⟩, hD_sum, hl⟩

private theorem norm_le_inv_mul_sqrt_of_sq_le {c s B x : ℝ}
    (hc : 0 < c) (hcs : c ≤ s) (hx : 0 ≤ x) (hB : s ^ 2 * x ^ 2 ≤ B) :
    x ≤ c⁻¹ * Real.sqrt B := by
  have hsq : (c * x) ^ 2 ≤ B := by
    calc (c * x) ^ 2 ≤ (s * x) ^ 2 := by gcongr
      _ = s ^ 2 * x ^ 2 := by ring
      _ ≤ B := hB
  calc x = c⁻¹ * (c * x) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * Real.sqrt B := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (by positivity)

/-- Asymptotic regularity and uniform trajectory boundedness for Algorithm 1:
along any ABAL trajectory admitting a KKT pair $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$,
the primal and dual step differences satisfy
$\boldsymbol{\lambda}^{t+1} - \boldsymbol{\lambda}^t \to \mathbf{0}$ and
$\mathbf{u}^{t+1} - \mathbf{u}^t \to \mathbf{0}$, the primal residual satisfies
$\mathbf{D}\mathbf{u}^t \to \mathbf{b}$, and both $\{\mathbf{u}^t\}$ and
$\{\boldsymbol{\lambda}^t\}$ are uniformly bounded in norm. -/
theorem abal_trajectory_asymptotic_regularity {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {θ ηLow ηHigh : ℝ} {ω τ : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℂ (Fin n)} {lam : ℕ → EuclideanSpace ℂ (Fin m)}
    {uStar : EuclideanSpace ℂ (Fin n)} {lamStar : EuclideanSpace ℂ (Fin m)}
    (hTraj : IsABALTrajectory f D b θ ηLow ηHigh ω τ u lam)
    (hKKT : IsKKTPair f D b uStar lamStar)
    (hτ0 : 0 < τ 0) (hθ : 0 < θ) (hLow : 0 < ηLow) (hLowHigh : ηLow ≤ ηHigh)
    (hω : ∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : Summable ω) :
    Tendsto (fun t ↦ lam (t + 1) - lam t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ u (t + 1) - u t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ matVec D (u t)) atTop (𝓝 b) ∧
      ∃ R ≥ 0, ∀ t, ‖u t‖ ≤ R ∧ ‖lam t‖ ≤ R := by
  obtain ⟨τMin, τMax, τInf, hτMin_pos, _, _, hτ_bounds, hτ_tendsto, _⟩ :=
    exists_tau_bounds_and_tendsto hTraj hτ0 hLow hLowHigh hω hω_sum
  obtain ⟨⟨M, _, hV_le_M⟩, hDiss_sum, _⟩ :=
    abalLyapunov_trajectory_convergence hTraj hKKT hτ0 hθ hLow hLowHigh hω hω_sum
  set Diss := abalTrajDissipation D θ ηLow ηHigh ω τ u lam
  set κ := abalTrajKappa D θ ηLow ηHigh ω τ u lam
  have hη_mem : ∀ t, abalTrajEta D θ ηLow ηHigh τ u lam t ∈ Set.Icc ηLow ηHigh :=
    fun t ↦ abalEta_mem_Icc hLowHigh θ (τ t) _ _ _
  have h_sqrt_Diss_zero : Tendsto (fun t ↦ Real.sqrt (Diss t)) atTop (𝓝 0) :=
    tendsto_sqrt_zero hDiss_sum.tendsto_atTop_zero
  have hθτMin_pos : 0 < θ * τMin := mul_pos hθ hτMin_pos
  have h_lam_diff_norm :
      ∀ t, ‖lam (t + 1) - lam t‖ ≤ (θ * τMin)⁻¹ * Real.sqrt (Diss t) := fun t ↦
    norm_le_inv_mul_sqrt_of_sq_le hθτMin_pos
      (mul_le_mul_of_nonneg_left (hτ_bounds (t + 1)).1 hθ.le) (norm_nonneg _)
      (le_add_of_nonneg_left (sq_nonneg _))
  have h_lam_diff_zero : Tendsto (fun t ↦ lam (t + 1) - lam t) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) h_lam_diff_norm ?_
    simpa using h_sqrt_Diss_zero.const_mul (θ * τMin)⁻¹
  set z : ℕ → EuclideanSpace ℂ (Fin n) :=
    fun t ↦ κ t • (u t - u (t + 1)) + τ (t + 1) • matAdjVec D (lam (t + 1) - lam t)
  have hz_zero : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ Real.le_sqrt_of_sq_le ?_)
      h_sqrt_Diss_zero
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hτ_succ : Tendsto (fun t ↦ τ (t + 1)) atTop (𝓝 τInf) :=
    hτ_tendsto.comp (tendsto_add_atTop_nat 1)
  have h_adj_diff_zero :
      Tendsto (fun t ↦ τ (t + 1) • matAdjVec D (lam (t + 1) - lam t)) atTop (𝓝 0) := by
    have h1 := hτ_succ.smul (tendsto_matAdjVec_zero D h_lam_diff_zero); rwa [smul_zero] at h1
  have h_κ_u_diff_zero :
      Tendsto (fun t ↦ κ t • (u t - u (t + 1))) atTop (𝓝 0) := by
    have h1 := hz_zero.sub h_adj_diff_zero; rw [sub_zero] at h1
    exact h1.congr (fun t ↦ add_sub_cancel_right _ _)
  set c := min 1 ηLow
  have hc_pos : 0 < c := lt_min zero_lt_one hLow
  have h_u_diff_norm :
      ∀ t, ‖u (t + 1) - u t‖ ≤ c⁻¹ * ‖κ t • (u t - u (t + 1))‖ := by
    intro t
    have hκ_ge : c ≤ κ t := min_one_le_abalKappa (hη_mem t).1 (hω t)
    have hκ_pos : 0 < κ t := lt_of_lt_of_le hc_pos hκ_ge
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos, norm_sub_rev (u t) (u (t + 1))]
    calc
      ‖u (t + 1) - u t‖ = c⁻¹ * (c * ‖u (t + 1) - u t‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * (κ t * ‖u (t + 1) - u t‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hκ_ge (norm_nonneg _)) (inv_nonneg.mpr hc_pos.le)
  have h_u_diff_zero : Tendsto (fun t ↦ u (t + 1) - u t) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) h_u_diff_norm ?_
    simpa using h_κ_u_diff_zero.norm.const_mul c⁻¹
  have h_res_zero :
      Tendsto (fun t ↦ abalResidual D b (κ t) (u t) (u (t + 1))) atTop (𝓝 0) := by
    have h_rhs_zero := hτ_succ.smul (tendsto_matVec_zero (balNormalMat D θ) h_lam_diff_zero)
    rw [smul_zero] at h_rhs_zero
    refine h_rhs_zero.congr (fun t ↦ ?_)
    have hτ_succ_ne : τ (t + 1) ≠ 0 :=
      (lt_of_lt_of_le hτMin_pos (hτ_bounds (t + 1)).1).ne'
    exact (abalLamNext_eq_iff D b hθ.ne' hτ_succ_ne (κ t) (u t) (u (t + 1))
      (lam t) (lam (t + 1))).mp (hTraj t).2.2
  have h_extrap_zero :
      Tendsto (fun t ↦ (1 + κ t) • matVec D (u (t + 1) - u t)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    have h_mat_diff_zero := (tendsto_matVec_zero D h_u_diff_zero).norm
    rw [norm_zero] at h_mat_diff_zero
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun t ↦ (1 + max 1 ηHigh) * ‖matVec D (u (t + 1) - u t)‖) (fun t ↦ ?_) ?_
    · have hκ_pos : 0 < κ t := abalKappa_pos hLow (hη_mem t).1 (hω t)
      have hκ_le : κ t ≤ max 1 ηHigh := abalKappa_le_max_one (hη_mem t).2 (hω t)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · simpa using h_mat_diff_zero.const_mul (1 + max 1 ηHigh)
  have h_Du_tendsto : Tendsto (fun t ↦ matVec D (u t)) atTop (𝓝 b) := by
    have h_sub_zero : Tendsto (fun t ↦ matVec D (u t) - b) atTop (𝓝 0) := by
      have h1 := h_res_zero.sub h_extrap_zero; rw [sub_zero] at h1
      refine h1.congr (fun t ↦ ?_)
      rw [abalResidual_def]
      have h_vec :
          (u (t + 1) + κ t • (u (t + 1) - u t)) - (1 + κ t) • (u (t + 1) - u t) = u t := by
        rw [add_smul, one_smul]; abel
      rw [← matVec_smul, sub_right_comm, ← matVec_sub, h_vec]
    have h2 := h_sub_zero.add (tendsto_const_nhds (x := b)); rw [zero_add] at h2
    exact h2.congr (fun t ↦ sub_add_cancel _ _)
  set R_lam := ‖lamStar‖ + (θ * τMin)⁻¹ * Real.sqrt M
  set R_u := ‖uStar‖ + Real.sqrt M + τMax * (‖matVecCLM Dᴴ‖ * ((θ * τMin)⁻¹ * Real.sqrt M))
  set R := max R_u R_lam
  have hR_nonneg : 0 ≤ R := le_trans (by positivity) (le_max_right _ _)
  have h_bounds : ∀ t, ‖u t‖ ≤ R ∧ ‖lam t‖ ≤ R := fun t ↦ by
    have hVt := hV_le_M t
    have h_lam_sub : ‖lam t - lamStar‖ ≤ (θ * τMin)⁻¹ * Real.sqrt M :=
      norm_le_inv_mul_sqrt_of_sq_le hθτMin_pos
        (mul_le_mul_of_nonneg_left (hτ_bounds t).1 hθ.le) (norm_nonneg _)
        (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hVt)
    have h_lam_le : ‖lam t‖ ≤ R_lam := by
      have h1 : ‖lam t‖ ≤ ‖lamStar‖ + ‖lam t - lamStar‖ := by
        simpa [add_sub_cancel] using norm_add_le lamStar (lam t - lamStar)
      dsimp [R_lam]; linarith
    have h_u_shadow :
        ‖(u t - uStar) - τ t • matAdjVec D (lam t - lamStar)‖ ≤ Real.sqrt M :=
      Real.le_sqrt_of_sq_le
        (le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hVt)
    have hτ_pos : 0 < τ t := lt_of_lt_of_le hτMin_pos (hτ_bounds t).1
    have h_tau_adj :
        ‖τ t • matAdjVec D (lam t - lamStar)‖ ≤
          τMax * (‖matVecCLM Dᴴ‖ * ((θ * τMin)⁻¹ * Real.sqrt M)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos]
      refine mul_le_mul (hτ_bounds t).2 ?_ (norm_nonneg _) (le_trans hτ_pos.le (hτ_bounds t).2)
      exact le_trans (norm_matAdjVec_le D _) (mul_le_mul_of_nonneg_left h_lam_sub (norm_nonneg _))
    have h_u_le : ‖u t‖ ≤ R_u := by
      have hu_decomp :
          u t = uStar + ((u t - uStar) - τ t • matAdjVec D (lam t - lamStar)) +
            τ t • matAdjVec D (lam t - lamStar) := by abel
      have h_tri₁ := norm_add_le (uStar + ((u t - uStar) - τ t • matAdjVec D (lam t - lamStar)))
        (τ t • matAdjVec D (lam t - lamStar))
      rw [← hu_decomp] at h_tri₁
      have h_tri₂ := norm_add_le uStar ((u t - uStar) - τ t • matAdjVec D (lam t - lamStar))
      dsimp [R_u]; linarith
    exact ⟨le_trans h_u_le (le_max_left _ _), le_trans h_lam_le (le_max_right _ _)⟩
  exact ⟨h_lam_diff_zero, h_u_diff_zero, h_Du_tendsto, ⟨R, hR_nonneg, h_bounds⟩⟩

/-! ### Section 4: Global Convergence Theorem for Algorithm 1 (Theorem 1) -/

private theorem ereal_le_of_lsc_of_tendsto
    {f : EuclideanSpace ℂ (Fin n) → EReal} (hf : LowerSemicontinuous f)
    {x : ℕ → EuclideanSpace ℂ (Fin n)} {xLim : EuclideanSpace ℂ (Fin n)}
    (hx : Tendsto x atTop (𝓝 xLim)) {c : ℕ → ℝ} {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hle : ∀ k, f (x k) ≤ (c k : EReal)) : f xLim ≤ (cLim : EReal) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr_gt, hr_lt⟩ : ∃ r : ℝ, cLim < r ∧ (r : EReal) < f xLim := by
    by_cases htop : f xLim = ⊤
    · exact ⟨cLim + 1, by linarith, by rw [htop]; exact EReal.coe_lt_top _⟩
    · have h_fx : ((f xLim).toReal : EReal) = f xLim :=
        EReal.coe_toReal htop (fun hb ↦ not_lt_bot (hb ▸ hnot))
      have hlt : cLim < (f xLim).toReal := EReal.coe_lt_coe_iff.mp (h_fx.symm ▸ hnot)
      have hr : (((cLim + (f xLim).toReal) / 2 : ℝ) : EReal) < ((f xLim).toReal : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by linarith)
      exact ⟨(cLim + (f xLim).toReal) / 2, by linarith, h_fx ▸ hr⟩
  obtain ⟨k, hk₁, hk₂⟩ :=
    ((hx.eventually (hf xLim (r : EReal) hr_lt)).and ((tendsto_order.mp hc).2 r hr_gt)).exists
  exact lt_irrefl _ (lt_trans hk₁ (lt_of_le_of_lt (hle k) (EReal.coe_lt_coe_iff.mpr hk₂)))

/-- Global convergence theorem for the proposed ABAL method (Theorem 1 in Section II-B):
let $f : \mathbb{C}^n \to \mathbb{R} \cup \{\pm\infty\}$ be lower semicontinuous with
$f(\mathbf{w}) \neq -\infty$ for all $\mathbf{w}$, and suppose problem (1) admits a KKT pair.
Let $\{\omega_t\} \subset (0, 1]$ satisfy $\sum_{t=0}^\infty \omega_t < +\infty$ (generalizing the
$\omega_0 = 1$ initialization convention in Theorem 1), and let $\tau_0 > 0$, $\theta > 0$, and
$0 < \underline{\eta} < \overline{\eta}$. Then for any trajectory
$(\tau_t, \mathbf{u}^t, \boldsymbol{\lambda}^t)$ generated by Algorithm 1, there exists a
KKT pair $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$ (in particular, $\mathbf{u}^*$ is an optimal
solution of problem (1)) such that $\mathbf{u}^t \to \mathbf{u}^*$ and
$\boldsymbol{\lambda}^t \to \boldsymbol{\lambda}^*$. -/
theorem thm_NDRS_conv {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {θ ηLow ηHigh : ℝ} {ω τ : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℂ (Fin n)} {lam : ℕ → EuclideanSpace ℂ (Fin m)}
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ w, f w ≠ ⊥)
    (hKKT_exists : ∃ uStar lamStar, IsKKTPair f D b uStar lamStar)
    (hτ0 : 0 < τ 0) (hθ : 0 < θ) (hLow : 0 < ηLow) (hLowHigh : ηLow < ηHigh)
    (hω : ∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : Summable ω)
    (hTraj : IsABALTrajectory f D b θ ηLow ηHigh ω τ u lam) :
    ∃ (uOpt : EuclideanSpace ℂ (Fin n)) (lamOpt : EuclideanSpace ℂ (Fin m)),
      IsKKTPair f D b uOpt lamOpt ∧
        IsLinearEqOptimal f D b uOpt ∧
        Tendsto u atTop (𝓝 uOpt) ∧
        Tendsto lam atTop (𝓝 lamOpt) := by
  rcases hKKT_exists with ⟨uStar, lamStar, hKKT⟩
  obtain ⟨τMin, τMax, τInf, hτMin_pos, hτMin_le_Inf, _, hτ_bounds, hτ_tendsto, _⟩ :=
    exists_tau_bounds_and_tendsto hTraj hτ0 hLow hLowHigh.le hω hω_sum
  have hτInf_pos : 0 < τInf := lt_of_lt_of_le hτMin_pos hτMin_le_Inf
  obtain ⟨_, h_u_diff_zero, h_Du_tendsto, ⟨R, _, h_bounds⟩⟩ :=
    abal_trajectory_asymptotic_regularity hTraj hKKT hτ0 hθ hLow hLowHigh.le hω hω_sum
  obtain ⟨⟨uOpt, lamOpt⟩, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall
      (0 : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) R).tendsto_subseq
      (x := fun t ↦ (u t, lam t)) fun t ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (h_bounds t).1 (h_bounds t).2
  rw [Prod.tendsto_iff] at hφ_tendsto
  have hu_sub : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 uOpt) := hφ_tendsto.1
  have hlam_sub : Tendsto (fun k ↦ lam (φ k)) atTop (𝓝 lamOpt) := hφ_tendsto.2
  have hφ_atTop : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have h_uOpt_feas : matVec D uOpt = b :=
    tendsto_nhds_unique (tendsto_matVec D hu_sub) (h_Du_tendsto.comp hφ_atTop)
  set uNextSub : ℕ → EuclideanSpace ℂ (Fin n) := fun k ↦ u (φ k + 1)
  have huNext_sub : Tendsto uNextSub atTop (𝓝 uOpt) := by
    have h1 := hu_sub.add (h_u_diff_zero.comp hφ_atTop); rw [add_zero] at h1
    exact h1.congr (fun k ↦ add_sub_cancel _ _)
  set gSub : ℕ → EuclideanSpace ℂ (Fin n) :=
    fun k ↦ ((τ (φ k))⁻¹ : ℝ) • ((u (φ k) - τ (φ k) • matAdjVec D (lam (φ k))) - u (φ k + 1))
  have hgSub_eq :
      ∀ k, gSub k =
        ((τ (φ k))⁻¹ : ℝ) • (u (φ k) - u (φ k + 1)) - matAdjVec D (lam (φ k)) := fun k ↦ by
    have hτ_ne : τ (φ k) ≠ 0 := (lt_of_lt_of_le hτMin_pos (hτ_bounds (φ k)).1).ne'
    dsimp [gSub]
    have h1 :
        (u (φ k) - τ (φ k) • matAdjVec D (lam (φ k))) - u (φ k + 1) =
          (u (φ k) - u (φ k + 1)) - τ (φ k) • matAdjVec D (lam (φ k)) := by abel
    rw [h1, smul_sub, smul_smul, inv_mul_cancel₀ hτ_ne, one_smul]
  have hgSub_tendsto : Tendsto gSub atTop (𝓝 (-matAdjVec D lamOpt)) := by
    have h_u_rev : Tendsto (fun k ↦ u (φ k) - u (φ k + 1)) atTop (𝓝 0) := by
      have h1 := (h_u_diff_zero.comp hφ_atTop).neg; rw [neg_zero] at h1
      exact h1.congr (fun k ↦ neg_sub _ _)
    have h_first : Tendsto (fun k ↦ ((τ (φ k))⁻¹ : ℝ) • (u (φ k) - u (φ k + 1))) atTop (𝓝 0) := by
      simpa using ((hτ_tendsto.comp hφ_atTop).inv₀ hτInf_pos.ne').smul h_u_rev
    have h_sub := h_first.sub (tendsto_matAdjVec D hlam_sub); rw [zero_sub] at h_sub
    exact h_sub.congr (fun k ↦ (hgSub_eq k).symm)
  have h_subdiff_k : ∀ k, gSub k ∈ Optimization.erealSubdifferential f (uNextSub k) :=
    fun k ↦ (hTraj (φ k)).1
  have h_ineq_finite :
      ∀ w, f w ≠ ⊤ →
        f uOpt ≤ (((f w).toReal - ⟪-matAdjVec D lamOpt, w - uOpt⟫_ℝ : ℝ) : EReal) := by
    intro w hw_top
    have h_fw : ((f w).toReal : EReal) = f w := EReal.coe_toReal hw_top (hf_bot w)
    have h_le_k :
        ∀ k, f (uNextSub k) ≤
          (((f w).toReal - ⟪gSub k, w - uNextSub k⟫_ℝ : ℝ) : EReal) := fun k ↦ by
      rcases Optimization.mem_erealSubdifferential_iff.mp (h_subdiff_k k) with
        ⟨hbot_k, htop_k, hle_k⟩
      have h_fk : ((f (uNextSub k)).toReal : EReal) = f (uNextSub k) :=
        EReal.coe_toReal htop_k hbot_k
      have hk := hle_k w
      rw [← h_fk, ← h_fw, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
      rw [← h_fk, EReal.coe_le_coe_iff]; linarith
    exact ereal_le_of_lsc_of_tendsto hf_lsc huNext_sub
      (tendsto_const_nhds.sub (Tendsto.inner hgSub_tendsto (tendsto_const_nhds.sub huNext_sub)))
      h_le_k
  have huOpt_ne_top : f uOpt ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (h_ineq_finite uStar (Optimization.mem_erealSubdifferential_iff.mp hKKT.2).2.1)
  have huOpt_ne_bot : f uOpt ≠ ⊥ := hf_bot uOpt
  have h_uOpt_subdiff : (-matAdjVec D lamOpt) ∈ Optimization.erealSubdifferential f uOpt := by
    rw [Optimization.mem_erealSubdifferential_iff]
    refine ⟨huOpt_ne_bot, huOpt_ne_top, fun w ↦ ?_⟩
    rcases eq_or_ne (f w) ⊤ with hw_top | hw_top
    · rw [hw_top]; exact le_top
    · have h_fu : ((f uOpt).toReal : EReal) = f uOpt :=
        EReal.coe_toReal huOpt_ne_top huOpt_ne_bot
      have h_fw : ((f w).toReal : EReal) = f w := EReal.coe_toReal hw_top (hf_bot w)
      have hle_real :
          (f uOpt).toReal ≤ (f w).toReal - ⟪-matAdjVec D lamOpt, w - uOpt⟫_ℝ :=
        EReal.coe_le_coe_iff.mp (h_fu.symm ▸ h_ineq_finite w hw_top)
      rw [← h_fu, ← h_fw, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  have hKKT_Opt : IsKKTPair f D b uOpt lamOpt := ⟨h_uOpt_feas, h_uOpt_subdiff⟩
  obtain ⟨_, _, ⟨l, _, hVOpt_tendsto⟩⟩ :=
    abalLyapunov_trajectory_convergence hTraj hKKT_Opt hτ0 hθ hLow hLowHigh.le hω hω_sum
  set VOpt : ℕ → ℝ := fun t ↦ abalLyapunov D θ (τ t) (u t) (lam t) uOpt lamOpt
  have hVOpt_sub_zero : Tendsto (fun k ↦ VOpt (φ k)) atTop (𝓝 0) := by
    have hτ_sub : Tendsto (fun k ↦ τ (φ k)) atTop (𝓝 τInf) := hτ_tendsto.comp hφ_atTop
    have hlam_diff := tendsto_sub_const_zero hlam_sub
    have h_first :
        Tendsto (fun k ↦ ‖(u (φ k) - uOpt) - τ (φ k) • matAdjVec D (lam (φ k) - lamOpt)‖ ^ 2)
          atTop (𝓝 0) := by
      have h_smul := hτ_sub.smul (tendsto_matAdjVec_zero D hlam_diff); rw [smul_zero] at h_smul
      have h_sub := (tendsto_sub_const_zero hu_sub).sub h_smul; rw [sub_zero] at h_sub
      simpa using h_sub.norm.pow 2
    have h_second :
        Tendsto (fun k ↦ (θ * τ (φ k)) ^ 2 * ‖lam (φ k) - lamOpt‖ ^ 2) atTop (𝓝 0) := by
      have h3 := ((hτ_sub.const_mul θ).pow 2).mul (by simpa using hlam_diff.norm.pow 2)
      rwa [mul_zero] at h3
    have h_add := h_first.add h_second; rwa [add_zero] at h_add
  rw [tendsto_nhds_unique (hVOpt_tendsto.comp hφ_atTop) hVOpt_sub_zero] at hVOpt_tendsto
  have h_sqrt_VOpt_zero : Tendsto (fun t ↦ Real.sqrt (VOpt t)) atTop (𝓝 0) :=
    tendsto_sqrt_zero hVOpt_tendsto
  have hθτMin_pos : 0 < θ * τMin := mul_pos hθ hτMin_pos
  have h_lam_tendsto : Tendsto lam atTop (𝓝 lamOpt) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun t ↦ (θ * τMin)⁻¹ * Real.sqrt (VOpt t))
      (fun t ↦ norm_le_inv_mul_sqrt_of_sq_le hθτMin_pos
        (mul_le_mul_of_nonneg_left (hτ_bounds t).1 hθ.le) (norm_nonneg _)
        (le_add_of_nonneg_left (sq_nonneg _)))
      (by simpa using h_sqrt_VOpt_zero.const_mul (θ * τMin)⁻¹)
  have h_shadow_zero :
      Tendsto (fun t ↦ (u t - uOpt) - τ t • matAdjVec D (lam t - lamOpt)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ Real.le_sqrt_of_sq_le
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))) h_sqrt_VOpt_zero
  have h_adj_lam_zero :
      Tendsto (fun t ↦ τ t • matAdjVec D (lam t - lamOpt)) atTop (𝓝 0) := by
    simpa using hτ_tendsto.smul (tendsto_matAdjVec_zero D (tendsto_sub_const_zero h_lam_tendsto))
  have h_u_tendsto : Tendsto u atTop (𝓝 uOpt) := by
    have h1 := h_shadow_zero.add h_adj_lam_zero; rw [add_zero] at h1
    have h2 : Tendsto (fun t ↦ u t - uOpt) atTop (𝓝 0) := h1.congr (fun t ↦ sub_add_cancel _ _)
    have h3 := h2.add (tendsto_const_nhds (x := uOpt)); rw [zero_add] at h3
    exact h3.congr (fun t ↦ sub_add_cancel _ _)
  exact ⟨uOpt, lamOpt, hKKT_Opt, hKKT_Opt.isLinearEqOptimal, h_u_tendsto, h_lam_tendsto⟩

/-- Primal-only formulation of Theorem 1: under the hypotheses of
Theorem 1, the primal sequence $\{\mathbf{u}^t\}$ generated by Algorithm 1 converges to an
optimal solution $\mathbf{u}^*$ of problem (1). -/
theorem thm_NDRS_conv_primal {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {θ ηLow ηHigh : ℝ} {ω τ : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℂ (Fin n)} {lam : ℕ → EuclideanSpace ℂ (Fin m)}
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ w, f w ≠ ⊥)
    (hKKT_exists : ∃ uStar lamStar, IsKKTPair f D b uStar lamStar)
    (hτ0 : 0 < τ 0) (hθ : 0 < θ) (hLow : 0 < ηLow) (hLowHigh : ηLow < ηHigh)
    (hω : ∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : Summable ω)
    (hTraj : IsABALTrajectory f D b θ ηLow ηHigh ω τ u lam) :
    ∃ uOpt : EuclideanSpace ℂ (Fin n),
      IsLinearEqOptimal f D b uOpt ∧ Tendsto u atTop (𝓝 uOpt) := by
  obtain ⟨uOpt, _, _, hOpt, hu, _⟩ :=
    thm_NDRS_conv hf_lsc hf_bot hKKT_exists hτ0 hθ hLow hLowHigh hω hω_sum hTraj
  exact ⟨uOpt, hOpt, hu⟩

/-- End-to-end global convergence from arbitrary initial data for Theorem 1:
for any proper closed convex objective $f$ admitting a KKT pair and any initial iterate
$(\tau_0, \mathbf{u}^0, \boldsymbol{\lambda}^0)$ with $\tau_0 > 0$, Algorithm 1 generates a
unique trajectory $(\tau_t, \mathbf{u}^t, \boldsymbol{\lambda}^t)$, and $(\mathbf{u}^t,
\boldsymbol{\lambda}^t)$ converges to a KKT optimal pair of problem (1). -/
theorem thm_NDRS_conv_from_init {f : EuclideanSpace ℂ (Fin n) → EReal}
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℂ (Fin n) × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    (hKKT_exists : ∃ uStar lamStar, IsKKTPair f D b uStar lamStar)
    {θ ηLow ηHigh : ℝ} {ω : ℕ → ℝ}
    (hθ : 0 < θ) (hLow : 0 < ηLow) (hLowHigh : ηLow < ηHigh)
    (hω : ∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : Summable ω)
    {τ0 : ℝ} (hτ0 : 0 < τ0)
    (u0 : EuclideanSpace ℂ (Fin n)) (lam0 : EuclideanSpace ℂ (Fin m)) :
    ∃! traj : ℕ → ℝ × EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m),
      traj 0 = (τ0, u0, lam0) ∧
        IsABALTrajectory f D b θ ηLow ηHigh ω
          (fun t ↦ (traj t).1) (fun t ↦ (traj t).2.1) (fun t ↦ (traj t).2.2) ∧
        ∃ (uOpt : EuclideanSpace ℂ (Fin n)) (lamOpt : EuclideanSpace ℂ (Fin m)),
          IsKKTPair f D b uOpt lamOpt ∧
            IsLinearEqOptimal f D b uOpt ∧
            Tendsto (fun t ↦ (traj t).2.1) atTop (𝓝 uOpt) ∧
            Tendsto (fun t ↦ (traj t).2.2) atTop (𝓝 lamOpt) := by
  obtain ⟨traj, ⟨h0, hTraj⟩, huniq⟩ :=
    existsUnique_abalTrajectory hf_prop hf_conv hf_lsc D b hLow hω hτ0 u0 lam0
  have hconv := thm_NDRS_conv hf_lsc hf_prop.ne_bot hKKT_exists
    (by simpa [h0] using hτ0) hθ hLow hLowHigh hω hω_sum hTraj
  exact ⟨traj, ⟨h0, hTraj, hconv⟩, fun traj' ⟨h0', hTraj', _⟩ ↦ huniq traj' ⟨h0', hTraj'⟩⟩

private theorem mem_erealSubdiff_half_norm_sq {k : ℕ} (u : EuclideanSpace ℂ (Fin k)) :
    u ∈ Optimization.erealSubdifferential (fun w ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal)) u := by
  rw [Optimization.mem_erealSubdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun w ↦ ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsq := norm_sub_sq_real w u
  have hinner : ⟪u, w - u⟫_ℝ = ⟪w, u⟫_ℝ - ‖u‖ ^ 2 := by
    rw [inner_sub_right, real_inner_comm u w, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖w - u‖]

private theorem eq_of_mem_erealSubdiff_half_norm_sq {k : ℕ} {u g : EuclideanSpace ℂ (Fin k)}
    (hg : g ∈ Optimization.erealSubdifferential (fun w ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal)) u) :
    g = u := by
  have hle := (Optimization.mem_erealSubdifferential_iff.mp hg).2.2 g
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hsq := norm_sub_sq_real g u
  have hinner : ⟪g, g - u⟫_ℝ = ‖g‖ ^ 2 - ⟪g, u⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))

/-- Concrete non-degenerate, non-stationary witness for Algorithm 1 and Theorem 1
(`thm_NDRS_conv` / `thm_NDRS_conv_from_init`) on `EuclideanSpace ℂ (Fin 2)` with quadratic
objective $f(\mathbf{w}) = \frac{1}{2}\|\mathbf{w}\|^2$, linear constraint
$\mathbf{D} = [1, 1]$, $\mathbf{b} = [2]$, $\theta = 1$, $\underline{\eta} = 1/2$,
$\overline{\eta} = 2$, $\omega_t = (1/2)^t$, and initial point
$(\tau_0, \mathbf{u}^0, \boldsymbol{\lambda}^0) = (1, (2, 0), 0)$, exhibiting a genuinely
moving trajectory ($\mathbf{u}^0 \neq \mathbf{u}^1$, $\mathbf{u}^0 \neq \mathbf{u}^*$)
converging to the unique nonzero KKT optimal pair
$(\mathbf{u}^*, \boldsymbol{\lambda}^*) = ((1, 1), (-1))$. -/
theorem abal_convergence_witness :
    ∃ (f : EuclideanSpace ℂ (Fin 2) → EReal)
      (D : Matrix (Fin 1) (Fin 2) ℂ) (b : EuclideanSpace ℂ (Fin 1))
      (θ ηLow ηHigh : ℝ) (ω τ : ℕ → ℝ)
      (u : ℕ → EuclideanSpace ℂ (Fin 2)) (lam : ℕ → EuclideanSpace ℂ (Fin 1)),
      TauCeti.IsProper f ∧
        Convex ℝ {p : EuclideanSpace ℂ (Fin 2) × ℝ | f p.1 ≤ p.2} ∧
        LowerSemicontinuous f ∧
        (∀ w, f w ≠ ⊥) ∧
        (∃ uStar lamStar, IsKKTPair f D b uStar lamStar) ∧
        0 < τ 0 ∧ 0 < θ ∧ 0 < ηLow ∧ ηLow < ηHigh ∧
        (∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1) ∧ ω 0 = 1 ∧ Summable ω ∧
        IsABALTrajectory f D b θ ηLow ηHigh ω τ u lam ∧
        ∃ (uOpt : EuclideanSpace ℂ (Fin 2)) (lamOpt : EuclideanSpace ℂ (Fin 1)),
          IsKKTPair f D b uOpt lamOpt ∧
            IsLinearEqOptimal f D b uOpt ∧
            Tendsto u atTop (𝓝 uOpt) ∧
            Tendsto lam atTop (𝓝 lamOpt) ∧
            u 0 ≠ u 1 ∧ u 0 ≠ uOpt ∧ uOpt ≠ 0 ∧ lamOpt ≠ 0 := by
  let f : EuclideanSpace ℂ (Fin 2) → EReal := fun w ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal)
  let D : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  let b : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℂ))
  let θ : ℝ := 1; let ηLow : ℝ := 1 / 2; let ηHigh : ℝ := 2
  let ω : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) ^ t
  let u0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 0)
  let lam0 : EuclideanSpace ℂ (Fin 1) := 0
  let uStar : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let lamStar : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℂ))
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_half_norm_sq
  have hf_conv : Convex ℝ {p : EuclideanSpace ℂ (Fin 2) × ℝ | f p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_half_norm_sq
  have hf_lsc : LowerSemicontinuous f := TauCeti.lowerSemicontinuous_half_norm_sq
  have hDuStar : matVec D uStar = b := by
    ext i; fin_cases i; simp [matVec_apply, Matrix.mulVec, dotProduct, D, uStar, b]
  have hAdjLamStar : -matAdjVec D lamStar = uStar := by
    ext j; fin_cases j <;> simp [matAdjVec_apply, Matrix.mulVec, dotProduct, D, lamStar, uStar]
  have hKKTStar : IsKKTPair f D b uStar lamStar :=
    ⟨hDuStar, hAdjLamStar.symm ▸ mem_erealSubdiff_half_norm_sq uStar⟩
  have hω_mem : ∀ t, ω t ∈ Set.Ioc (0 : ℝ) 1 := fun t ↦
    ⟨pow_pos (by norm_num) t, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hω_sum : Summable ω := summable_geometric_two
  obtain ⟨traj, ⟨h0, hTraj, uOpt, lamOpt, hKKT_Opt, hOpt, hu_tend, hlam_tend⟩, _⟩ :=
    thm_NDRS_conv_from_init (θ := θ) (ηLow := ηLow) (ηHigh := ηHigh)
      hf_prop hf_conv hf_lsc ⟨uStar, lamStar, hKKTStar⟩
      zero_lt_one (by norm_num) (by norm_num) hω_mem hω_sum zero_lt_one u0 lam0
  let τ : ℕ → ℝ := fun t ↦ (traj t).1
  let u : ℕ → EuclideanSpace ℂ (Fin 2) := fun t ↦ (traj t).2.1
  let lam : ℕ → EuclideanSpace ℂ (Fin 1) := fun t ↦ (traj t).2.2
  have hτ0_eq : τ 0 = 1 := congr_arg Prod.fst h0
  have hu0_eq : u 0 = u0 := congr_arg (fun s ↦ s.2.1) h0
  have hlam0_eq : lam 0 = 0 := congr_arg (fun s ↦ s.2.2) h0
  have hu1_eq : u 1 = (1 / 2 : ℝ) • u0 := by
    have hstep0 : IsProxPoint f 1 u0 (u 1) := by
      simpa [τ, u, lam, hτ0_eq, hu0_eq, hlam0_eq, matAdjVec_zero] using (hTraj 0).1
    have hprox_half : IsProxPoint f 1 u0 ((1 / 2 : ℝ) • u0) := by
      rw [isProxPoint_def]
      have hvec : ((1 : ℝ)⁻¹ : ℝ) • (u0 - (1 / 2 : ℝ) • u0) = (1 / 2 : ℝ) • u0 := by
        rw [inv_one, one_smul]; module
      rw [hvec]; exact mem_erealSubdiff_half_norm_sq _
    exact eq_of_isProxPoint hstep0 hprox_half zero_lt_one
  have huOpt_eq : uOpt = uStar := by
    have hnorm_le : ‖uOpt‖ ^ 2 ≤ ‖uStar‖ ^ 2 := by
      have h1 : ‖uOpt‖ ^ 2 / 2 ≤ ‖uStar‖ ^ 2 / 2 :=
        EReal.coe_le_coe_iff.mp (hOpt.le_of_feasible hDuStar)
      linarith
    have hinner_diff : ⟪uStar, uOpt - uStar⟫_ℝ = 0 := by
      have h1 : ⟪-matAdjVec D lamStar, uOpt - uStar⟫_ℝ = 0 := by
        rw [inner_neg_left, ← inner_matVec_real_right, matVec_sub,
          hKKT_Opt.feasible, hDuStar, sub_self, inner_zero_right, neg_zero]
      rwa [hAdjLamStar] at h1
    have hinner_eq : ⟪uOpt, uStar⟫_ℝ = ‖uStar‖ ^ 2 := by
      rw [real_inner_comm]
      have hsub : ⟪uStar, uOpt⟫_ℝ - ‖uStar‖ ^ 2 = 0 := by
        simpa [inner_sub_right, real_inner_self_eq_norm_sq] using hinner_diff
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [norm_sub_sq_real uOpt uStar]) (sq_nonneg _))))
  have hu0_ne_u1 : u 0 ≠ u 1 := fun h ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    simp [hu0_eq, hu1_eq, u0] at hc
  have hu0_ne_uOpt : u 0 ≠ uOpt := fun h ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    simp [hu0_eq, huOpt_eq, u0, uStar] at hc
  have huOpt_ne_zero : uOpt ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    simp [huOpt_eq, uStar] at hc
  have hlamOpt_ne_zero : lamOpt ≠ 0 := fun h ↦ by
    have hsub := eq_of_mem_erealSubdiff_half_norm_sq hKKT_Opt.subdiff
    rw [h, matAdjVec_zero, neg_zero] at hsub; exact huOpt_ne_zero hsub.symm
  exact ⟨f, D, b, θ, ηLow, ηHigh, ω, τ, u, lam,
    hf_prop, hf_conv, hf_lsc, hf_prop.ne_bot, ⟨uStar, lamStar, hKKTStar⟩,
    hτ0_eq ▸ zero_lt_one, zero_lt_one, by norm_num, by norm_num, hω_mem, pow_zero _, hω_sum,
    hTraj, uOpt, lamOpt, hKKT_Opt, hOpt, hu_tend, hlam_tend,
    hu0_ne_u1, hu0_ne_uOpt, huOpt_ne_zero, hlamOpt_ne_zero⟩

end Papers.arxiv_2410_15358
