module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Xu, Bo Jiang, Ya-Feng Liu, Anthony
   Man-Cho So, "A Riemannian Alternating Descent Ascent Algorithmic Framework for
   Nonconvex-Linear Minimax Problems on Riemannian Manifolds", arXiv:2409.19588,
   https://arxiv.org/abs/2409.19588, DOI: https://doi.org/10.1287/moor.2025.1055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import Papers.arxiv_2409_19588.Complexity
public import Papers.arxiv_2409_19588.Descent

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Algorithm 2 (RADA-PGD): Descent Analysis and Iteration Complexity

This module formalizes **Algorithm 2 (RADA-PGD)**, **Lemma 4**, **Proposition 1**, and the
RADA-PGD case of **Theorem 4** from Xu, Jiang, Liu, and So (`arXiv:2409.19588`,
`RADA-arxiv-2026-version.tex`, *Mathematics of Operations Research*, 2026) under standard Lean
axioms.

## Main declarations

* `MinimaxProblem.continuous_Phi`, `MinimaxProblem.upsilonPGDMax`,
  `MinimaxProblem.upsilonPGDMax_def`, `MinimaxProblem.upsilonPGDMax_nonneg`: continuity of the
  minimax value function $\Phi$ and the uniform level-set offset $\Upsilon_{\max}$ over
  $\varepsilon \in (0, 1]$.
* `RADAPGDSequence`, `RADAPGDSequence.phiK`, `RADAPGDSequence.yHalf`,
  `RADAPGDSequence.upsilonPGD`, `RADAPGDSequence.omega`, and feasibility/summability lemmas:
  1-indexed RADA-PGD sequences with inner projected gradient stepsize $\zeta_{k,t} = \ell_k^{-1}$
  and $1 \le T_k \le \overline{T}$, level-set offset $\Upsilon$, and sublevel set $\Omega_{x_1}$.
* `RADAPGDSequence.lemma_pgd_1`: single-step sufficient decrease for an inner projected gradient
  update from $x_{k,t} \in \Omega_{x_1}$ under compact sublevel-set and local retraction
  assumptions.
* `proposition_rada_pgd_of_retraction_bounds`, `proposition_rada_pgd`: inductive level-set
  invariance $x_k \in \Omega_{x_1}$ and outer-iteration sufficient decrease along the full
  RADA-PGD sequence.
* `RADAPGDSequence.toRADASequenceOfBounds`, `RADAPGDSequence.toRADASequence`,
  `theorem_complexity_rada_pgd`, `theorem_complexity_rada_pgd_bigO`: embedding any RADA-PGD
  sequence into `RADASequence` with $c_\lambda = (2 \bar{L})^{-1}$, $c' = \varrho / 2$, and
  $\nu_k \equiv 0$, yielding explicit and $\mathcal{O}(\varepsilon^{-3})$ iteration complexity for
  finding a simultaneous $\varepsilon$-RGS and $\varepsilon$-ROS point.

## Source correspondence

All references below refer to the compiled source
`RADA-arxiv-2026-version.tex` (`arXiv:2409.19588`, *Mathematics of
Operations Research*, 2026):

* **Algorithm 2** (`\label{Algorithm ProjGrad}`, Section 4, lines 755–768): RADA-PGD inner and
  outer updates (`RADAPGDSequence`).
* **Lemma 4** (`\label{lemma PGD 1}`, lines 920–927): single-step sufficient decrease of the
  inner projected gradient update (`RADAPGDSequence.lemma_pgd_1`).
* **Proposition 1** (`\label{lemma RADA-PGD}`, eq. `(52)`, lines 966–971): inductive level-set
  invariance $x_k \in \Omega_{x_1}$ and outer-iteration sufficient decrease
  (`proposition_rada_pgd`).
* **Theorem 4** (Section 4.1, lines 1113–1120, RADA-PGD case): reduction to **Algorithm 1**
  (`\label{Algorithmframework}`, eq. `(13)`) via `RADAPGDSequence.toRADASequence` and application
  of **Theorems 2–3** (`theorem_complexity_rada_pgd`, `theorem_complexity_rada_pgd_bigO`).

## Formalization Notes

None for Algorithm 2, Lemma 4, or Proposition 1 themselves. The explicit complexity bound
`theorem_complexity_rada_pgd` inherits the `max (S'.KBound ε) 1` boundary refinement from
`Complexity.lean` (documented as Erratum 1 in `README.md#formalization-notes`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_19588

/-! ### Value-Function Continuity and Uniform Level-Set Offset -/

namespace MinimaxProblem

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  (P : MinimaxProblem E₁ E₂)

/-- Continuity of the minimax value function $\Phi(x) = f(x) + h^*(\mathcal{A}(x))$ on
$\mathcal{E}_1$. -/
theorem continuous_Phi : Continuous P.Phi := by
  rw [show P.Phi = fun x ↦ P.f x + (P.hConj (P.A x)).toReal from funext P.Phi_eq_f_add_hConj]
  have hlip : LipschitzWith P.domRadius.toNNReal (fun z : E₂ ↦ (P.hConj z).toReal) :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [Real.coe_toNNReal _ P.domRadius_nonneg, Real.dist_eq, dist_eq_norm]
      exact P.abs_hConj_toReal_sub_le z₁ z₂
  exact P.contDiff_f.continuous.add (hlip.continuous.comp P.contDiff_A.continuous)

/-- Uniform upper bound $\Upsilon_{\max} := \frac{R}{4} + 2 \beta_1 R^2 \sum_{k=1}^{\infty}
k^{-\rho}$ on the RADA-PGD level-set offset $\Upsilon$ over $\varepsilon \in (0, 1]$ with
$\lambda = \varepsilon / (2 R)$. -/
def upsilonPGDMax (beta1 rho : ℝ) : ℝ :=
  P.domRadius / 4 + 2 * beta1 * P.domRadius ^ 2 * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ rho)⁻¹

/-- Definitional unfolding of `upsilonPGDMax`. -/
theorem upsilonPGDMax_def (beta1 rho : ℝ) :
    P.upsilonPGDMax beta1 rho =
      P.domRadius / 4 +
        2 * beta1 * P.domRadius ^ 2 * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ rho)⁻¹ := rfl

/-- Nonnegativity of `P.upsilonPGDMax beta1 rho` whenever `0 ≤ beta1`. -/
theorem upsilonPGDMax_nonneg {beta1 : ℝ} (hbeta1 : 0 ≤ beta1) (rho : ℝ) :
    0 ≤ P.upsilonPGDMax beta1 rho := by
  rw [upsilonPGDMax_def]
  have hR := P.domRadius_nonneg
  have hsum : 0 ≤ ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ rho)⁻¹ :=
    tsum_nonneg fun k ↦ inv_nonneg.mpr (Real.rpow_nonneg (by positivity) rho)
  positivity

end MinimaxProblem

/-! ### Algorithm 2: RADA-PGD Sequence Structure and Basic Properties -/

/-- A 1-indexed sequence generated by the RADA-PGD method with inner projected gradient stepsize
$\zeta_{k,t} = \ell_k^{-1}$ and $1 \le T_k \le \overline{T}$ inner steps per outer iteration. -/
structure RADAPGDSequence {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (P : MinimaxProblem E₁ E₂) (hS : SmoothnessAssumptions P) where
  /-- Regularization parameter $\lambda > 0$. -/
  lam : ℝ
  /-- Initial proximal parameter $\beta_1 \ge 0$. -/
  beta1 : ℝ
  /-- Decay exponent $\rho > 1$. -/
  rho : ℝ
  /-- Uniform upper bound $\overline{T}$ on inner iteration counts. -/
  TBar : ℕ
  /-- Inner projected gradient step counts $\{T_k\}_{k \ge 1}$. -/
  T : ℕ → ℕ
  /-- Outer primal iterate sequence $\{x_k\}_{k \ge 1}$. -/
  x : ℕ → E₁
  /-- Inner primal iterates $\{x_{k,t}\}_{1 \le t \le T_k + 1}$ at outer iteration $k \ge 1$. -/
  xInner : ℕ → ℕ → E₁
  /-- Dual iterate sequence $\{y_k\}_{k \ge 1}$. -/
  y : ℕ → E₂
  /-- Proximal parameter sequence $\{\beta_k\}_{k \ge 1}$. -/
  beta : ℕ → ℝ
  /-- Positivity of $\lambda$. -/
  lam_pos : 0 < lam
  /-- Nonnegativity of $\beta_1$. -/
  beta1_nonneg : 0 ≤ beta1
  /-- Decay exponent condition $\rho > 1$. -/
  one_lt_rho : 1 < rho
  /-- Inner step count bounds $1 \le T_k \le \overline{T}$ for all $k \ge 1$. -/
  T_bounds : ∀ k : ℕ, 1 ≤ k → 1 ≤ T k ∧ T k ≤ TBar
  /-- Initial primal iterate $x_1 \in \mathcal{M}$. -/
  x1_mem : x 1 ∈ P.M
  /-- Initial dual iterate $y_1 \in \mathrm{dom}\,h$. -/
  y1_mem : y 1 ∈ P.domH
  /-- Initial proximal parameter $\beta(1) = \beta_1$. -/
  beta_one : beta 1 = beta1
  /-- Positivity of the initial Euclidean smoothness constant $\ell_1 > 0$, ensuring well-defined
  stepsizes $\zeta_{k,t} = \ell_k^{-1}$ for all $k \ge 1$. -/
  ellK_one_pos : 0 < P.ellK hS lam beta1
  /-- Inner loop initialization $x_{k,1} = x_k$ for all $k \ge 1$. -/
  xInner_one : ∀ k : ℕ, 1 ≤ k → xInner k 1 = x k
  /-- Projected gradient update
  $x_{k,t+1} \in \mathrm{proj}_{\mathcal{M}}(x_{k,t} - \ell_k^{-1} \nabla \Phi_k(x_{k,t}))$. -/
  xInner_step : ∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, 1 ≤ t → t ≤ T k →
    xInner k (t + 1) ∈ NormedSpace.metricProjSet P.M
      (xInner k t - (P.ellK hS lam (beta k))⁻¹ • gradient (P.PhiK lam (beta k) (y k)) (xInner k t))
  /-- Outer primal update $x_{k+1} = x_{k, T_k + 1}$ for all $k \ge 1$. -/
  x_succ : ∀ k : ℕ, 1 ≤ k → x (k + 1) = xInner k (T k + 1)
  /-- Dual proximal gradient ascent update for all $k \ge 1$. -/
  y_step : ∀ k : ℕ, 1 ≤ k → y (k + 1) = P.yUpdate lam (beta k) (y k) (x (k + 1))
  /-- Nonnegativity of $\beta_{k+1}$ for all $k \ge 1$. -/
  beta_step_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ beta (k + 1)
  /-- Upper decay bound $\beta_{k+1} \le \beta_1 / (k + 1)^\rho$ for all $k \ge 1$. -/
  beta_step_le : ∀ k : ℕ, 1 ≤ k → beta (k + 1) ≤ beta1 / ((k + 1 : ℝ) ^ rho)

namespace RADAPGDSequence

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
  (S : RADAPGDSequence P hS)

/-- Shorthand for the $k$-th regularized value function $\Phi_k(x)$. -/
def phiK (k : ℕ) (x : E₁) : ℝ := P.PhiK S.lam (S.beta k) (S.y k) x

/-- Definitional unfolding of `RADAPGDSequence.phiK`. -/
theorem phiK_def (k : ℕ) (x : E₁) : S.phiK k x = P.PhiK S.lam (S.beta k) (S.y k) x := rfl

/-- The auxiliary dual iterate $y_{k+1/2} := \arg\max_y F_k(x_k, y)$. -/
def yHalf (k : ℕ) : E₂ := P.yUpdate S.lam (S.beta k) (S.y k) (S.x k)

/-- Definitional unfolding of `RADAPGDSequence.yHalf`. -/
theorem yHalf_def (k : ℕ) : S.yHalf k = P.yUpdate S.lam (S.beta k) (S.y k) (S.x k) := rfl

/-- The RADA-PGD level-set offset $\Upsilon := \frac{\lambda R^2}{2} + \sum_{k=1}^{\infty}
2 \beta_k R^2$ (corresponding to $\nu_k \equiv 0$). -/
def upsilonPGD : ℝ :=
  S.lam * P.domRadius ^ 2 / 2 + ∑' k : ℕ, 2 * S.beta (k + 1) * P.domRadius ^ 2

/-- Definitional unfolding of `RADAPGDSequence.upsilonPGD`. -/
theorem upsilonPGD_def :
    S.upsilonPGD =
      S.lam * P.domRadius ^ 2 / 2 + ∑' k : ℕ, 2 * S.beta (k + 1) * P.domRadius ^ 2 := rfl

/-- The primal sublevel set $\Omega_{x_1} := \{x \in \mathcal{M} \mid \Phi(x) \le
\Phi(x_1) + \Upsilon\}$ associated with `S`. -/
def omega : Set E₁ := P.levelSet (S.x 1) S.upsilonPGD

/-- Definitional unfolding of `RADAPGDSequence.omega`. -/
theorem omega_def : S.omega = P.levelSet (S.x 1) S.upsilonPGD := rfl

/-- Outer primal feasibility $x_k \in \mathcal{M}$ for all $k \ge 1$. -/
theorem mem_M {k : ℕ} (hk : 1 ≤ k) : S.x k ∈ P.M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => exact S.x1_mem
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [S.x_succ (m + 1) hm1]
    exact NormedSpace.metricProjSet_subset P.M _
      (S.xInner_step (m + 1) hm1 (S.T (m + 1)) (S.T_bounds (m + 1) hm1).1 le_rfl)

/-- Inner primal feasibility $x_{k,t} \in \mathcal{M}$ for all $k \ge 1$ and $1 \le t \le T_k + 1$.
-/
theorem xInner_mem_M {k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (ht2 : t ≤ S.T k + 1) :
    S.xInner k t ∈ P.M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  cases m with
  | zero => rw [S.xInner_one k hk]; exact S.mem_M hk
  | succ m =>
    exact NormedSpace.metricProjSet_subset P.M _
      (S.xInner_step k hk (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_of_succ_le_succ ht2))

/-- Nonnegativity $0 \le \beta_k$ for all $k \ge 1$. -/
theorem beta_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ S.beta k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => rw [S.beta_one]; exact S.beta1_nonneg
  | succ m => exact S.beta_step_nonneg (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

/-- Positivity $0 < \lambda + \beta_k$ for all $k \ge 1$. -/
theorem lam_add_beta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < S.lam + S.beta k :=
  add_pos_of_pos_of_nonneg S.lam_pos (S.beta_nonneg hk)

/-- Decay bound $\beta_k \le \beta_1 / k^\rho$ for all $k \ge 1$. -/
theorem beta_le {k : ℕ} (hk : 1 ≤ k) : S.beta k ≤ S.beta1 / (k : ℝ) ^ S.rho := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => simp [S.beta_one]
  | succ m =>
    simpa only [Nat.cast_add, Nat.cast_one] using
      S.beta_step_le (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

/-- Monotone bound $\beta_k \le \beta_1$ for all $k \ge 1$. -/
theorem beta_le_beta1 {k : ℕ} (hk : 1 ≤ k) : S.beta k ≤ S.beta1 :=
  (S.beta_le hk).trans (div_le_self S.beta1_nonneg
    (Real.one_le_rpow (by exact_mod_cast hk) (by linarith [S.one_lt_rho])))

/-- Dual feasibility $y_k \in \mathrm{dom}\,h$ for all $k \ge 1$. -/
theorem mem_domH {k : ℕ} (hk : 1 ≤ k) : S.y k ∈ P.domH := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => exact S.y1_mem
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [S.y_step (m + 1) hm1]
    exact P.yUpdate_mem_domH (S.lam_add_beta_pos hm1) _ _

/-- Auxiliary dual feasibility $y_{k+1/2} \in \mathrm{dom}\,h$ for all $k \ge 1$. -/
theorem yHalf_mem_domH {k : ℕ} (hk : 1 ≤ k) : S.yHalf k ∈ P.domH :=
  P.yUpdate_mem_domH (S.lam_add_beta_pos hk) (S.y k) (S.x k)

/-- Strict positivity of the Euclidean smoothness constant $\ell_k > 0$ for every $k \ge 1$,
deduced from $\ell_1 > 0$ and $\beta_k \le \beta_1$. -/
theorem ellK_pos {k : ℕ} (hk : 1 ≤ k) : 0 < P.ellK hS S.lam (S.beta k) := by
  refine S.ellK_one_pos.trans_le ?_
  rw [P.ellK_def, P.ellK_def]
  have hnum : 0 ≤ hS.rhoA * hS.LA0 := mul_nonneg (hS.rhoA_nonneg ⟨S.x 1, S.x1_mem⟩) hS.LA0_nonneg
  have hpos : 0 < S.lam + S.beta k := S.lam_add_beta_pos hk
  have hden : S.lam + S.beta k ≤ S.lam + S.beta1 := by linarith [S.beta_le_beta1 hk]
  gcongr

/-- Summability of $\{\beta_k\}_{k \ge 1}$. -/
theorem summable_beta : Summable (fun k : ℕ ↦ S.beta (k + 1)) := by
  have hp : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ S.rho)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr S.one_lt_rho).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun k ↦ S.beta_nonneg (Nat.succ_le_succ (Nat.zero_le k)))
    (fun k ↦ ?_) (hp.mul_left S.beta1)
  simpa only [div_eq_mul_inv] using S.beta_le (Nat.succ_le_succ (Nat.zero_le k))

/-- Summability of $\{2 \beta_k R^2\}_{k \ge 1}$. -/
theorem summable_upsilonPGDTerm :
    Summable (fun k : ℕ ↦ 2 * S.beta (k + 1) * P.domRadius ^ 2) := by
  simpa [mul_assoc] using (S.summable_beta.mul_left (2 : ℝ)).mul_right (P.domRadius ^ 2)

/-- Nonnegativity of `S.upsilonPGD`. -/
theorem upsilonPGD_nonneg : 0 ≤ S.upsilonPGD := by
  rw [upsilonPGD_def]
  have hsum : 0 ≤ ∑' k : ℕ, 2 * S.beta (k + 1) * P.domRadius ^ 2 :=
    tsum_nonneg fun k ↦ by
      have hb := S.beta_nonneg (Nat.succ_le_succ (Nat.zero_le k)); positivity
  have hlam : 0 ≤ S.lam * P.domRadius ^ 2 / 2 := by have := S.lam_pos.le; positivity
  linarith

/-- Any finite prefix sum $\frac{\lambda R^2}{2} + \sum_{k=1}^{N} 2 \beta_k R^2$ is at most
`S.upsilonPGD`. -/
theorem sum_upsilonPGDTerm_le_upsilonPGD (N : ℕ) :
    S.lam * P.domRadius ^ 2 / 2 +
      ∑ k ∈ Finset.range N, 2 * S.beta (k + 1) * P.domRadius ^ 2 ≤ S.upsilonPGD := by
  rw [upsilonPGD_def]
  gcongr
  exact S.summable_upsilonPGDTerm.sum_le_tsum (Finset.range N) fun k _ ↦ by
    have hb := S.beta_nonneg (Nat.succ_le_succ (Nat.zero_le k)); positivity

/-- Uniform upper bound `S.upsilonPGD ≤ P.upsilonPGDMax S.beta1 S.rho` whenever
$\lambda = \varepsilon / (2 R)$ with $\varepsilon \in (0, 1]$ and $R > 0$. -/
theorem upsilonPGD_le_upsilonPGDMax {ε : ℝ} (hε1 : ε ≤ 1) (hR : 0 < P.domRadius)
    (hlam : S.lam = ε / (2 * P.domRadius)) :
    S.upsilonPGD ≤ P.upsilonPGDMax S.beta1 S.rho := by
  rw [upsilonPGD_def, P.upsilonPGDMax_def]
  have hlam_term : S.lam * P.domRadius ^ 2 / 2 ≤ P.domRadius / 4 := by
    rw [hlam, show ε / (2 * P.domRadius) * P.domRadius ^ 2 / 2 = ε * P.domRadius / 4 by
      have := hR.ne'; field_simp; ring]
    nlinarith
  have hp : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ S.rho)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr S.one_lt_rho).comp_injective Nat.succ_injective
  have htsum : ∑' k : ℕ, 2 * S.beta (k + 1) * P.domRadius ^ 2 ≤
      2 * S.beta1 * P.domRadius ^ 2 * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ S.rho)⁻¹ := by
    rw [← tsum_mul_left]
    refine S.summable_upsilonPGDTerm.tsum_le_tsum (fun k ↦ ?_)
      (hp.mul_left (2 * S.beta1 * P.domRadius ^ 2))
    have hbk := S.beta_le (Nat.succ_le_succ (Nat.zero_le k))
    rw [div_eq_mul_inv] at hbk
    have hmul := mul_le_mul_of_nonneg_left hbk (show 0 ≤ 2 * P.domRadius ^ 2 by positivity)
    linarith
  linarith

/-- One-step value-function variation bound along a RADA-PGD sequence:
$\Phi_{k+1}(x_{k+1}) - \Phi_k(x_{k+1}) \le 2 \beta_k R^2$ for all $k \ge 1$. -/
theorem phiK_succ_sub_phiK_le {k : ℕ} (hk : 1 ≤ k) :
    S.phiK (k + 1) (S.x (k + 1)) - S.phiK k (S.x (k + 1)) ≤
      2 * S.beta k * P.domRadius ^ 2 := by
  have hk1 : 1 ≤ k + 1 := Nat.le_succ_of_le hk
  have hphi_next : S.phiK (k + 1) (S.x (k + 1)) =
      P.Fk S.lam (S.beta (k + 1)) (S.y (k + 1)) (S.x (k + 1)) (S.yHalf (k + 1)) := by
    rw [S.phiK_def, S.yHalf_def, P.PhiK_eq_Fk_yUpdate (S.lam_add_beta_pos hk1)]
  have hphi_curr : S.phiK k (S.x (k + 1)) =
      P.Fk S.lam (S.beta k) (S.y k) (S.x (k + 1)) (S.y (k + 1)) := by
    rw [S.phiK_def, S.y_step k hk, P.PhiK_eq_Fk_yUpdate (S.lam_add_beta_pos hk)]
  have hopt : P.Fk S.lam (S.beta k) (S.y k) (S.x (k + 1)) (S.yHalf (k + 1)) ≤
      P.Fk S.lam (S.beta k) (S.y k) (S.x (k + 1)) (S.y (k + 1)) := by
    rw [S.y_step k hk]
    exact P.Fk_le_Fk_yUpdate (S.lam_add_beta_pos hk) (S.y k) (S.x (k + 1))
      (S.yHalf_mem_domH hk1)
  have hdiff : P.Fk S.lam (S.beta (k + 1)) (S.y (k + 1)) (S.x (k + 1)) (S.yHalf (k + 1)) -
      P.Fk S.lam (S.beta k) (S.y k) (S.x (k + 1)) (S.yHalf (k + 1)) =
      (S.beta k / 2) * ‖S.yHalf (k + 1) - S.y k‖ ^ 2 -
        (S.beta (k + 1) / 2) * ‖S.yHalf (k + 1) - S.y (k + 1)‖ ^ 2 := by
    rw [P.Fk_def, P.Fk_def]; ring
  have hsq : ‖S.yHalf (k + 1) - S.y k‖ ^ 2 ≤ (2 * P.domRadius) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (P.norm_sub_le_two_mul_domRadius (S.yHalf_mem_domH hk1) (S.mem_domH hk)) 2
  have hb0 := S.beta_nonneg hk
  have hb1 := S.beta_nonneg hk1
  have h1 : (S.beta k / 2) * ‖S.yHalf (k + 1) - S.y k‖ ^ 2 ≤ 2 * S.beta k * P.domRadius ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ S.beta k / 2 by positivity)]
  have h2 : 0 ≤ (S.beta (k + 1) / 2) * ‖S.yHalf (k + 1) - S.y (k + 1)‖ ^ 2 := by positivity
  linarith

end RADAPGDSequence

/-! ### Lemma 4: Single-Step Descent of Projected Gradient Descent on $\Phi_k$ -/

section PGDAnalysis

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Single-step sufficient decrease of a Euclidean projected gradient update on $\Phi_k$ from a
point $x \in \Omega \subseteq \mathcal{M}$, given positive parameters $\lambda + \beta > 0$,
$\ell_k > 0$, $\varrho > 0$, and explicit first- and second-order retraction bounds
$(\alpha_1, \alpha_2) > 0$ on `Optimization.tangentBallBundle P.M Ω ϱ`:
$$\Phi_k(x_{\mathrm{next}}) - \Phi_k(x) \le
  -\min\left\{\frac{\|\mathrm{grad}\,\Phi_k(x)\|}{2 L_k(x)},\,\frac{\varrho}{2}\right\}
  \|\mathrm{grad}\,\Phi_k(x)\|.$$ -/
private theorem lemma_pgd_step_of_bounds (P : MinimaxProblem E₁ E₂) (hS : SmoothnessAssumptions P)
    {Ω : Set E₁} (hΩM : Ω ⊆ P.M) {lam beta ϱ α₁ α₂ : ℝ}
    (hpos : 0 < lam + beta) (hell : 0 < P.ellK hS lam beta)
    (hϱ : 0 < ϱ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {R : E₁ → E₁ → E₁}
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (yk : E₂) {x xNext : E₁} (hx : x ∈ Ω)
    (hxNext : xNext ∈ NormedSpace.metricProjSet P.M
      (x - (P.ellK hS lam beta)⁻¹ • gradient (P.PhiK lam beta yk) x)) :
    P.PhiK lam beta yk xNext - P.PhiK lam beta yk x ≤
      -min (‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ /
        (2 * P.LK hS α₁ α₂ lam beta x)) (ϱ / 2) *
        ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ := by
  have hxM : x ∈ P.M := hΩM hx
  set ell : ℝ := P.ellK hS lam beta
  set g : E₁ := gradient (P.PhiK lam beta yk) x
  set rg : E₁ := Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x
  set L : ℝ := P.LK hS α₁ α₂ lam beta x
  have hproj := (NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨x, hxM⟩).mp hxNext
  have hquad_opt : ∀ x' ∈ P.M, ⟪g, xNext - x⟫_ℝ + (ell / 2) * ‖xNext - x‖ ^ 2 ≤
      ⟪g, x' - x⟫_ℝ + (ell / 2) * ‖x' - x‖ ^ 2 := by
    intro x' hx'
    have hsq := pow_le_pow_left₀ dist_nonneg (hproj.2 x' hx') 2
    have hexp : ∀ z : E₁, dist (x - ell⁻¹ • g) z ^ 2 =
        ‖z - x‖ ^ 2 + 2 * ell⁻¹ * ⟪g, z - x⟫_ℝ + ‖ell⁻¹ • g‖ ^ 2 := fun z ↦ by
      rw [dist_comm, dist_eq_norm, show z - (x - ell⁻¹ • g) = (z - x) + ell⁻¹ • g by abel,
        norm_add_sq_real, real_inner_smul_right, real_inner_comm (z - x) g]; ring
    rw [hexp xNext, hexp x'] at hsq
    have hmul := mul_le_mul_of_nonneg_left (show ‖xNext - x‖ ^ 2 + 2 * ell⁻¹ * ⟪g, xNext - x⟫_ℝ ≤
      ‖x' - x‖ ^ 2 + 2 * ell⁻¹ * ⟪g, x' - x⟫_ℝ by linarith) (show 0 ≤ ell / 2 by positivity)
    have hcan : ∀ z : E₁, (ell / 2) * (‖z - x‖ ^ 2 + 2 * ell⁻¹ * ⟪g, z - x⟫_ℝ) =
        ⟪g, z - x⟫_ℝ + (ell / 2) * ‖z - x‖ ^ 2 := fun z ↦ by
      have := hell.ne'; field_simp; ring
    rwa [hcan xNext, hcan x'] at hmul
  have heuc := P.lemma_euclidean_descent_PhiK hS hpos yk hxM hproj.1
  rcases eq_or_lt_of_le (norm_nonneg rg) with hrg0 | hrg_pos
  · have hself := hquad_opt x hxM
    simp only [sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero] at hself
    rw [← hrg0, mul_zero]; linarith
  · have hL_pos : 0 < L := by
      rw [show L = P.LK hS α₁ α₂ lam beta x from rfl, P.LK_def]
      have hrhoA := hS.rhoA_nonneg ⟨x, hxM⟩
      have hRdom := P.domRadius_nonneg
      have h1 : 0 < ell * α₁ ^ 2 := mul_pos hell (sq_pos_of_pos hα₁)
      have h2 : 0 ≤ 2 * (‖gradient P.f x‖ + hS.rhoA * P.domRadius) * α₂ := by positivity
      linarith
    set c : ℝ := min L⁻¹ (ϱ / ‖rg‖)
    have hc_pos : 0 < c := lt_min (inv_pos.mpr hL_pos) (div_pos hϱ hrg_pos)
    set d : E₁ := (-c) • rg
    have hd_tan : d ∈ Optimization.embeddedTangentSubspace P.M x :=
      Submodule.smul_mem _ (-c) (Optimization.embeddedRGrad_mem P.M _ x)
    have hd_norm : ‖d‖ = c * ‖rg‖ := by
      rw [show d = (-c) • rg from rfl, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos]
    have hxd : (x, d) ∈ Optimization.tangentBallBundle P.M Ω ϱ :=
      ⟨hx, hd_tan, by
        rw [hd_norm]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hrg_pos.le).trans_eq
          (div_mul_cancel₀ ϱ hrg_pos.ne')⟩
    set x' : E₁ := R x d
    have hinner_d : ⟪g, d⟫_ℝ = -c * ‖rg‖ ^ 2 := by
      rw [← Optimization.inner_embeddedRGrad hd_tan, show d = (-c) • rg from rfl,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hinner_split : ⟪g, x' - x⟫_ℝ = ⟪g, d⟫_ℝ + ⟪g, x' - x - d⟫_ℝ := by
      rw [← inner_add_right, show d + (x' - x - d) = x' - x by abel]
    have hg_le := P.norm_gradient_PhiK_le hS hpos yk (subset_convexHull ℝ P.M hxM)
    have hrem : ⟪g, x' - x - d⟫_ℝ ≤ (‖gradient P.f x‖ + hS.rhoA * P.domRadius) * (α₂ * ‖d‖ ^ 2) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul hg_le (hR_bds hxd).2 (norm_nonneg _) ((norm_nonneg g).trans hg_le))
    have hq' : (ell / 2) * ‖x' - x‖ ^ 2 ≤ (ell / 2) * (α₁ ^ 2 * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hR_bds hxd).1 2)
        (by positivity)
    have hmodel : ⟪g, x' - x⟫_ℝ + (ell / 2) * ‖x' - x‖ ^ 2 ≤ -c * (1 - L * c / 2) * ‖rg‖ ^ 2 := by
      have hL_eq : L = ell * α₁ ^ 2 + 2 * (‖gradient P.f x‖ + hS.rhoA * P.domRadius) * α₂ :=
        P.LK_def hS α₁ α₂ lam beta x
      have hd_sq : ‖d‖ ^ 2 = c ^ 2 * ‖rg‖ ^ 2 := by rw [hd_norm, mul_pow]
      have hsum := add_le_add hrem hq'
      rw [hd_sq] at hsum
      have halg : (‖gradient P.f x‖ + hS.rhoA * P.domRadius) * (α₂ * (c ^ 2 * ‖rg‖ ^ 2)) +
          (ell / 2) * (α₁ ^ 2 * (c ^ 2 * ‖rg‖ ^ 2)) = (L / 2) * c ^ 2 * ‖rg‖ ^ 2 := by
        rw [hL_eq]; ring
      rw [hinner_split, hinner_d]; linarith
    have hLc : L * c ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hL_pos.le).trans_eq (mul_inv_cancel₀ hL_pos.ne')
    have hhalf : -c * (1 - L * c / 2) * ‖rg‖ ^ 2 ≤ -(c / 2) * ‖rg‖ ^ 2 := by
      have h1 : (1 : ℝ) / 2 ≤ 1 - L * c / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc_pos.le)
        (sq_nonneg ‖rg‖)
      linarith
    have hmin_eq : (c / 2) * ‖rg‖ ^ 2 = min (‖rg‖ / (2 * L)) (ϱ / 2) * ‖rg‖ := by
      have h1 : c * (‖rg‖ / 2) = min (‖rg‖ / (2 * L)) (ϱ / 2) := by
        rw [show c = min L⁻¹ (ϱ / ‖rg‖) from rfl, min_mul_of_nonneg _ _ (by positivity)]
        congr 1
        · have := hL_pos.ne'; field_simp
        · have := hrg_pos.ne'; field_simp
      calc (c / 2) * ‖rg‖ ^ 2 = (c * (‖rg‖ / 2)) * ‖rg‖ := by ring
        _ = min (‖rg‖ / (2 * L)) (ϱ / 2) * ‖rg‖ := by rw [h1]
    have hopt_x' := hquad_opt x' (hR_mem hxd)
    linarith

/-- Single-step sufficient decrease for an inner projected gradient update of a RADA-PGD sequence:
for a compact sublevel set $\Omega_{x_1}$ and a local embedded retraction $R$ on the tangent ball
bundle over $\Omega_{x_1}$ of radius $\varrho > 0$, there exist uniform retraction constants
$\alpha_1, \alpha_2 > 0$ such that for every outer iteration $k \ge 1$ and inner step
$1 \le t \le T_k$ with $x_{k,t} \in \Omega_{x_1}$,
$$\Phi_k(x_{k,t+1}) - \Phi_k(x_{k,t}) \le
  -\min\left\{\frac{\|\mathrm{grad}\,\Phi_k(x_{k,t})\|}{2 L_k(x_{k,t})},\,\frac{\varrho}{2}\right\}
  \|\mathrm{grad}\,\Phi_k(x_{k,t})\|.$$ -/
theorem RADAPGDSequence.lemma_pgd_1 {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
    (S : RADAPGDSequence P hS) {r : ℕ∞ω} {d : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hΩ : IsCompact S.omega) {ϱ : ℝ} (hϱ : 0 < ϱ) {R : E₁ → E₁ → E₁}
    (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
      (∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
        ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) ∧
      ∀ ⦃k t : ℕ⦄, 1 ≤ k → 1 ≤ t → t ≤ S.T k → S.xInner k t ∈ S.omega →
        S.phiK k (S.xInner k (t + 1)) - S.phiK k (S.xInner k t) ≤
          -min (‖Optimization.embeddedRGrad P.M (S.phiK k) (S.xInner k t)‖ /
            (2 * P.LK hS α₁ α₂ S.lam (S.beta k) (S.xInner k t))) (ϱ / 2) *
            ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.xInner k t)‖ := by
  obtain ⟨α₁, α₂, hα₁, hα₂, hR_bds⟩ := P.lemma_bound_retraction hr hM hΩ hR
  refine ⟨α₁, α₂, hα₁, hα₂, hR_bds, fun k t hk ht1 ht2 hxt ↦ ?_⟩
  have hstep := lemma_pgd_step_of_bounds P hS (P.levelSet_subset_M (S.x 1) S.upsilonPGD)
    (S.lam_add_beta_pos hk) (S.ellK_pos hk) hϱ hα₁ hα₂ hR.mem_manifold hR_bds (S.y k) hxt
    (S.xInner_step k hk t ht1 ht2)
  have hfun : S.phiK k = P.PhiK S.lam (S.beta k) (S.y k) := funext fun z ↦ S.phiK_def k z
  rwa [← hfun] at hstep

/-! ### Proposition 1: Level-Set Invariance and Sufficient Decrease for RADA-PGD -/

/-- Level-set invariance and outer-iteration sufficient decrease for a RADA-PGD sequence under
explicit retraction bounds $(\alpha_1, \alpha_2) > 0$ on
`Optimization.tangentBallBundle P.M S.omega ϱ`: every outer iterate $x_k$ lies in $\Omega_{x_1}$
and satisfies sufficient decrease with point-dependent smoothness constant $L_k(x_k)$. -/
theorem proposition_rada_pgd_of_retraction_bounds {P : MinimaxProblem E₁ E₂}
    {hS : SmoothnessAssumptions P} (S : RADAPGDSequence P hS)
    {ϱ α₁ α₂ : ℝ} (hϱ : 0 < ϱ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {R : E₁ → E₁ → E₁}
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) :
    (∀ k : ℕ, 1 ≤ k → S.x k ∈ S.omega) ∧
      (∀ k : ℕ, 1 ≤ k →
        S.phiK k (S.x (k + 1)) - S.phiK k (S.x k) ≤
          -min (‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖ /
            (2 * P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k))) (ϱ / 2) *
            ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖) := by
  let dec : ℕ → E₁ → ℝ := fun k z ↦
    -min (‖Optimization.embeddedRGrad P.M (S.phiK k) z‖ /
      (2 * P.LK hS α₁ α₂ S.lam (S.beta k) z)) (ϱ / 2) *
      ‖Optimization.embeddedRGrad P.M (S.phiK k) z‖
  have hdec_nonpos : ∀ (k : ℕ), 1 ≤ k → ∀ z ∈ P.M, dec k z ≤ 0 := fun k hk z hz ↦ by
    have hL_pos : 0 < P.LK hS α₁ α₂ S.lam (S.beta k) z := by
      rw [P.LK_def]
      have hrhoA := hS.rhoA_nonneg ⟨z, hz⟩
      have hRdom := P.domRadius_nonneg
      have h1 : 0 < P.ellK hS S.lam (S.beta k) * α₁ ^ 2 :=
        mul_pos (S.ellK_pos hk) (sq_pos_of_pos hα₁)
      have h2 : 0 ≤ 2 * (‖gradient P.f z‖ + hS.rhoA * P.domRadius) * α₂ := by positivity
      linarith
    have hmin : 0 ≤ min (‖Optimization.embeddedRGrad P.M (S.phiK k) z‖ /
        (2 * P.LK hS α₁ α₂ S.lam (S.beta k) z)) (ϱ / 2) *
        ‖Optimization.embeddedRGrad P.M (S.phiK k) z‖ :=
      mul_nonneg (le_min (div_nonneg (norm_nonneg _) (by positivity)) (by positivity))
        (norm_nonneg _)
    dsimp only [dec]; linarith
  have hinner : ∀ n : ℕ, S.x (n + 1) ∈ S.omega →
      S.phiK (n + 1) (S.x (n + 1)) ≤
        S.phiK 1 (S.x 1) + ∑ i ∈ Finset.range n, 2 * S.beta (i + 1) * P.domRadius ^ 2 →
      S.x (n + 2) ∈ S.omega ∧
        S.phiK (n + 1) (S.x (n + 2)) - S.phiK (n + 1) (S.x (n + 1)) ≤
          dec (n + 1) (S.x (n + 1)) := by
    intro n hxn hphi_n
    set j : ℕ := n + 1
    have hj : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le n)
    have hind : ∀ m : ℕ, m ≤ S.T j →
        S.xInner j (m + 1) ∈ S.omega ∧ S.phiK j (S.xInner j (m + 1)) ≤ S.phiK j (S.x j) ∧
          (1 ≤ m → S.phiK j (S.xInner j (m + 1)) - S.phiK j (S.x j) ≤ dec j (S.x j)) := by
      intro m
      induction m with
      | zero => intro _; rw [S.xInner_one j hj]; exact ⟨hxn, le_rfl, fun h ↦ by omega⟩
      | succ m ih =>
        intro hm1
        obtain ⟨hx_m, hphi_m, hdec_m⟩ := ih (Nat.le_of_succ_le hm1)
        have hstep := lemma_pgd_step_of_bounds P hS (P.levelSet_subset_M (S.x 1) S.upsilonPGD)
          (S.lam_add_beta_pos hj) (S.ellK_pos hj) hϱ hα₁ hα₂ hR_mem hR_bds (S.y j) hx_m
          (S.xInner_step j hj (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hm1)
        have hfun : S.phiK j = P.PhiK S.lam (S.beta j) (S.y j) := funext fun z ↦ S.phiK_def j z
        rw [← hfun] at hstep
        have hstep_le0 : S.phiK j (S.xInner j (m + 2)) ≤ S.phiK j (S.xInner j (m + 1)) := by
          have := hdec_nonpos j hj _ (P.levelSet_subset_M (S.x 1) S.upsilonPGD hx_m); linarith
        have hx_next_omega : S.xInner j (m + 2) ∈ S.omega := by
          rw [S.omega_def, P.mem_levelSet_iff]
          refine ⟨NormedSpace.metricProjSet_subset P.M _
            (S.xInner_step j hj (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hm1), ?_⟩
          have hcomp := P.Phi_sub_le_PhiK (S.lam_add_beta_pos hj) S.lam_pos.le
            (S.beta_nonneg hj) (S.mem_domH hj) (S.xInner j (m + 2))
          rw [← S.phiK_def j (S.xInner j (m + 2))] at hcomp
          have hphi1_le : S.phiK 1 (S.x 1) ≤ P.Phi (S.x 1) := by
            rw [S.phiK_def]; exact P.PhiK_le_Phi S.lam_pos.le (S.beta_nonneg le_rfl) (S.y 1) (S.x 1)
          have hups := S.sum_upsilonPGDTerm_le_upsilonPGD (n + 1)
          rw [Finset.sum_range_succ] at hups
          linarith
        refine ⟨hx_next_omega, hstep_le0.trans hphi_m, fun _ ↦ ?_⟩
        cases m with
        | zero => rw [S.xInner_one j hj] at hstep; exact hstep
        | succ m' => have := hdec_m (Nat.succ_le_succ (Nat.zero_le m')); linarith
    obtain ⟨hx_end, _, hdec_end⟩ := hind (S.T j) le_rfl
    rw [← S.x_succ j hj] at hx_end hdec_end
    exact ⟨hx_end, hdec_end (S.T_bounds j hj).1⟩
  have hmain : ∀ n : ℕ, S.x (n + 1) ∈ S.omega ∧
      (S.phiK (n + 1) (S.x (n + 1)) ≤
        S.phiK 1 (S.x 1) + ∑ i ∈ Finset.range n, 2 * S.beta (i + 1) * P.domRadius ^ 2) ∧
      S.phiK (n + 1) (S.x (n + 2)) - S.phiK (n + 1) (S.x (n + 1)) ≤ dec (n + 1) (S.x (n + 1)) := by
    intro n
    induction n with
    | zero =>
      have hx1 : S.x 1 ∈ S.omega := by
        rw [S.omega_def]; exact P.self_mem_levelSet S.x1_mem S.upsilonPGD_nonneg
      have hphi1 : S.phiK 1 (S.x 1) ≤ S.phiK 1 (S.x 1) +
          ∑ i ∈ Finset.range 0, 2 * S.beta (i + 1) * P.domRadius ^ 2 := by simp
      exact ⟨hx1, hphi1, (hinner 0 hx1 hphi1).2⟩
    | succ n ih =>
      obtain ⟨hxn, hphi_n, hdec_n⟩ := ih
      have hx_succ : S.x (n + 2) ∈ S.omega := (hinner n hxn hphi_n).1
      have hnp := hdec_nonpos (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (S.x (n + 1))
        (S.mem_M (Nat.succ_le_succ (Nat.zero_le n)))
      have hvar := S.phiK_succ_sub_phiK_le (Nat.succ_le_succ (Nat.zero_le n))
      have hphi_succ : S.phiK (n + 2) (S.x (n + 2)) ≤
          S.phiK 1 (S.x 1) + ∑ i ∈ Finset.range (n + 1), 2 * S.beta (i + 1) * P.domRadius ^ 2 := by
        rw [Finset.sum_range_succ]; linarith
      exact ⟨hx_succ, hphi_succ, (hinner (n + 1) hx_succ hphi_succ).2⟩
  exact ⟨fun k hk ↦ by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact (hmain n).1,
    fun k hk ↦ by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact (hmain n).2.2⟩

/-- Level-set invariance and outer-iteration sufficient decrease for a RADA-PGD sequence: on a
compact sublevel set $\Omega_{x_1}$ with a local embedded retraction $R$, there exist uniform
retraction constants $\alpha_1, \alpha_2 > 0$ such that every iterate $x_k$ ($k \ge 1$) lies in
$\Omega_{x_1}$ and satisfies
$$\Phi_k(x_{k+1}) - \Phi_k(x_k) \le
  -\min\left\{\frac{\|\mathrm{grad}\,\Phi_k(x_k)\|}{2 L_k(x_k)},\,\frac{\varrho}{2}\right\}
  \|\mathrm{grad}\,\Phi_k(x_k)\|.$$ -/
theorem proposition_rada_pgd {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
    (S : RADAPGDSequence P hS) {r : ℕ∞ω} {d : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hΩ : IsCompact S.omega) {ϱ : ℝ} (hϱ : 0 < ϱ) {R : E₁ → E₁ → E₁}
    (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
      (∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
        ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) ∧
      (∀ k : ℕ, 1 ≤ k → S.x k ∈ S.omega) ∧
      (∀ k : ℕ, 1 ≤ k →
        S.phiK k (S.x (k + 1)) - S.phiK k (S.x k) ≤
          -min (‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖ /
            (2 * P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k))) (ϱ / 2) *
            ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖) := by
  obtain ⟨α₁, α₂, hα₁, hα₂, hR_bds⟩ := P.lemma_bound_retraction hr hM hΩ hR
  obtain ⟨hmem, hdec⟩ :=
    proposition_rada_pgd_of_retraction_bounds S hϱ hα₁ hα₂ hR.mem_manifold hR_bds
  exact ⟨α₁, α₂, hα₁, hα₂, hR_bds, hmem, hdec⟩

end PGDAnalysis

/-! ### Embedding into Algorithm 1 (`RADASequence`) and Theorem 4 for RADA-PGD -/

namespace RADAPGDSequence

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
  (S : RADAPGDSequence P hS)

private theorem LK_pos_along {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {k : ℕ} (hk : 1 ≤ k) :
    0 < P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k) :=
  (P.LUnder_pos_of_ellK_pos_or_rhoA_pos hS hα₁ hα₂ S.lam_pos S.beta1_nonneg ⟨S.x 1, S.x1_mem⟩
    (Or.inl S.ellK_one_pos)).trans_le
    (P.LUnder_le_LK hS S.lam_pos (S.beta_nonneg hk) (S.beta_le_beta1 hk) hα₂.le (S.mem_M hk))

/-- Construct a `RADASequence P` from a `RADAPGDSequence P hS` given explicit retraction bounds
$(\alpha_1, \alpha_2) > 0$, with $c_\lambda = (2 \bar{L})^{-1}$, $c' = \varrho / 2$, and
$\nu_k \equiv 0$. -/
def toRADASequenceOfBounds (hΩ : IsCompact S.omega) {ϱ α₁ α₂ : ℝ}
    (hϱ : 0 < ϱ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {R : E₁ → E₁ → E₁}
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) :
    RADASequence P where
  lam := S.lam; beta1 := S.beta1; rho := S.rho
  cLam := (2 * P.LBar hS S.omega α₁ α₂ S.lam)⁻¹; cPrime := ϱ / 2
  x := S.x; y := S.y; beta := S.beta; nu := fun _ ↦ 0
  lam_pos := S.lam_pos; beta1_nonneg := S.beta1_nonneg; one_lt_rho := S.one_lt_rho
  cLam_pos := by
    have hL1 := S.LK_pos_along hα₁ hα₂ le_rfl
    have hx1 : S.x 1 ∈ S.omega := by
      rw [S.omega_def]; exact P.self_mem_levelSet S.x1_mem S.upsilonPGD_nonneg
    have hL2 : P.LK hS α₁ α₂ S.lam (S.beta 1) (S.x 1) ≤ P.LBar hS S.omega α₁ α₂ S.lam :=
      P.LK_le_LBar hS S.lam_pos (S.beta_nonneg le_rfl) hα₂.le
        (P.levelSet_subset_M (S.x 1) S.upsilonPGD) hΩ hx1
    exact inv_pos.mpr (by linarith)
  cPrime_pos := half_pos hϱ; nu_nonneg := fun _ _ ↦ le_rfl; summable_nu := summable_zero
  x1_mem := S.x1_mem; y1_mem := S.y1_mem; beta_one := S.beta_one
  x_step_mem := fun k hk ↦ S.mem_M (Nat.le_succ_of_le hk)
  sufficient_decrease := fun k hk ↦ by
    obtain ⟨hmem, hdec⟩ :=
      proposition_rada_pgd_of_retraction_bounds S hϱ hα₁ hα₂ hR_mem hR_bds
    have hdk := hdec k hk
    rw [show S.phiK k = P.PhiK S.lam (S.beta k) (S.y k) from funext fun z ↦ S.phiK_def k z] at hdk
    have hLK_pos := S.LK_pos_along hα₁ hα₂ hk
    have hLK_le : P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k) ≤ P.LBar hS S.omega α₁ α₂ S.lam :=
      P.LK_le_LBar hS S.lam_pos (S.beta_nonneg hk) hα₂.le
        (P.levelSet_subset_M (S.x 1) S.upsilonPGD) hΩ (hmem k hk)
    set gnorm : ℝ := ‖Optimization.embeddedRGrad P.M (P.PhiK S.lam (S.beta k) (S.y k)) (S.x k)‖
    have hgn : 0 ≤ gnorm := norm_nonneg _
    have hinv : (2 * P.LBar hS S.omega α₁ α₂ S.lam)⁻¹ * gnorm ≤
        gnorm / (2 * P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k)) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith)) hgn
    have hmul := mul_le_mul_of_nonneg_right (min_le_min hinv (le_refl (ϱ / 2))) hgn
    linarith
  y_step := S.y_step; beta_step_nonneg := S.beta_step_nonneg; beta_step_le := S.beta_step_le

/-- The level-set offset `upsilon` of `S.toRADASequenceOfBounds` equals `S.upsilonPGD`. -/
theorem toRADASequenceOfBounds_upsilon (hΩ : IsCompact S.omega) {ϱ α₁ α₂ : ℝ}
    (hϱ : 0 < ϱ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {R : E₁ → E₁ → E₁}
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) :
    (S.toRADASequenceOfBounds hΩ hϱ hα₁ hα₂ hR_mem hR_bds).upsilon = S.upsilonPGD := by
  rw [RADASequence.upsilon_def, S.upsilonPGD_def]
  simp [toRADASequenceOfBounds]

/-- Construct a `RADASequence P` from a `RADAPGDSequence P hS` on a compact sublevel set
$\Omega_{x_1}$ with a local embedded retraction $R$, using the uniform retraction constants
$(\alpha_1, \alpha_2)$ supplied by `MinimaxProblem.lemma_bound_retraction`, with
$c_\lambda = (2 \bar{L})^{-1}$, $c' = \varrho / 2$, and $\nu_k \equiv 0$. -/
def toRADASequence {r : ℕ∞ω} {d : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hΩ : IsCompact S.omega) {ϱ : ℝ} (hϱ : 0 < ϱ) {R : E₁ → E₁ → E₁}
    (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R) :
    RADASequence P :=
  let h := P.lemma_bound_retraction hr hM hΩ hR
  S.toRADASequenceOfBounds hΩ hϱ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
    hR.mem_manifold h.choose_spec.choose_spec.2.2

/-- Definitional unfolding of `RADAPGDSequence.toRADASequence`. -/
theorem toRADASequence_def {r : ℕ∞ω} {d : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hΩ : IsCompact S.omega) {ϱ : ℝ} (hϱ : 0 < ϱ) {R : E₁ → E₁ → E₁}
    (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R) :
    S.toRADASequence hr hM hΩ hϱ hR =
      let h := P.lemma_bound_retraction hr hM hΩ hR
      S.toRADASequenceOfBounds hΩ hϱ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
        hR.mem_manifold h.choose_spec.choose_spec.2.2 := rfl

/-- The level-set offset `upsilon` of `S.toRADASequence` equals `S.upsilonPGD`. -/
theorem toRADASequence_upsilon {r : ℕ∞ω} {d : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hΩ : IsCompact S.omega) {ϱ : ℝ} (hϱ : 0 < ϱ) {R : E₁ → E₁ → E₁}
    (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R) :
    (S.toRADASequence hr hM hΩ hϱ hR).upsilon = S.upsilonPGD := by
  rw [toRADASequence_def]
  exact S.toRADASequenceOfBounds_upsilon hΩ hϱ _ _ hR.mem_manifold _

end RADAPGDSequence

section Theorem4PGD

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Explicit iteration complexity for RADA-PGD: when $\Phi$ is bounded below on $\mathcal{M}$,
$\Omega_{x_1}$ is compact with a local embedded retraction $R$, $\varepsilon > 0$, $R > 0$, and
$\lambda = \varepsilon / (2 R)$, the RADA-PGD sequence produces an iterate
$\hat{k} \in [\max\{K_1(\varepsilon), 1\},\,\max\{K(\varepsilon), 1\}]$ such that
$(x_{\hat{k}}, y_{\hat{k}+1/2})$ is an $\varepsilon$-RGS point and $x_{\hat{k}}$ is an
$\varepsilon$-ROS point of the minimax problem. -/
theorem theorem_complexity_rada_pgd {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
    (S : RADAPGDSequence P hS) {r : ℕ∞ω} {d : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hlow : BddBelow (P.Phi '' P.M)) (hΩ : IsCompact S.omega)
    {ϱ : ℝ} (hϱ : 0 < ϱ) {R : E₁ → E₁ → E₁}
    (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R)
    {ε : ℝ} (hε : 0 < ε) (hRdom : 0 < P.domRadius)
    (hlam : S.lam = ε / (2 * P.domRadius)) :
    let S' := S.toRADASequence hr hM hΩ hϱ hR
    ∃ kHat : ℕ, max (S'.K1 ε) 1 ≤ kHat ∧ kHat ≤ max (S'.KBound ε) 1 ∧
      P.IsEpsRGS ε (S.x kHat) (S.yHalf kHat) ∧ P.IsEpsROS ε (S.x kHat) :=
  (S.toRADASequence hr hM hΩ hϱ hR).theorem_complexity_ros hlow hε hRdom hlam

/-- Asymptotic $\mathcal{O}(\varepsilon^{-3})$ iteration complexity for RADA-PGD: when $\Phi$ is
bounded below on $\mathcal{M}$ and the uniform sublevel set
$\Omega_{\max} := \{x \in \mathcal{M} \mid \Phi(x) \le \Phi(x_1) + \Upsilon_{\max}\}$ is compact
with a local embedded retraction $R$, there exists a constant $C > 0$ independent of $\varepsilon$
such that for every $\varepsilon \in (0, 1]$ and every RADA-PGD sequence with initial point $x_1$,
parameters $(\beta_1, \rho)$, and $\lambda = \varepsilon / (2 R)$, there exists an outer iterate
$1 \le \hat{k} \le C / \varepsilon^3$ at which $(x_{\hat{k}}, y_{\hat{k}+1/2})$ is an
$\varepsilon$-RGS point and $x_{\hat{k}}$ is an $\varepsilon$-ROS point of the minimax problem. -/
theorem theorem_complexity_rada_pgd_bigO (P : MinimaxProblem E₁ E₂) (hS : SmoothnessAssumptions P)
    {r : ℕ∞ω} {d : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hlow : BddBelow (P.Phi '' P.M)) (hRdom : 0 < P.domRadius)
    {x1 : E₁} (hx1 : x1 ∈ P.M) {beta1 rho : ℝ} (hbeta1 : 0 ≤ beta1) (hrho : 1 < rho)
    (hΩmax : IsCompact (P.levelSet x1 (P.upsilonPGDMax beta1 rho)))
    {ϱ : ℝ} (hϱ : 0 < ϱ) {R : E₁ → E₁ → E₁}
    (hR : Optimization.IsEmbeddedRetractionOn P.M (P.levelSet x1 (P.upsilonPGDMax beta1 rho))
      ϱ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ (S : RADAPGDSequence P hS),
        S.x 1 = x1 → S.beta1 = beta1 → S.rho = rho →
        S.lam = ε / (2 * P.domRadius) →
        ∃ kHat : ℕ, 1 ≤ kHat ∧ (kHat : ℝ) ≤ C / ε ^ 3 ∧
          P.IsEpsRGS ε (S.x kHat) (S.yHalf kHat) ∧ P.IsEpsROS ε (S.x kHat) := by
  set Ωmax : Set E₁ := P.levelSet x1 (P.upsilonPGDMax beta1 rho)
  obtain ⟨α₁, α₂, hα₁, hα₂, hR_bds⟩ := P.lemma_bound_retraction hr hM hΩmax hR
  have hx1_Ωmax : x1 ∈ Ωmax := P.self_mem_levelSet hx1 (P.upsilonPGDMax_nonneg hbeta1 rho)
  have hrhoA_nn := hS.rhoA_nonneg ⟨x1, hx1⟩
  have hrhoPhi_nn := P.rhoPhi_nonneg hS ⟨x1, hx1_Ωmax⟩ (P.levelSet_subset_M _ _)
  set CL : ℝ :=
    α₁ ^ 2 * (hS.Lf + P.domRadius * hS.LA1 + 2 * P.domRadius * hS.rhoA * hS.LA0) +
      2 * P.rhoPhi hS Ωmax * α₂ + 1
  have hCL_pos : 0 < CL := by
    have := hS.Lf_nonneg; have := hS.LA1_nonneg; have := hS.LA0_nonneg; positivity
  set cMin : ℝ := min ((2 * CL)⁻¹) (ϱ / 2)
  have hcMin_pos : 0 < cMin := lt_min (inv_pos.mpr (by positivity)) (half_pos hϱ)
  set Δmax : ℝ := P.Phi x1 - P.PhiStar + P.upsilonPGDMax beta1 rho
  have hΔmax_nn : 0 ≤ Δmax := by
    linarith [P.PhiStar_le_Phi hlow hx1, P.upsilonPGDMax_nonneg hbeta1 rho]
  set C : ℝ := (4 * beta1 * P.domRadius) ^ (1 / rho) + Δmax / cMin + 3
  have hC_pos : 0 < C := by
    have := Real.rpow_nonneg (show 0 ≤ 4 * beta1 * P.domRadius by positivity) (1 / rho)
    have := div_nonneg hΔmax_nn hcMin_pos.le
    linarith
  refine ⟨C, hC_pos, fun ε hε S hx1_eq hbeta1_eq hrho_eq hlam ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := hε.2
  have hups_le : S.upsilonPGD ≤ P.upsilonPGDMax beta1 rho := by
    simpa only [hbeta1_eq, hrho_eq] using S.upsilonPGD_le_upsilonPGDMax hε_le1 hRdom hlam
  have hΩS_sub : S.omega ⊆ Ωmax := fun z hz ↦ by
    rw [S.omega_def, P.mem_levelSet_iff, hx1_eq] at hz
    exact ⟨hz.1, hz.2.trans (by linarith)⟩
  have hΩS_compact : IsCompact S.omega := by
    have hEq : S.omega = Ωmax ∩ {z : E₁ | P.Phi z ≤ P.Phi x1 + S.upsilonPGD} := by
      ext z; simp only [S.omega_def, P.mem_levelSet_iff, hx1_eq, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hz ↦ ⟨⟨hz.1, hz.2.trans (by linarith)⟩, hz.2⟩, fun hz ↦ ⟨hz.1.1, hz.2⟩⟩
    rw [hEq]; exact hΩmax.inter_right (isClosed_le P.continuous_Phi continuous_const)
  have htb_sub : Optimization.tangentBallBundle P.M S.omega ϱ ⊆
      Optimization.tangentBallBundle P.M Ωmax ϱ := fun _ hp ↦ ⟨hΩS_sub hp.1, hp.2.1, hp.2.2⟩
  set S' := S.toRADASequenceOfBounds hΩS_compact hϱ hα₁ hα₂
    (fun _ _ hp ↦ hR.mem_manifold (htb_sub hp)) (fun _ _ hp ↦ hR_bds (htb_sub hp))
  obtain ⟨kHat, hk_lo, hk_hi, hrgs, hros⟩ := S'.theorem_complexity_ros hlow hε_pos hRdom hlam
  refine ⟨kHat, (le_max_right _ _).trans hk_lo, ?_, hrgs, hros⟩
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε_pos 3
  have h1_le_invε3 : (1 : ℝ) ≤ 1 / ε ^ 3 := (one_le_div hε3_pos).mpr (pow_le_one₀ hε_pos.le hε_le1)
  have hK1_le : (S'.K1 ε : ℝ) ≤ ((4 * beta1 * P.domRadius) ^ (1 / rho) + 1) / ε ^ 3 := by
    rw [RADASequence.K1_def]
    have harg : 4 * S'.beta1 * P.domRadius / ε = (4 * beta1 * P.domRadius) * ε⁻¹ := by
      change 4 * S.beta1 * P.domRadius / ε = _; rw [hbeta1_eq, div_eq_mul_inv]
    rw [harg, show S'.rho = rho from hrho_eq,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hε_pos.le)]
    have hnn : 0 ≤ (4 * beta1 * P.domRadius) ^ (1 / rho) * ε⁻¹ ^ (1 / rho) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (inv_nonneg.mpr hε_pos.le) _)
    have hceil := (Nat.ceil_lt_add_one hnn).le
    have hrpow : ε⁻¹ ^ (1 / rho) ≤ 1 / ε ^ 3 := by
      have hexp : 1 / rho ≤ (3 : ℝ) := by linarith [(div_le_one (by linarith)).mpr hrho.le]
      calc ε⁻¹ ^ (1 / rho) ≤ ε⁻¹ ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hε_pos).mpr hε_le1) hexp
        _ = ε⁻¹ ^ (3 : ℕ) := Real.rpow_natCast ε⁻¹ 3
        _ = 1 / ε ^ 3 := by rw [inv_pow, one_div]
    have h1 := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (show 0 ≤ 4 * beta1 * P.domRadius
      by positivity) (1 / rho))
    linarith [show ((4 * beta1 * P.domRadius) ^ (1 / rho) + 1) / ε ^ 3 =
      (4 * beta1 * P.domRadius) ^ (1 / rho) * (1 / ε ^ 3) + 1 / ε ^ 3 by ring]
  have hrhoPhi_le : P.rhoPhi hS S.omega ≤ P.rhoPhi hS Ωmax := by
    rw [P.rhoPhi_def, P.rhoPhi_def]
    have hx1_ω : S.x 1 ∈ S.omega := by
      rw [S.omega_def]; exact P.self_mem_levelSet S.x1_mem S.upsilonPGD_nonneg
    linarith [csSup_le_csSup (hΩmax.image P.continuous_gradient_f.norm).bddAbove
      ⟨_, mem_image_of_mem _ hx1_ω⟩ (image_mono hΩS_sub)]
  have hLBar_le : P.LBar hS S.omega α₁ α₂ S.lam ≤ CL / ε := by
    rw [P.LBar_def, hlam, show hS.rhoA * hS.LA0 / (ε / (2 * P.domRadius)) =
      (2 * P.domRadius * hS.rhoA * hS.LA0) / ε by have := hRdom.ne'; field_simp]
    have hinv1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le1
    have hLf := hS.Lf_nonneg; have hLA1 := hS.LA1_nonneg
    have hA := mul_le_mul_of_nonneg_left hinv1 (show 0 ≤ hS.Lf + P.domRadius * hS.LA1 by positivity)
    have hG := mul_le_mul_of_nonneg_left hinv1 (show 0 ≤ 2 * P.rhoPhi hS Ωmax * α₂ by positivity)
    have hsum1 := mul_le_mul_of_nonneg_left
      (show hS.Lf + P.domRadius * hS.LA1 + 2 * P.domRadius * hS.rhoA * hS.LA0 / ε ≤
        (hS.Lf + P.domRadius * hS.LA1 + 2 * P.domRadius * hS.rhoA * hS.LA0) / ε by
        rw [add_div]; linarith [show (hS.Lf + P.domRadius * hS.LA1) * (1 / ε) =
          (hS.Lf + P.domRadius * hS.LA1) / ε by ring]) (sq_nonneg α₁)
    have hsplit : CL / ε = α₁ ^ 2 * ((hS.Lf + P.domRadius * hS.LA1 +
        2 * P.domRadius * hS.rhoA * hS.LA0) / ε) + (2 * P.rhoPhi hS Ωmax * α₂) / ε + 1 / ε := by
      rw [show CL = α₁ ^ 2 * (hS.Lf + P.domRadius * hS.LA1 +
        2 * P.domRadius * hS.rhoA * hS.LA0) + 2 * P.rhoPhi hS Ωmax * α₂ + 1 from rfl]; ring
    nlinarith [inv_pos.mpr hε_pos, show (2 * P.rhoPhi hS Ωmax * α₂) * (1 / ε) =
      (2 * P.rhoPhi hS Ωmax * α₂) / ε by ring]
  have hden_ge : cMin * ε ^ 3 ≤ min (S'.cLam * ε) S'.cPrime * ε := by
    have hLBar_pos : 0 < P.LBar hS S.omega α₁ α₂ S.lam := by
      have h : 0 < (2 * P.LBar hS S.omega α₁ α₂ S.lam)⁻¹ := S'.cLam_pos
      linarith [inv_pos.mp h]
    have hcLam_ge : ε / (2 * CL) ≤ S'.cLam := by
      change ε / (2 * CL) ≤ (2 * P.LBar hS S.omega α₁ α₂ S.lam)⁻¹
      rw [show ε / (2 * CL) = (2 * (CL / ε))⁻¹ by
        have := hCL_pos.ne'; have := hε_pos.ne'; field_simp]
      exact inv_anti₀ (by positivity) (by linarith)
    have h1 : cMin * ε ^ 2 ≤ S'.cLam * ε := by
      have := mul_le_mul_of_nonneg_right (min_le_left ((2 * CL)⁻¹) (ϱ / 2)) (sq_nonneg ε)
      have := mul_le_mul_of_nonneg_right hcLam_ge hε_pos.le
      linarith [show (2 * CL)⁻¹ * ε ^ 2 = (ε / (2 * CL)) * ε by ring]
    have h2 : cMin * ε ^ 2 ≤ S'.cPrime := by
      change cMin * ε ^ 2 ≤ ϱ / 2
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hε_pos.le hε_le1)
        (show 0 ≤ ϱ / 2 by positivity)
      have := mul_le_mul_of_nonneg_right (min_le_right ((2 * CL)⁻¹) (ϱ / 2)) (sq_nonneg ε)
      linarith
    calc cMin * ε ^ 3 = (cMin * ε ^ 2) * ε := by ring
      _ ≤ min (S'.cLam * ε) S'.cPrime * ε := mul_le_mul_of_nonneg_right (le_min h1 h2) hε_pos.le
  have hK2_le : (S'.K2 ε : ℝ) ≤ (Δmax / cMin + 1) / ε ^ 3 := by
    rw [RADASequence.K2_def]
    have hups_eq : S'.upsilon = S.upsilonPGD :=
      S.toRADASequenceOfBounds_upsilon hΩS_compact hϱ hα₁ hα₂ _ _
    have hnum_nn : 0 ≤ S'.phiK 1 (S'.x 1) - P.PhiStar + S'.upsilon := by
      have hups1 := S'.sum_upsilonTerm_le_upsilon 1
      simp only [Finset.sum_range_one] at hups1
      linarith [S'.PhiStar_sub_le_phiK hlow le_rfl, S'.nu_nonneg 1 le_rfl]
    have hnum_le : S'.phiK 1 (S'.x 1) - P.PhiStar + S'.upsilon ≤ Δmax := by
      have hphi_le : S'.phiK 1 (S'.x 1) ≤ P.Phi x1 := by
        rw [RADASequence.phiK_def]; change P.PhiK S.lam (S.beta 1) (S.y 1) (S.x 1) ≤ P.Phi x1
        rw [hx1_eq]; exact P.PhiK_le_Phi S.lam_pos.le (S.beta_nonneg le_rfl) (S.y 1) x1
      linarith
    have hden_pos : 0 < min (S'.cLam * ε) S'.cPrime * ε :=
      mul_pos (lt_min (mul_pos S'.cLam_pos hε_pos) S'.cPrime_pos) hε_pos
    have hceil := (Nat.ceil_lt_add_one (div_nonneg hnum_nn hden_pos.le)).le
    have hfrac : (S'.phiK 1 (S'.x 1) - P.PhiStar + S'.upsilon) /
        (min (S'.cLam * ε) S'.cPrime * ε) ≤ (Δmax / cMin) / ε ^ 3 :=
      (div_le_div₀ hΔmax_nn hnum_le (mul_pos hcMin_pos hε3_pos) hden_ge).trans_eq
        (div_div _ _ _).symm
    linarith [show (Δmax / cMin + 1) / ε ^ 3 = (Δmax / cMin) / ε ^ 3 + 1 / ε ^ 3 by ring]
  have hk_cast : (kHat : ℝ) ≤ (S'.K1 ε : ℝ) + (S'.K2 ε : ℝ) + 1 := by
    have : kHat ≤ S'.K1 ε + S'.K2 ε + 1 := by have := S'.KBound_def ε; omega
    exact_mod_cast this
  linarith [show C / ε ^ 3 = ((4 * beta1 * P.domRadius) ^ (1 / rho) + 1) / ε ^ 3 +
    (Δmax / cMin + 1) / ε ^ 3 + 1 / ε ^ 3 by
    rw [show C = (4 * beta1 * P.domRadius) ^ (1 / rho) + Δmax / cMin + 3 from rfl]; ring]

end Theorem4PGD

end Papers.arxiv_2409_19588

end
