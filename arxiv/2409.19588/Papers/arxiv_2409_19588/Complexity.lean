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

public import Papers.arxiv_2409_19588.ValueFunction

/-!
# Iteration Complexity of the RADA Framework (Section 3.2)

This module formalizes the iteration complexity analysis of Algorithm 1 (`RADASequence`) in
Section 3.2 of Xu, Jiang, Liu, and So (`arXiv:2409.19588`, `RADA-arxiv-2026-version.tex`,
*Mathematics of Operations Research*, 2026) under standard Lean axioms.

## Main declarations

* `MinimaxProblem.PhiStar`, `MinimaxProblem.PhiStar_def`, `MinimaxProblem.PhiStar_le_Phi`:
  optimal value $\Phi^* = \inf_{x \in \mathcal{M}} \Phi(x)$ and lower bound on $\mathcal{M}$.
* `RADASequence.phiK_succ_sub_phiK_le`, `RADASequence.lemma_descent_condition_Phi`,
  `RADASequence.PhiStar_sub_le_phiK`, `RADASequence.sum_sufficient_decrease_le`: one-step
  variation bound, descent inequality for $\Phi_k$, and telescoping sum estimate.
* `RADASequence.K1`, `RADASequence.K2`, `RADASequence.KBound`, `RADASequence.one_le_KBound`,
  `RADASequence.beta_le_quarter_eps_div_domRadius`, `RADASequence.dual_stationarity_bound`,
  `RADASequence.exists_small_rgrad_phiK`, `RADASequence.theorem_complexity_rgs`,
  `RADASequence.theorem_complexity_rgs_exact`: complexity thresholds and $\varepsilon$-RGS
  iteration complexity bounds.
* `RADASequence.norm_proxHConj_sub_A_le`, `RADASequence.isEpsROS_of_rgrad_le`,
  `RADASequence.theorem_complexity_ros`, `RADASequence.theorem_complexity_ros_exact`: dual
  perturbation bound and simultaneous $\varepsilon$-ROS iteration complexity bounds.

## Source correspondence

All references below refer to the compiled source `RADA-arxiv-2026-version.tex`:

* **Section 3.2**: **Assumption 1**, **Lemma 1**
  (`\label{lemma descent condition Phi}`, eqs. `(24)`–`(25)`), **Theorem 2**
  (`\label{Theorem complexity minmax}`, eqs. `(26)`–`(34)`, where `(26)` defines $K$, `(27)`
  defines $K_1$, `(28)` defines $y'_{k+1/2}$, `(31)` gives
  $\Phi_k \ge \Phi - \tfrac{\lambda}{2} R^2 - 2\beta_k R^2$, and `(34)` gives
  $\mathrm{grad}\,\Phi_k(x_k) = \mathrm{grad}_x F(x_k, y_{k+1/2})$), and **Theorem 3**
  (`\label{Th2 complexity OS}`, eqs. `(35)`–`(38)`).

## Formalization Notes

1. When $\beta_1 = 0$ and $\Phi_1(x_1) - \Phi^* + \Upsilon = 0$, equation `(26)` of Theorem 2
   yields $K_1 = K = 0$, leaving the 1-based index range
   $\{1, \dots, K\}$ empty (see `README.md#formalization-notes`, Erratum 1, and
   `Papers/arxiv_2409_19588/Errata.lean`). Accordingly, `RADASequence.theorem_complexity_rgs` and
   `RADASequence.theorem_complexity_ros` establish the unconditional clamped bound
   $\hat{k} \le \max\{K(\varepsilon), 1\}$, while `theorem_complexity_rgs_exact` and
   `theorem_complexity_ros_exact` recover $\hat{k} \le K(\varepsilon)$ whenever $\beta_1 > 0$ or
   $\Phi_1(x_1) - \Phi^* + \Upsilon > 0$.
2. `MinimaxProblem.IsEpsRGS` uses the universal dual-residual quantifier $\forall \gamma > 0$
   actually proved in Theorem 2 (line 613) rather than the vacuous existential quantifier printed
   in Definition 1(a) (lines 546–549); see Erratum 4 in `README.md#formalization-notes`.
-/

@[expose] public section

open Metric Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_19588

/-! ### Assumption 1: Lower Boundedness of the Value Function $\Phi$ -/

namespace MinimaxProblem

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  (P : MinimaxProblem E₁ E₂)

/-- The optimal value $\Phi^* := \inf_{x \in \mathcal{M}} \Phi(x)$ of the minimax value function
over $\mathcal{M}$. -/
def PhiStar : ℝ := sInf (P.Phi '' P.M)

/-- Definitional unfolding of `PhiStar`. -/
theorem PhiStar_def : P.PhiStar = sInf (P.Phi '' P.M) := rfl

/-- When `P.Phi '' P.M` is bounded below, every feasible point `x ∈ P.M` satisfies
$\Phi^* \le \Phi(x)$. -/
theorem PhiStar_le_Phi (hlow : BddBelow (P.Phi '' P.M)) {x : E₁} (hx : x ∈ P.M) :
    P.PhiStar ≤ P.Phi x := by
  rw [PhiStar_def]
  exact csInf_le hlow (mem_image_of_mem P.Phi hx)

end MinimaxProblem

/-! ### Lemma 1, Theorem 2, and Theorem 3 for a `RADASequence` -/

namespace RADASequence

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {P : MinimaxProblem E₁ E₂} (S : RADASequence P)

/-! #### Lemma 1: Descent Estimate for $\Phi_k$ and Telescoping Bound -/

/-- One-step value-function variation bound: along any RADA sequence, for every $k \ge 1$,
$$\Phi_{k+1}(x_{k+1}) - \Phi_k(x_{k+1}) \le 2 \beta_k R^2.$$ -/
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
  have hdiff :
      P.Fk S.lam (S.beta (k + 1)) (S.y (k + 1)) (S.x (k + 1)) (S.yHalf (k + 1)) -
        P.Fk S.lam (S.beta k) (S.y k) (S.x (k + 1)) (S.yHalf (k + 1)) =
        (S.beta k / 2) * ‖S.yHalf (k + 1) - S.y k‖ ^ 2 -
          (S.beta (k + 1) / 2) * ‖S.yHalf (k + 1) - S.y (k + 1)‖ ^ 2 := by
    rw [P.Fk_def, P.Fk_def]
    ring
  have hnorm_sq : ‖S.yHalf (k + 1) - S.y k‖ ^ 2 ≤ (2 * P.domRadius) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (P.norm_sub_le_two_mul_domRadius (S.yHalf_mem_domH hk1) (S.mem_domH hk)) 2
  have hbeta_nonneg : 0 ≤ S.beta k := S.beta_nonneg hk
  have hbeta_next_nonneg : 0 ≤ S.beta (k + 1) := S.beta_nonneg hk1
  have hterm1 : (S.beta k / 2) * ‖S.yHalf (k + 1) - S.y k‖ ^ 2 ≤
      2 * S.beta k * P.domRadius ^ 2 := by
    calc (S.beta k / 2) * ‖S.yHalf (k + 1) - S.y k‖ ^ 2
        ≤ (S.beta k / 2) * (2 * P.domRadius) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
      _ = 2 * S.beta k * P.domRadius ^ 2 := by ring
  have hterm2 : 0 ≤ (S.beta (k + 1) / 2) * ‖S.yHalf (k + 1) - S.y (k + 1)‖ ^ 2 := by
    positivity
  linarith

/-- One-step descent inequality for $\Phi_k$: along any RADA sequence, for every $k \ge 1$,
$$\Phi_{k+1}(x_{k+1}) - \Phi_k(x_k) \le
  -\min\{c_\lambda \|\mathrm{grad}\,\Phi_k(x_k)\|, c'\}\,\|\mathrm{grad}\,\Phi_k(x_k)\|
  + \nu_k + 2 \beta_k R^2.$$ -/
theorem lemma_descent_condition_Phi {k : ℕ} (hk : 1 ≤ k) :
    S.phiK (k + 1) (S.x (k + 1)) - S.phiK k (S.x k) ≤
      -min (S.cLam * ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖) S.cPrime *
        ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖ +
        S.nu k + 2 * S.beta k * P.domRadius ^ 2 := by
  have hfun : S.phiK k = P.PhiK S.lam (S.beta k) (S.y k) := funext fun x ↦ S.phiK_def k x
  have hdec := S.sufficient_decrease k hk
  rw [← hfun] at hdec
  have hvar := S.phiK_succ_sub_phiK_le hk
  linarith

/-- Lower bound on $\Phi_k(x_k)$ when `P.Phi '' P.M` is bounded below: for every $k \ge 1$,
$\Phi^* - \frac{\lambda}{2} R^2 - 2 \beta_k R^2 \le \Phi_k(x_k)$. -/
theorem PhiStar_sub_le_phiK (hlow : BddBelow (P.Phi '' P.M)) {k : ℕ} (hk : 1 ≤ k) :
    P.PhiStar - (S.lam / 2) * P.domRadius ^ 2 - 2 * S.beta k * P.domRadius ^ 2 ≤
      S.phiK k (S.x k) := by
  have h1 := P.PhiStar_le_Phi hlow (S.mem_M hk)
  have h2 := P.Phi_sub_le_PhiK (S.lam_add_beta_pos hk) S.lam_pos.le (S.beta_nonneg hk)
    (S.mem_domH hk) (S.x k)
  rw [S.phiK_def]
  linarith

/-- Telescoping sum bound: when `P.Phi '' P.M` is bounded below, for any $1 \le a \le b$,
$$\sum_{k=a}^{b} \min\{c_\lambda \|\mathrm{grad}\,\Phi_k(x_k)\|, c'\}\,
  \|\mathrm{grad}\,\Phi_k(x_k)\| \le \Phi_1(x_1) - \Phi^* + \Upsilon.$$ -/
theorem sum_sufficient_decrease_le (hlow : BddBelow (P.Phi '' P.M))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b,
      min (S.cLam * ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖) S.cPrime *
        ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖ ≤
      S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon := by
  let g : ℕ → ℝ := fun k ↦
    min (S.cLam * ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖) S.cPrime *
      ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖
  change ∑ k ∈ Finset.Icc a b, g k ≤ S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    have h1 : 0 ≤ S.cLam * ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖ :=
      mul_nonneg S.cLam_pos.le (norm_nonneg _)
    exact mul_nonneg (le_min h1 S.cPrime_pos.le) (norm_nonneg _)
  have hsub : ∑ k ∈ Finset.Icc a b, g k ≤ ∑ k ∈ Finset.Icc 1 b, g k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left ha)
      fun k _ _ ↦ hg_nonneg k
  have hIcc_eq_range : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, g k = ∑ k ∈ Finset.range n, g (k + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), Finset.sum_range_succ, ih]
  have hstep : ∀ k ∈ Finset.range b,
      g (k + 1) ≤ (S.phiK (k + 1) (S.x (k + 1)) - S.phiK (k + 2) (S.x (k + 2))) +
        (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) := by
    intro k _
    have hlem := S.lemma_descent_condition_Phi (Nat.succ_le_succ (Nat.zero_le k))
    dsimp only [g]
    linarith
  have hsum_le : ∑ k ∈ Finset.range b, g (k + 1) ≤
      ∑ k ∈ Finset.range b, (S.phiK (k + 1) (S.x (k + 1)) - S.phiK (k + 2) (S.x (k + 2))) +
        ∑ k ∈ Finset.range b, (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hstep
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (S.phiK (k + 1) (S.x (k + 1)) - S.phiK (k + 2) (S.x (k + 2))) =
        S.phiK 1 (S.x 1) - S.phiK (n + 1) (S.x (n + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hb1 : 1 ≤ b + 1 := Nat.le_succ_of_le (ha.trans hab)
  have hlow_b1 := S.PhiStar_sub_le_phiK hlow hb1
  have hnu_b1 : 0 ≤ S.nu (b + 1) := S.nu_nonneg (b + 1) hb1
  have hups := S.sum_upsilonTerm_le_upsilon (b + 1)
  rw [Finset.sum_range_succ] at hups
  rw [hIcc_eq_range b] at hsub
  rw [htel b] at hsum_le
  linarith

/-! #### Complexity Thresholds (Eqs. `(26)` and `(27)`) -/

/-- Dual stationarity iteration threshold
$K_1(\varepsilon) := \lceil (4 \beta_1 R / \varepsilon)^{1/\rho} \rceil$. -/
def K1 (ε : ℝ) : ℕ :=
  Nat.ceil ((4 * S.beta1 * P.domRadius / ε) ^ (1 / S.rho))

/-- Definitional unfolding of `K1`. -/
theorem K1_def (ε : ℝ) :
    S.K1 ε = Nat.ceil ((4 * S.beta1 * P.domRadius / ε) ^ (1 / S.rho)) := rfl

/-- Primal stationarity iteration threshold
$K_2(\varepsilon) := \lceil (\Phi_1(x_1) - \Phi^* + \Upsilon) / (\min\{c_\lambda \varepsilon, c'\}
\varepsilon) \rceil$. -/
def K2 (ε : ℝ) : ℕ :=
  Nat.ceil ((S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon) / (min (S.cLam * ε) S.cPrime * ε))

/-- Definitional unfolding of `K2`. -/
theorem K2_def (ε : ℝ) :
    S.K2 ε =
      Nat.ceil ((S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon) /
        (min (S.cLam * ε) S.cPrime * ε)) := rfl

/-- Overall iteration complexity threshold $K(\varepsilon) := K_1(\varepsilon) + K_2(\varepsilon)$.
-/
def KBound (ε : ℝ) : ℕ := S.K1 ε + S.K2 ε

/-- Definitional unfolding of `KBound`. -/
theorem KBound_def (ε : ℝ) : S.KBound ε = S.K1 ε + S.K2 ε := rfl

/-- Positivity of `KBound` for $\varepsilon > 0$ and $R > 0$ whenever $\beta_1 > 0$ or
$\Phi_1(x_1) - \Phi^* + \Upsilon > 0$. -/
theorem one_le_KBound {ε : ℝ} (hε : 0 < ε) (hR : 0 < P.domRadius)
    (hpos : 0 < S.beta1 ∨ 0 < S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon) :
    1 ≤ S.KBound ε := by
  rw [KBound_def]
  rcases hpos with hβ | hΔ
  · have harg : 0 < (4 * S.beta1 * P.domRadius / ε) ^ (1 / S.rho) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hK1 : 1 ≤ S.K1 ε := by
      rw [K1_def]
      exact Nat.ceil_pos.mpr harg
    exact hK1.trans (Nat.le_add_right _ _)
  · have hden : 0 < min (S.cLam * ε) S.cPrime * ε :=
      mul_pos (lt_min (mul_pos S.cLam_pos hε) S.cPrime_pos) hε
    have hK2 : 1 ≤ S.K2 ε := by
      rw [K2_def]
      exact Nat.ceil_pos.mpr (div_pos hΔ hden)
    exact hK2.trans (Nat.le_add_left _ _)

/-! #### Theorem 2: Dual Stationarity Bound and $\varepsilon$-RGS Iteration Complexity -/

/-- Decay bound past $K_1(\varepsilon)$: for $k \ge \max\{K_1(\varepsilon), 1\}$,
$2 \beta_k R \le \varepsilon / 2$. Handles both $\beta_1 = 0$ and $\beta_1 > 0$. -/
theorem beta_le_quarter_eps_div_domRadius {ε : ℝ} (hε : 0 < ε) (hR : 0 < P.domRadius)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : S.K1 ε ≤ k) :
    2 * S.beta k * P.domRadius ≤ ε / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ S.rho := Real.rpow_pos_of_pos hk_pos S.rho
  have hbeta_le := S.beta_le hk1
  rcases eq_or_lt_of_le S.beta1_nonneg with hβ0 | hβpos
  · rw [← hβ0, zero_div] at hbeta_le
    nlinarith
  · set c : ℝ := 4 * S.beta1 * P.domRadius / ε
    have hc_pos : 0 < c := by positivity
    have hρ_pos : 0 < S.rho := by linarith [S.one_lt_rho]
    have hceil : c ^ (1 / S.rho) ≤ (k : ℝ) := by
      calc c ^ (1 / S.rho) ≤ (S.K1 ε : ℝ) := by rw [K1_def]; exact Nat.le_ceil _
        _ ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hrpow : c ≤ (k : ℝ) ^ S.rho := by
      have h1 : (c ^ (1 / S.rho)) ^ S.rho ≤ (k : ℝ) ^ S.rho :=
        Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hceil hρ_pos.le
      rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hρ_pos.ne', Real.rpow_one] at h1
      exact h1
    have hmul : 4 * S.beta1 * P.domRadius ≤ (k : ℝ) ^ S.rho * ε :=
      (div_le_iff₀ hε).mp hrpow
    have hstep1 : 2 * S.beta k * P.domRadius ≤ 2 * (S.beta1 / (k : ℝ) ^ S.rho) * P.domRadius := by
      have h2R : 0 ≤ 2 * P.domRadius := by positivity
      calc 2 * S.beta k * P.domRadius = (2 * P.domRadius) * S.beta k := by ring
        _ ≤ (2 * P.domRadius) * (S.beta1 / (k : ℝ) ^ S.rho) :=
          mul_le_mul_of_nonneg_left hbeta_le h2R
        _ = 2 * (S.beta1 / (k : ℝ) ^ S.rho) * P.domRadius := by ring
    have hstep2 : 2 * (S.beta1 / (k : ℝ) ^ S.rho) * P.domRadius ≤ ε / 2 := by
      have hdiv : 2 * (S.beta1 / (k : ℝ) ^ S.rho) * P.domRadius =
          (4 * S.beta1 * P.domRadius) / (2 * (k : ℝ) ^ S.rho) := by
        field_simp
        ring
      rw [hdiv, div_le_iff₀ (by positivity)]
      linarith
    exact hstep1.trans hstep2

/-- Dual stationarity bound: for $\varepsilon > 0$, $\gamma > 0$, $R > 0$,
$\lambda = \varepsilon / (2R)$, and every $k \ge \max\{K_1(\varepsilon), 1\}$,
$$\frac{1}{\gamma}\left\|y_{k+1/2} - \mathrm{prox}_{\gamma h}(y_{k+1/2} + \gamma \mathcal{A}(x_k))
\right\| \le \varepsilon.$$ -/
theorem dual_stationarity_bound {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 < P.domRadius)
    (hlam : S.lam = ε / (2 * P.domRadius)) {k : ℕ} (hk1 : 1 ≤ k) (hk : S.K1 ε ≤ k) :
    γ⁻¹ * ‖S.yHalf k - P.proxH γ (S.yHalf k + γ • P.A (S.x k))‖ ≤ ε := by
  set y₀ : E₂ := S.yHalf k
  set y' : E₂ := P.proxH γ (y₀ + γ • P.A (S.x k))
  have hy₀ : y₀ ∈ P.domH := S.yHalf_mem_domH hk1
  have hy' : y' ∈ P.domH := P.proxH_mem_domH hγ _
  have hyk : S.y k ∈ P.domH := S.mem_domH hk1
  have hopt1 : P.Fk S.lam (S.beta k) (S.y k) (S.x k) y' ≤
      P.Fk S.lam (S.beta k) (S.y k) (S.x k) y₀ := by
    have h := P.Fk_le_Fk_yUpdate (S.lam_add_beta_pos hk1) (S.y k) (S.x k) hy'
    simpa only [y₀, S.yHalf_def] using h
  have hopt2 : (2 * γ)⁻¹ * ‖y₀ - y'‖ ^ 2 ≤
      P.F (S.x k) y' - (2 * γ)⁻¹ * ‖y' - y₀‖ ^ 2 - P.F (S.x k) y₀ :=
    P.strong_maximality_proxH_step hγ (S.x k) hy₀
  rw [norm_sub_rev y' y₀] at hopt2
  have hcomb : γ⁻¹ * ‖y₀ - y'‖ ^ 2 ≤
      (S.lam / 2) * (‖y'‖ ^ 2 - ‖y₀‖ ^ 2) +
        (S.beta k / 2) * (‖y' - S.y k‖ ^ 2 - ‖y₀ - S.y k‖ ^ 2) := by
    have hsum_inv : (2 * γ)⁻¹ + (2 * γ)⁻¹ = γ⁻¹ := by
      have hne : γ ≠ 0 := hγ.ne'
      field_simp
      ring
    have hFk_diff :
        (P.Fk S.lam (S.beta k) (S.y k) (S.x k) y₀ - P.F (S.x k) y₀) -
          (P.Fk S.lam (S.beta k) (S.y k) (S.x k) y' - P.F (S.x k) y') =
          (S.lam / 2) * (‖y'‖ ^ 2 - ‖y₀‖ ^ 2) +
            (S.beta k / 2) * (‖y' - S.y k‖ ^ 2 - ‖y₀ - S.y k‖ ^ 2) := by
      rw [P.Fk_def, P.Fk_def]
      ring
    have hleft : γ⁻¹ * ‖y₀ - y'‖ ^ 2 =
        (2 * γ)⁻¹ * ‖y₀ - y'‖ ^ 2 + (2 * γ)⁻¹ * ‖y₀ - y'‖ ^ 2 := by
      rw [← add_mul, hsum_inv]
    linarith
  have hsq_diff : ∀ u v : E₂, ‖u‖ ^ 2 - ‖v‖ ^ 2 = ⟪u + v, u - v⟫_ℝ := fun u v ↦ by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  have hterm1 : ‖y'‖ ^ 2 - ‖y₀‖ ^ 2 ≤ ‖y' + y₀‖ * ‖y₀ - y'‖ := by
    rw [hsq_diff y' y₀, ← norm_sub_rev y' y₀]
    exact real_inner_le_norm (y' + y₀) (y' - y₀)
  have hterm2 : ‖y' - S.y k‖ ^ 2 - ‖y₀ - S.y k‖ ^ 2 ≤
      ‖(y' - S.y k) + (y₀ - S.y k)‖ * ‖y₀ - y'‖ := by
    have hsub_eq : (y' - S.y k) - (y₀ - S.y k) = y' - y₀ := by abel
    rw [hsq_diff (y' - S.y k) (y₀ - S.y k), hsub_eq, ← norm_sub_rev y' y₀]
    exact real_inner_le_norm ((y' - S.y k) + (y₀ - S.y k)) (y' - y₀)
  have hlam_half : 0 ≤ S.lam / 2 := by linarith [S.lam_pos]
  have hbeta_half : 0 ≤ S.beta k / 2 := by linarith [S.beta_nonneg hk1]
  have hcs : γ⁻¹ * ‖y₀ - y'‖ ^ 2 ≤
      ((S.lam / 2) * ‖y' + y₀‖ + (S.beta k / 2) * ‖(y' - S.y k) + (y₀ - S.y k)‖) *
        ‖y₀ - y'‖ := by
    have h1 := mul_le_mul_of_nonneg_left hterm1 hlam_half
    have h2 := mul_le_mul_of_nonneg_left hterm2 hbeta_half
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (y₀ - y')) with hzero | hpos
  · rw [← hzero, mul_zero]
    exact hε.le
  · have hcancel : γ⁻¹ * ‖y₀ - y'‖ ≤
        (S.lam / 2) * ‖y' + y₀‖ + (S.beta k / 2) * ‖(y' - S.y k) + (y₀ - S.y k)‖ := by
      have hsq : γ⁻¹ * ‖y₀ - y'‖ ^ 2 = (γ⁻¹ * ‖y₀ - y'‖) * ‖y₀ - y'‖ := by ring
      rw [hsq] at hcs
      exact le_of_mul_le_mul_right hcs hpos
    have hnorm1 : ‖y' + y₀‖ ≤ 2 * P.domRadius := by
      calc ‖y' + y₀‖ ≤ ‖y'‖ + ‖y₀‖ := norm_add_le _ _
        _ ≤ P.domRadius + P.domRadius :=
          add_le_add (P.norm_le_domRadius hy') (P.norm_le_domRadius hy₀)
        _ = 2 * P.domRadius := by ring
    have hnorm2 : ‖(y' - S.y k) + (y₀ - S.y k)‖ ≤ 4 * P.domRadius := by
      calc ‖(y' - S.y k) + (y₀ - S.y k)‖ ≤ ‖y' - S.y k‖ + ‖y₀ - S.y k‖ := norm_add_le _ _
        _ ≤ 2 * P.domRadius + 2 * P.domRadius :=
          add_le_add (P.norm_sub_le_two_mul_domRadius hy' hyk)
            (P.norm_sub_le_two_mul_domRadius hy₀ hyk)
        _ = 4 * P.domRadius := by ring
    have hbound1 : (S.lam / 2) * ‖y' + y₀‖ ≤ S.lam * P.domRadius := by
      calc (S.lam / 2) * ‖y' + y₀‖ ≤ (S.lam / 2) * (2 * P.domRadius) :=
            mul_le_mul_of_nonneg_left hnorm1 hlam_half
        _ = S.lam * P.domRadius := by ring
    have hbound2 : (S.beta k / 2) * ‖(y' - S.y k) + (y₀ - S.y k)‖ ≤
        2 * S.beta k * P.domRadius := by
      calc (S.beta k / 2) * ‖(y' - S.y k) + (y₀ - S.y k)‖
          ≤ (S.beta k / 2) * (4 * P.domRadius) :=
            mul_le_mul_of_nonneg_left hnorm2 hbeta_half
        _ = 2 * S.beta k * P.domRadius := by ring
    have hlamR : S.lam * P.domRadius = ε / 2 := by
      rw [hlam]
      have hRne : P.domRadius ≠ 0 := hR.ne'
      field_simp
    have hbetaR := S.beta_le_quarter_eps_div_domRadius hε hR hk1 hk
    linarith

/-- Monotonicity inversion for the sufficient-decrease weight $t \mapsto \min\{c_\lambda t, c'\} t$
on $[0, +\infty)$. -/
private theorem le_of_min_mul_le {ε t : ℝ} (hε : 0 < ε)
    (hle : min (S.cLam * t) S.cPrime * t ≤ min (S.cLam * ε) S.cPrime * ε) :
    t ≤ ε := by
  by_contra hgt
  push Not at hgt
  have hmin_pos : 0 < min (S.cLam * ε) S.cPrime := lt_min (mul_pos S.cLam_pos hε) S.cPrime_pos
  have hmin_le : min (S.cLam * ε) S.cPrime ≤ min (S.cLam * t) S.cPrime :=
    min_le_min (mul_le_mul_of_nonneg_left hgt.le S.cLam_pos.le) le_rfl
  have hlt1 : min (S.cLam * ε) S.cPrime * ε < min (S.cLam * ε) S.cPrime * t :=
    mul_lt_mul_of_pos_left hgt hmin_pos
  have hle2 : min (S.cLam * ε) S.cPrime * t ≤ min (S.cLam * t) S.cPrime * t :=
    mul_le_mul_of_nonneg_right hmin_le (hε.trans hgt).le
  linarith

/-- Existence of a small Riemannian gradient iterate: when `P.Phi '' P.M` is bounded below, for
every $\varepsilon > 0$ there exists an outer iterate
$\hat{k} \in [\max\{K_1(\varepsilon), 1\},\,\max\{K(\varepsilon), 1\}]$ such that
$\|\mathrm{grad}\,\Phi_{\hat{k}}(x_{\hat{k}})\| \le \varepsilon$. -/
theorem exists_small_rgrad_phiK (hlow : BddBelow (P.Phi '' P.M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ kHat : ℕ, max (S.K1 ε) 1 ≤ kHat ∧ kHat ≤ max (S.KBound ε) 1 ∧
      ‖Optimization.embeddedRGrad P.M (S.phiK kHat) (S.x kHat)‖ ≤ ε := by
  set a : ℕ := max (S.K1 ε) 1
  set b : ℕ := max (S.KBound ε) 1
  have ha : 1 ≤ a := le_max_right _ _
  have hab : a ≤ b := max_le_max (by rw [KBound_def]; exact Nat.le_add_right _ _) le_rfl
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.left_mem_Icc.mpr hab⟩
  have hcard : S.K2 ε ≤ (Finset.Icc a b).card := by
    rw [Nat.card_Icc]
    have hK : S.KBound ε = S.K1 ε + S.K2 ε := S.KBound_def ε
    omega
  set M : ℝ := min (S.cLam * ε) S.cPrime * ε
  have hM_pos : 0 < M := mul_pos (lt_min (mul_pos S.cLam_pos hε) S.cPrime_pos) hε
  have hceil : (S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon) / M ≤ (S.K2 ε : ℝ) := by
    rw [K2_def]
    exact Nat.le_ceil _
  have hnum_le : S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon ≤ ((Finset.Icc a b).card : ℝ) * M := by
    have h1 : (S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon) / M ≤ ((Finset.Icc a b).card : ℝ) :=
      hceil.trans (Nat.cast_le.mpr hcard)
    exact (div_le_iff₀ hM_pos).mp h1
  let g : ℕ → ℝ := fun k ↦
    min (S.cLam * ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖) S.cPrime *
      ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖
  have hsum : ∑ k ∈ Finset.Icc a b, g k ≤ ∑ _k ∈ Finset.Icc a b, M := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (S.sum_sufficient_decrease_le hlow ha hab).trans hnum_le
  have hex : ∃ kHat ∈ Finset.Icc a b, g kHat ≤ M := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _k ∈ Finset.Icc a b, M < ∑ k ∈ Finset.Icc a b, g k :=
      Finset.sum_lt_sum_of_nonempty hne hall
    linarith
  obtain ⟨kHat, hkmem, hgk⟩ := hex
  rw [Finset.mem_Icc] at hkmem
  exact ⟨kHat, hkmem.1, hkmem.2, S.le_of_min_mul_le hε hgk⟩

/-- Iteration complexity for $\varepsilon$-RGS stationarity: when `P.Phi '' P.M` is bounded below,
for $\varepsilon > 0$, $R > 0$, and $\lambda = \varepsilon / (2R)$, there exists an iterate
$\hat{k} \in [\max\{K_1(\varepsilon), 1\},\,\max\{K(\varepsilon), 1\}]$ such that
$\|\mathrm{grad}\,\Phi_{\hat{k}}(x_{\hat{k}})\| \le \varepsilon$ and
$(x_{\hat{k}}, y_{\hat{k}+1/2})$ is an $\varepsilon$-RGS point. -/
theorem theorem_complexity_rgs (hlow : BddBelow (P.Phi '' P.M)) {ε : ℝ} (hε : 0 < ε)
    (hR : 0 < P.domRadius) (hlam : S.lam = ε / (2 * P.domRadius)) :
    ∃ kHat : ℕ, max (S.K1 ε) 1 ≤ kHat ∧ kHat ≤ max (S.KBound ε) 1 ∧
      ‖Optimization.embeddedRGrad P.M (S.phiK kHat) (S.x kHat)‖ ≤ ε ∧
      P.IsEpsRGS ε (S.x kHat) (S.yHalf kHat) := by
  obtain ⟨kHat, hk_lo, hk_hi, hgrad⟩ := S.exists_small_rgrad_phiK hlow hε
  have hk1 : 1 ≤ kHat := (le_max_right _ _).trans hk_lo
  have hkK1 : S.K1 ε ≤ kHat := (le_max_left _ _).trans hk_lo
  refine ⟨kHat, hk_lo, hk_hi, hgrad, ?_⟩
  rw [P.isEpsRGS_def]
  refine ⟨S.mem_M hk1, S.yHalf_mem_domH hk1, fun γ hγ ↦ max_le ?_ ?_⟩
  · rw [← S.rgrad_phiK_eq_rgradXF_yHalf hk1]
    exact hgrad
  · exact S.dual_stationarity_bound hε hγ hR hlam hk1 hkK1

/-- Un-clamped $\varepsilon$-RGS iteration complexity: when `P.Phi '' P.M` is bounded below,
$\varepsilon > 0$, $R > 0$, $\lambda = \varepsilon / (2R)$, and either $\beta_1 > 0$ or
$\Phi_1(x_1) - \Phi^* + \Upsilon > 0$, there exists
$\hat{k} \in [\max\{K_1(\varepsilon), 1\},\,K(\varepsilon)]$ such that
$\|\mathrm{grad}\,\Phi_{\hat{k}}(x_{\hat{k}})\| \le \varepsilon$ and
$(x_{\hat{k}}, y_{\hat{k}+1/2})$ is an $\varepsilon$-RGS point. -/
theorem theorem_complexity_rgs_exact (hlow : BddBelow (P.Phi '' P.M)) {ε : ℝ} (hε : 0 < ε)
    (hR : 0 < P.domRadius) (hlam : S.lam = ε / (2 * P.domRadius))
    (hpos : 0 < S.beta1 ∨ 0 < S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon) :
    ∃ kHat : ℕ, max (S.K1 ε) 1 ≤ kHat ∧ kHat ≤ S.KBound ε ∧
      ‖Optimization.embeddedRGrad P.M (S.phiK kHat) (S.x kHat)‖ ≤ ε ∧
      P.IsEpsRGS ε (S.x kHat) (S.yHalf kHat) := by
  obtain ⟨kHat, hk_lo, hk_hi, hgrad, hrgs⟩ := S.theorem_complexity_rgs hlow hε hR hlam
  rw [max_eq_left (S.one_le_KBound hε hR hpos)] at hk_hi
  exact ⟨kHat, hk_lo, hk_hi, hgrad, hrgs⟩

/-! #### Theorem 3: $\varepsilon$-ROS Iteration Complexity -/

/-- Dual perturbation bound: for every $k \ge 1$, letting
$p_k := \mathrm{prox}_{(\lambda + \beta_k) h^*}(\mathcal{A}(x_k) + \beta_k y_k)$,
$$\|p_k - \mathcal{A}(x_k)\| \le (\lambda + 2 \beta_k) R.$$ -/
theorem norm_proxHConj_sub_A_le {k : ℕ} (hk : 1 ≤ k) :
    ‖P.proxHConj (S.lam + S.beta k) (P.A (S.x k) + S.beta k • S.y k) - P.A (S.x k)‖ ≤
      (S.lam + 2 * S.beta k) * P.domRadius := by
  have hpos : 0 < S.lam + S.beta k := S.lam_add_beta_pos hk
  have hdec := P.yUpdate_eq_sub_proxHConj hpos (S.y k) (S.x k)
  rw [← S.yHalf_def k] at hdec
  have hsmul : (S.lam + S.beta k) • S.yHalf k =
      S.beta k • S.y k + P.A (S.x k) -
        P.proxHConj (S.lam + S.beta k) (P.A (S.x k) + S.beta k • S.y k) := by
    rw [hdec, smul_inv_smul₀ hpos.ne']
  have hdiff :
      P.proxHConj (S.lam + S.beta k) (P.A (S.x k) + S.beta k • S.y k) - P.A (S.x k) =
        S.beta k • S.y k - (S.lam + S.beta k) • S.yHalf k := by
    rw [hsmul]
    abel
  rw [hdiff]
  have hbeta_nn : 0 ≤ S.beta k := S.beta_nonneg hk
  calc ‖S.beta k • S.y k - (S.lam + S.beta k) • S.yHalf k‖
      ≤ ‖S.beta k • S.y k‖ + ‖(S.lam + S.beta k) • S.yHalf k‖ := norm_sub_le _ _
    _ = S.beta k * ‖S.y k‖ + (S.lam + S.beta k) * ‖S.yHalf k‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hbeta_nn, Real.norm_of_nonneg hpos.le]
    _ ≤ S.beta k * P.domRadius + (S.lam + S.beta k) * P.domRadius :=
      add_le_add
        (mul_le_mul_of_nonneg_left (P.norm_le_domRadius (S.mem_domH hk)) hbeta_nn)
        (mul_le_mul_of_nonneg_left (P.norm_le_domRadius (S.yHalf_mem_domH hk)) hpos.le)
    _ = (S.lam + 2 * S.beta k) * P.domRadius := by ring

/-- Point-level $\varepsilon$-ROS certification: for $\varepsilon > 0$, $R > 0$, and
$\lambda = \varepsilon / (2R)$, any iterate $\hat{k} \ge \max\{K_1(\varepsilon), 1\}$ with
$\|\mathrm{grad}\,\Phi_{\hat{k}}(x_{\hat{k}})\| \le \varepsilon$ satisfies that $x_{\hat{k}}$ is
an $\varepsilon$-ROS point. -/
theorem isEpsROS_of_rgrad_le {ε : ℝ} (hε : 0 < ε) (hR : 0 < P.domRadius)
    (hlam : S.lam = ε / (2 * P.domRadius)) {kHat : ℕ} (hk1 : 1 ≤ kHat) (hk : S.K1 ε ≤ kHat)
    (hgrad : ‖Optimization.embeddedRGrad P.M (S.phiK kHat) (S.x kHat)‖ ≤ ε) :
    P.IsEpsROS ε (S.x kHat) := by
  set pHat : E₂ := P.proxHConj (S.lam + S.beta kHat) (P.A (S.x kHat) + S.beta kHat • S.y kHat)
  have hu : S.yHalf kHat ∈ TauCeti.subdifferential (innerₗ E₂) P.hConj pHat := by
    rw [S.yHalf_def]
    exact P.yUpdate_mem_subdifferential_hConj (S.lam_add_beta_pos hk1) (S.y kHat) (S.x kHat)
  have hgrad' :
      ‖Optimization.embeddedRGrad P.M P.f (S.x kHat) +
        (Optimization.embeddedTangentSubspace P.M (S.x kHat)).starProjection
          ((fderiv ℝ P.A (S.x kHat)).adjoint (S.yHalf kHat))‖ ≤ ε := by
    rw [← P.rgradXF_eq (S.x kHat) (S.yHalf kHat), ← S.rgrad_phiK_eq_rgradXF_yHalf hk1]
    exact hgrad
  have hp : ‖pHat - P.A (S.x kHat)‖ ≤ ε := by
    have h1 := S.norm_proxHConj_sub_A_le hk1
    have hlamR : S.lam * P.domRadius = ε / 2 := by
      rw [hlam]
      have hRne : P.domRadius ≠ 0 := hR.ne'
      field_simp
    have hbetaR := S.beta_le_quarter_eps_div_domRadius hε hR hk1 hk
    linarith
  exact P.isEpsROS_of_subgradient (S.mem_M hk1) hu hgrad' hp

/-- Simultaneous $\varepsilon$-RGS and $\varepsilon$-ROS iteration complexity: when
`P.Phi '' P.M` is bounded below, for $\varepsilon > 0$, $R > 0$, and
$\lambda = \varepsilon / (2R)$, there exists an iterate
$\hat{k} \in [\max\{K_1(\varepsilon), 1\},\,\max\{K(\varepsilon), 1\}]$ such that
$(x_{\hat{k}}, y_{\hat{k}+1/2})$ is an $\varepsilon$-RGS point and $x_{\hat{k}}$ is an
$\varepsilon$-ROS point. -/
theorem theorem_complexity_ros (hlow : BddBelow (P.Phi '' P.M)) {ε : ℝ} (hε : 0 < ε)
    (hR : 0 < P.domRadius) (hlam : S.lam = ε / (2 * P.domRadius)) :
    ∃ kHat : ℕ, max (S.K1 ε) 1 ≤ kHat ∧ kHat ≤ max (S.KBound ε) 1 ∧
      P.IsEpsRGS ε (S.x kHat) (S.yHalf kHat) ∧ P.IsEpsROS ε (S.x kHat) := by
  obtain ⟨kHat, hk_lo, hk_hi, hgrad, hrgs⟩ := S.theorem_complexity_rgs hlow hε hR hlam
  have hk1 : 1 ≤ kHat := (le_max_right _ _).trans hk_lo
  have hkK1 : S.K1 ε ≤ kHat := (le_max_left _ _).trans hk_lo
  exact ⟨kHat, hk_lo, hk_hi, hrgs, S.isEpsROS_of_rgrad_le hε hR hlam hk1 hkK1 hgrad⟩

/-- Un-clamped simultaneous $\varepsilon$-RGS and $\varepsilon$-ROS iteration complexity: when
`P.Phi '' P.M` is bounded below, $\varepsilon > 0$, $R > 0$, $\lambda = \varepsilon / (2R)$, and
either $\beta_1 > 0$ or $\Phi_1(x_1) - \Phi^* + \Upsilon > 0$, there exists
$\hat{k} \in [\max\{K_1(\varepsilon), 1\},\,K(\varepsilon)]$ certifying both $\varepsilon$-RGS
and $\varepsilon$-ROS stationarity. -/
theorem theorem_complexity_ros_exact (hlow : BddBelow (P.Phi '' P.M)) {ε : ℝ} (hε : 0 < ε)
    (hR : 0 < P.domRadius) (hlam : S.lam = ε / (2 * P.domRadius))
    (hpos : 0 < S.beta1 ∨ 0 < S.phiK 1 (S.x 1) - P.PhiStar + S.upsilon) :
    ∃ kHat : ℕ, max (S.K1 ε) 1 ≤ kHat ∧ kHat ≤ S.KBound ε ∧
      P.IsEpsRGS ε (S.x kHat) (S.yHalf kHat) ∧ P.IsEpsROS ε (S.x kHat) := by
  obtain ⟨kHat, hk_lo, hk_hi, hrgs, hros⟩ := S.theorem_complexity_ros hlow hε hR hlam
  rw [max_eq_left (S.one_le_KBound hε hR hpos)] at hk_hi
  exact ⟨kHat, hk_lo, hk_hi, hrgs, hros⟩

end RADASequence

end Papers.arxiv_2409_19588

end
