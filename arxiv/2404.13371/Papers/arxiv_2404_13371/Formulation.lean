module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Yi-Shan Wong, "On
   Risk-Sensitive Decision Making Under Uncertainty", arXiv:2404.13371,
   https://arxiv.org/abs/2404.13371v1, DOI: https://doi.org/10.23919/ACC63710.2025.11108105.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh and Yi-Shan Wong, "On Risk-Sensitive Decision Making Under Uncertainty",
arXiv:2404.13371 (v1), https://arxiv.org/abs/2404.13371v1, DOI:
https://doi.org/10.23919/ACC63710.2025.11108105. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2404_13371/README.md.
-/

public import PaperLib.Probability.Finance.KellyPortfolio.Optimality
public import Mathlib.Probability.Moments.Variance

/-!
# Problem Formulation and Equivalent Objective (`arXiv:2404.13371`)

This module formalizes Section II and Lemma 3.1 of Chung-Han Hsieh and Yi-Shan Wong,
*"On Risk-Sensitive Decision Making Under Uncertainty"* (`arXiv:2404.13371v1`):

1. **Simplex allocation weights and linear feedback policy**:
   - `isProbDist_iff_nonneg_and_dotProduct_one`, `dotProduct_one_eq_one_of_isProbDist`,
     `mem_stdSimplex_weights_iff_isProbDist`, `isProbDist_single`, and
     `convex_setOf_isProbDist_fin`: characterization and convexity of the unit simplex
     $\mathcal{K} = \{K \in \mathbb{R}^m : K_i \ge 0,\; K^\top \mathbf{1} = 1\}$ via
     `ProbabilityTheory.IsProbDist` and `Convexity.StdSimplex ℝ (Fin m)`.
   - `feedbackControl` and `sum_feedbackControl_eq_of_isProbDist`: linear feedback control
     $u_i(k) = K_i V(k)$ and capital conservation $\sum_{i=1}^m u_i(k) = V(k)$.

2. **Compounded asset returns, account value dynamics, and $L^2$ log-return bounds**:
   - `compoundedReturn`, `dotProduct_compoundedReturn_eq_portfolioGrossReturn`,
     `compoundedReturn_nonneg`, `compoundedReturn_pos`, `pow_le_compoundedReturn`,
     `compoundedReturn_le_pow`, and `dotProduct_compoundedReturn_pos_of_isProbDist`: multi-stage
     compounded gross return $\mathcal{R}_{n,i} = \prod_{k=0}^{n-1} (1 + X_i(k))$.
   - `aemeasurable_compoundedReturn`, `aemeasurable_dotProduct_compoundedReturn`,
     `exists_pos_ae_bounds_compoundedReturn`, `memLp_log_dotProduct_compoundedReturn`,
     `integrable_log_dotProduct_compoundedReturn`, and
     `integrable_sq_log_dotProduct_compoundedReturn`: measurability, uniform almost-everywhere
     positive bounds, and $L^2$ / $L^1$ integrability of $\log \langle K, \mathcal{R}_n \rangle$
     under bounded per-stage payoffs with $X_{\min,i} > -1$.
   - `accountValue`, `accountValue_zero`, `accountValue_div_initial`, and `accountValue_pos`:
     stage-$n$ account value $V(n; K) = \langle K, \mathcal{R}_n \rangle V_0$.

3. **Risk-sensitive objective, second-moment expansion, and classical Kelly reduction**:
   - `riskSensitiveObjective`, `riskSensitiveObjective_eq_of_pos_initial`, and
     `riskSensitiveObjective_congr_initial`: the variance-regularized logarithmic growth
     objective $U_n^\rho(K; X)$ and initial-wealth invariance for $V_0 > 0$.
   - `riskSensitiveObjective_zero`, `concaveOn_riskSensitiveObjective_zero`, and
     `concaveOn_stdSimplex_riskSensitiveObjective_zero`: reduction at $\rho = 0$ to $(1 / n)$ times
     `ProbabilityTheory.expectedLogGrowth` and concavity on the simplex.
   - `riskSensitiveObjective_eq_integral_sub_sq` and
     `riskSensitiveObjective_eq_integral_sub_sq_of_bounded`: second-moment reformulation of
     $U_n^\rho(K; X)$ separating $\mathbb{E}[\log \langle K, \mathcal{R}_n \rangle]$,
     $\mathbb{E}[(\log \langle K, \mathcal{R}_n \rangle)^2]$, and
     $(\mathbb{E}[\log \langle K, \mathcal{R}_n \rangle])^2$.
   - `IsRiskSensitiveOptimal` and `exists_nontrivial_riskSensitiveProblem_witness`: global simplex
     optimality predicate and concrete two-asset multi-stage witness.

## Main declarations

* `Papers.arxiv_2404_13371.isProbDist_iff_nonneg_and_dotProduct_one`
* `Papers.arxiv_2404_13371.isProbDist_single`,
  `Papers.arxiv_2404_13371.convex_setOf_isProbDist_fin`
* `Papers.arxiv_2404_13371.feedbackControl`,
  `Papers.arxiv_2404_13371.sum_feedbackControl_eq_of_isProbDist`
* `Papers.arxiv_2404_13371.compoundedReturn`, `Papers.arxiv_2404_13371.accountValue`
* `Papers.arxiv_2404_13371.memLp_log_dotProduct_compoundedReturn`
* `Papers.arxiv_2404_13371.riskSensitiveObjective`,
  `Papers.arxiv_2404_13371.riskSensitiveObjective_zero`,
  `Papers.arxiv_2404_13371.concaveOn_riskSensitiveObjective_zero`
* `Papers.arxiv_2404_13371.riskSensitiveObjective_eq_integral_sub_sq`,
  `Papers.arxiv_2404_13371.riskSensitiveObjective_eq_integral_sub_sq_of_bounded`
* `Papers.arxiv_2404_13371.IsRiskSensitiveOptimal`,
  `Papers.arxiv_2404_13371.exists_nontrivial_riskSensitiveProblem_witness`

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.13371v1`):
* Subsection II-B (Linear Decision Policy):
  `isProbDist_iff_nonneg_and_dotProduct_one`, `dotProduct_one_eq_one_of_isProbDist`,
  `mem_stdSimplex_weights_iff_isProbDist`, `isProbDist_single`, `convex_setOf_isProbDist_fin`,
  `feedbackControl`, `sum_feedbackControl`, `sum_feedbackControl_eq_of_isProbDist`.
* Subsection II-C (Value Dynamics):
  `compoundedReturn`, `dotProduct_compoundedReturn_eq_portfolioGrossReturn`,
  `compoundedReturn_nonneg`, `compoundedReturn_pos`, `pow_le_compoundedReturn`,
  `compoundedReturn_le_pow`, `dotProduct_compoundedReturn_pos_of_isProbDist`,
  `aemeasurable_compoundedReturn`, `aemeasurable_dotProduct_compoundedReturn`,
  `exists_pos_ae_bounds_compoundedReturn`, `memLp_log_dotProduct_compoundedReturn`,
  `integrable_log_dotProduct_compoundedReturn`, `integrable_sq_log_dotProduct_compoundedReturn`,
  `accountValue`, `accountValue_zero`, `accountValue_div_initial`, `accountValue_pos`.
* Subsection II-D (`\label{eq: risk-sensitive objective}`, and closing remark on $\rho = 0$):
  `riskSensitiveObjective`, `riskSensitiveObjective_eq_of_pos_initial`,
  `riskSensitiveObjective_congr_initial`, `riskSensitiveObjective_zero`,
  `concaveOn_riskSensitiveObjective_zero`, `concaveOn_stdSimplex_riskSensitiveObjective_zero`,
  `IsRiskSensitiveOptimal`.
* Section III, Lemma 3.1 (`\label{lemma: equivalent risk-sensitive problem}`, lines 241–263):
  `riskSensitiveObjective_eq_integral_sub_sq`,
  `riskSensitiveObjective_eq_integral_sub_sq_of_bounded`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2404_13371

/-! ### Simplex allocation weights and linear feedback policy -/

section LinearPolicy

variable {m : ℕ}

/-- A feedback gain vector $K : \mathrm{Fin}\,m \to \mathbb{R}$ belongs to the unit simplex
(`ProbabilityTheory.IsProbDist K`) if and only if all coordinates are nonnegative and
$K^\top \mathbf{1} = K \mathbin{\cdot_v} \mathbf{1} = 1$. -/
theorem isProbDist_iff_nonneg_and_dotProduct_one {K : Fin m → ℝ} :
    IsProbDist K ↔ (∀ i, 0 ≤ K i) ∧ K ⬝ᵥ 1 = 1 := by
  rw [isProbDist_iff, dotProduct_one]

/-- Every simplex feedback gain vector $K : \mathrm{Fin}\,m \to \mathbb{R}$ satisfies the inner
product normalization $K \mathbin{\cdot_v} \mathbf{1} = 1$. -/
lemma dotProduct_one_eq_one_of_isProbDist {K : Fin m → ℝ} (hK : IsProbDist K) :
    K ⬝ᵥ 1 = 1 :=
  (isProbDist_iff_nonneg_and_dotProduct_one.mp hK).2

/-- Bridge identifying membership in the weight-vector range of `Convexity.StdSimplex ℝ (Fin m)`
with `ProbabilityTheory.IsProbDist`. -/
theorem mem_stdSimplex_weights_iff_isProbDist {K : Fin m → ℝ} :
    K ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑s.weights) ↔ IsProbDist K :=
  isProbDist_iff_mem_stdSimplex.symm

/-- Each standard basis vector $e_i = \mathrm{Pi.single}\,i\,1$ belongs to the unit simplex
`ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_single (i : Fin m) : IsProbDist (Pi.single i (1 : ℝ)) := by
  rw [isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  · simp

/-- The unit simplex `{K : Fin m → ℝ | IsProbDist K}` is convex. -/
theorem convex_setOf_isProbDist_fin : Convex ℝ {K : Fin m → ℝ | IsProbDist K} :=
  convex_setOf_isProbDist

/-- Linear feedback control policy $u_i = K_i V$ allocating fraction $K_i$ of current account value
$V \in \mathbb{R}$ to alternative $i \in \mathrm{Fin}\,m$. -/
def feedbackControl (K : Fin m → ℝ) (V : ℝ) (i : Fin m) : ℝ := K i * V

/-- Functional definitional identity for `feedbackControl`. -/
lemma feedbackControl_def (K : Fin m → ℝ) (V : ℝ) :
    feedbackControl K V = fun i ↦ K i * V := rfl

/-- Componentwise evaluation of `feedbackControl`. -/
@[simp, grind =]
lemma feedbackControl_apply (K : Fin m → ℝ) (V : ℝ) (i : Fin m) :
    feedbackControl K V i = K i * V := rfl

/-- Summing `feedbackControl K V` across all alternatives factors out the current account value
$V$. -/
lemma sum_feedbackControl (K : Fin m → ℝ) (V : ℝ) :
    ∑ i, feedbackControl K V i = (∑ i, K i) * V := by
  simp [← Finset.sum_mul]

/-- When $K$ lies in the unit simplex (`ProbabilityTheory.IsProbDist K`), the total allocated
control $\sum_{i=1}^m K_i V$ equals the account value $V$. -/
theorem sum_feedbackControl_eq_of_isProbDist {K : Fin m → ℝ} (hK : IsProbDist K) (V : ℝ) :
    ∑ i, feedbackControl K V i = V := by
  rw [sum_feedbackControl, hK.sum_eq_one, one_mul]

end LinearPolicy

/-! ### Compounded return vector, measurability, bounds, and value dynamics -/

section ValueDynamics

variable {Ω : Type*} {m : ℕ}

/-- Multi-stage compounded gross return $\mathcal{R}_{n,i}(\omega) = \prod_{k=0}^{n-1} (1 + X_i(k))$
of alternative $i \in \mathrm{Fin}\,m$ over $n$ stages at sample point $\omega \in \Omega$. -/
def compoundedReturn (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) (ω : Ω) (i : Fin m) : ℝ :=
  ∏ k ∈ Finset.range n, (1 + X k ω i)

/-- Vector-level definitional identity for `compoundedReturn`. -/
lemma compoundedReturn_def (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) (ω : Ω) :
    compoundedReturn X n ω = fun i ↦ ∏ k ∈ Finset.range n, (1 + X k ω i) := rfl

/-- Componentwise evaluation of `compoundedReturn`. -/
@[simp, grind =]
lemma compoundedReturn_apply (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) (ω : Ω) (i : Fin m) :
    compoundedReturn X n ω i = ∏ k ∈ Finset.range n, (1 + X k ω i) := rfl

/-- Over $0$ stages, the compounded return vector `compoundedReturn X 0 ω` equals the all-ones
vector `1`. -/
@[simp]
lemma compoundedReturn_zero (X : ℕ → Ω → Fin m → ℝ) (ω : Ω) :
    compoundedReturn X 0 ω = 1 := by
  ext i
  simp

/-- Single-step multiplicative recursion for `compoundedReturn` at stage $n + 1$. -/
lemma compoundedReturn_succ (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) (ω : Ω) (i : Fin m) :
    compoundedReturn X (n + 1) ω i = compoundedReturn X n ω i * (1 + X n ω i) :=
  Finset.prod_range_succ (fun k ↦ 1 + X k ω i) n

/-- Over a single stage ($n = 1$), `compoundedReturn X 1 ω i` equals $1 + X_i(0, \omega)$. -/
lemma compoundedReturn_one (X : ℕ → Ω → Fin m → ℝ) (ω : Ω) (i : Fin m) :
    compoundedReturn X 1 ω i = 1 + X 0 ω i :=
  Finset.prod_range_one (fun k ↦ 1 + X k ω i)

/-- The inner product $\langle K, \mathcal{R}_n(\omega) \rangle$ coincides with
`ProbabilityTheory.portfolioGrossReturn` applied to the $n$-stage compounded asset returns. -/
lemma dotProduct_compoundedReturn_eq_portfolioGrossReturn (K : Fin m → ℝ)
    (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) (ω : Ω) :
    K ⬝ᵥ compoundedReturn X n ω =
      portfolioGrossReturn K (fun i ω' ↦ compoundedReturn X n ω' i) ω := by
  rw [portfolioGrossReturn_apply]
  rfl

/-- If every per-stage payoff satisfies $X_i(k, \omega) \ge -1$ for $k < n$, then the $n$-stage
compounded return $\mathcal{R}_{n,i}(\omega)$ is nonnegative. -/
theorem compoundedReturn_nonneg {X : ℕ → Ω → Fin m → ℝ} {n : ℕ} {ω : Ω} {i : Fin m}
    (hX : ∀ k < n, -1 ≤ X k ω i) :
    0 ≤ compoundedReturn X n ω i :=
  Finset.prod_nonneg fun k hk ↦ by linarith [hX k (Finset.mem_range.mp hk)]

/-- If every per-stage payoff satisfies $X_i(k, \omega) > -1$ for $k < n$, then the $n$-stage
compounded return $\mathcal{R}_{n,i}(\omega)$ is strictly positive. -/
theorem compoundedReturn_pos {X : ℕ → Ω → Fin m → ℝ} {n : ℕ} {ω : Ω} {i : Fin m}
    (hX : ∀ k < n, -1 < X k ω i) :
    0 < compoundedReturn X n ω i :=
  Finset.prod_pos fun k hk ↦ by linarith [hX k (Finset.mem_range.mp hk)]

/-- Componentwise lower bound $(1 + X_{\min,i})^n \le \mathcal{R}_{n,i}(\omega)$ when
$-1 < X_{\min,i} \le X_i(k, \omega)$ for all $k < n$. -/
theorem pow_le_compoundedReturn {X : ℕ → Ω → Fin m → ℝ} {Xmin : Fin m → ℝ} {n : ℕ} {ω : Ω}
    {i : Fin m} (hX : ∀ k < n, -1 < Xmin i ∧ Xmin i ≤ X k ω i) :
    (1 + Xmin i) ^ n ≤ compoundedReturn X n ω i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := hX n (Nat.lt_succ_self n)
    have hlow : ∀ k < n, -1 ≤ X k ω i := fun k hk ↦ by
      linarith [(hX k (Nat.lt_succ_of_lt hk)).1, (hX k (Nat.lt_succ_of_lt hk)).2]
    rw [pow_succ, compoundedReturn_succ]
    exact mul_le_mul (ih fun k hk ↦ hX k (Nat.lt_succ_of_lt hk)) (by linarith [hn.2])
      (by linarith [hn.1]) (compoundedReturn_nonneg hlow)

/-- Componentwise upper bound $\mathcal{R}_{n,i}(\omega) \le (1 + X_{\max,i})^n$ when
$-1 \le X_i(k, \omega) \le X_{\max,i}$ for all $k < n$. -/
theorem compoundedReturn_le_pow {X : ℕ → Ω → Fin m → ℝ} {Xmax : Fin m → ℝ} {n : ℕ} {ω : Ω}
    {i : Fin m} (hX : ∀ k < n, -1 ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    compoundedReturn X n ω i ≤ (1 + Xmax i) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := hX n (Nat.lt_succ_self n)
    have hprev := ih fun k hk ↦ hX k (Nat.lt_succ_of_lt hk)
    have hnn : 0 ≤ compoundedReturn X n ω i :=
      compoundedReturn_nonneg fun k hk ↦ (hX k (Nat.lt_succ_of_lt hk)).1
    rw [pow_succ, compoundedReturn_succ]
    exact mul_le_mul hprev (by linarith [hn.2]) (by linarith [hn.1]) (hnn.trans hprev)

/-- For any simplex gain vector $K$ (`ProbabilityTheory.IsProbDist K`), if every alternative has
per-stage payoff strictly above $-1$ for $k < n$, then the total compounded gross return
$\langle K, \mathcal{R}_n(\omega) \rangle$ is strictly positive. -/
theorem dotProduct_compoundedReturn_pos_of_isProbDist {K : Fin m → ℝ} (hK : IsProbDist K)
    {X : ℕ → Ω → Fin m → ℝ} {n : ℕ} {ω : Ω} (hX : ∀ i, ∀ k < n, -1 < X k ω i) :
    0 < K ⬝ᵥ compoundedReturn X n ω := by
  rw [dotProduct_compoundedReturn_eq_portfolioGrossReturn]
  exact portfolioGrossReturn_pos hK fun i ↦ compoundedReturn_pos (hX i)

/-- Accumulated account value $V(n; K) = \langle K, \mathcal{R}_n \rangle V_0$ after $n$ stages
starting from initial wealth $V_0 \in \mathbb{R}$ under feedback gain $K$. -/
def accountValue (V₀ : ℝ) (K : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (K ⬝ᵥ compoundedReturn X n ω) * V₀

/-- Functional definitional identity for `accountValue`. -/
lemma accountValue_def (V₀ : ℝ) (K : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) :
    accountValue V₀ K X n = fun ω ↦ (K ⬝ᵥ compoundedReturn X n ω) * V₀ := rfl

/-- Pointwise evaluation of `accountValue`. -/
@[simp, grind =]
lemma accountValue_apply (V₀ : ℝ) (K : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) (ω : Ω) :
    accountValue V₀ K X n ω = (K ⬝ᵥ compoundedReturn X n ω) * V₀ := rfl

/-- At stage $n = 0$, the account value equals the initial wealth $V_0$ for any simplex gain vector
$K$. -/
theorem accountValue_zero {K : Fin m → ℝ} (hK : IsProbDist K) (V₀ : ℝ)
    (X : ℕ → Ω → Fin m → ℝ) (ω : Ω) :
    accountValue V₀ K X 0 ω = V₀ := by
  rw [accountValue_apply, compoundedReturn_zero, dotProduct_one_eq_one_of_isProbDist hK, one_mul]

/-- Dividing `accountValue V₀ K X n ω` by a nonzero initial wealth $V_0$ recovers the portfolio
compounded gross return $\langle K, \mathcal{R}_n(\omega) \rangle$. -/
lemma accountValue_div_initial {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (K : Fin m → ℝ)
    (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) (ω : Ω) :
    accountValue V₀ K X n ω / V₀ = K ⬝ᵥ compoundedReturn X n ω := by
  rw [accountValue_apply, mul_div_cancel_right₀ _ hV₀]

/-- Starting from strictly positive initial wealth $V_0 > 0$ under a simplex gain vector $K$, if
all per-stage payoffs strictly exceed $-1$, then `accountValue V₀ K X n ω` is strictly positive. -/
theorem accountValue_pos {V₀ : ℝ} (hV₀ : 0 < V₀) {K : Fin m → ℝ} (hK : IsProbDist K)
    {X : ℕ → Ω → Fin m → ℝ} {n : ℕ} {ω : Ω} (hX : ∀ i, ∀ k < n, -1 < X k ω i) :
    0 < accountValue V₀ K X n ω :=
  mul_pos (dotProduct_compoundedReturn_pos_of_isProbDist hK hX) hV₀

end ValueDynamics

section MeasurabilityAndIntegrability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

/-- If $X_i(k)$ is $P$-almost everywhere measurable for each stage $k < n$, then the $n$-stage
compounded return $\mathcal{R}_{n,i}$ is $P$-almost everywhere measurable. -/
theorem aemeasurable_compoundedReturn {X : ℕ → Ω → Fin m → ℝ} {n : ℕ} {i : Fin m}
    (hX : ∀ k < n, AEMeasurable (fun ω ↦ X k ω i) P) :
    AEMeasurable (fun ω ↦ compoundedReturn X n ω i) P := by
  induction n with
  | zero =>
    simp [aemeasurable_const]
  | succ n ih =>
    simp_rw [compoundedReturn_succ]
    exact (ih fun k hk ↦ hX k (Nat.lt_succ_of_lt hk)).mul
      (aemeasurable_const.add (hX n (Nat.lt_succ_self n)))

/-- If $X_i(k)$ is $P$-almost everywhere measurable for all $k < n$ and $i \in \mathrm{Fin}\,m$,
then the portfolio compounded return $\omega \mapsto \langle K, \mathcal{R}_n(\omega) \rangle$ is
$P$-almost everywhere measurable for every $K : \mathrm{Fin}\,m \to \mathbb{R}$. -/
theorem aemeasurable_dotProduct_compoundedReturn {X : ℕ → Ω → Fin m → ℝ} {n : ℕ} (K : Fin m → ℝ)
    (hX : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P) :
    AEMeasurable (fun ω ↦ K ⬝ᵥ compoundedReturn X n ω) P := by
  change AEMeasurable (fun ω ↦ ∑ i : Fin m, K i * compoundedReturn X n ω i) P
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (aemeasurable_compoundedReturn fun k hk ↦ hX k hk i).const_mul (K i)

private lemma ae_forall_lt_fin {Q : ℕ → Fin m → Ω → Prop} {n : ℕ}
    (h : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Q k i ω) :
    ∀ᵐ ω ∂P, ∀ k < n, ∀ i, Q k i ω := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun _ k hk ↦ absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    have hn : ∀ᵐ ω ∂P, ∀ i, Q n i ω := eventually_all.mpr (h n (Nat.lt_succ_self n))
    filter_upwards [ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), hn] with ω hlt heq k hk i
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
    · exact hlt k hkn i
    · exact heq i

/-- Uniform almost everywhere positive lower and upper bounds on all asset compounded returns
$\mathcal{R}_{n,i}$ and on the portfolio compounded return $\langle K, \mathcal{R}_n \rangle$ when
$K$ is a simplex gain vector and per-stage payoffs satisfy
$-1 < X_{\min,i} \le X_i(k) \le X_{\max,i}$ almost everywhere. -/
theorem exists_pos_ae_bounds_compoundedReturn {K : Fin m → ℝ} (hK : IsProbDist K)
    {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
      ∀ᵐ ω ∂P, (∀ i, c ≤ compoundedReturn X n ω i ∧ compoundedReturn X n ω i ≤ M) ∧
        c ≤ K ⬝ᵥ compoundedReturn X n ω ∧ K ⬝ᵥ compoundedReturn X n ω ≤ M := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    have : Nonempty (Fin m) := hK.nonempty
    exact Finset.univ_nonempty
  let c : ℝ := Finset.univ.inf' hne fun i ↦ (1 + Xmin i) ^ n
  let M : ℝ := max c (Finset.univ.sup' hne fun i ↦ (1 + Xmax i) ^ n)
  have hc_pos : 0 < c :=
    (Finset.lt_inf'_iff hne).mpr fun i _ ↦ pow_pos (by linarith [hXmin i]) n
  refine ⟨c, M, hc_pos, le_max_left _ _, ?_⟩
  filter_upwards [ae_forall_lt_fin hX] with ω hω
  have hi_bounds : ∀ i, c ≤ compoundedReturn X n ω i ∧ compoundedReturn X n ω i ≤ M := fun i ↦ by
    have hlow : c ≤ compoundedReturn X n ω i :=
      (Finset.inf'_le (fun j ↦ (1 + Xmin j) ^ n) (Finset.mem_univ i)).trans
        (pow_le_compoundedReturn fun k hk ↦ ⟨hXmin i, (hω k hk i).1⟩)
    have hupp : compoundedReturn X n ω i ≤ M :=
      (compoundedReturn_le_pow fun k hk ↦
        ⟨(hXmin i).le.trans (hω k hk i).1, (hω k hk i).2⟩).trans
        ((Finset.le_sup' (fun j ↦ (1 + Xmax j) ^ n) (Finset.mem_univ i)).trans (le_max_right _ _))
    exact ⟨hlow, hupp⟩
  refine ⟨hi_bounds, ?_, ?_⟩
  · calc c = (∑ i, K i) * c := by rw [hK.sum_eq_one, one_mul]
      _ = ∑ i, K i * c := Finset.sum_mul _ _ _
      _ ≤ ∑ i, K i * compoundedReturn X n ω i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hi_bounds i).1 (hK.nonneg i)
      _ = K ⬝ᵥ compoundedReturn X n ω := rfl
  · calc K ⬝ᵥ compoundedReturn X n ω
        = ∑ i, K i * compoundedReturn X n ω i := rfl
      _ ≤ ∑ i, K i * M :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hi_bounds i).2 (hK.nonneg i)
      _ = (∑ i, K i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hK.sum_eq_one, one_mul]

/-- Under a finite measure $P$, if $K$ is a simplex gain vector and the per-stage payoffs are
$P$-almost everywhere measurable and bounded in $[X_{\min,i}, X_{\max,i}]$ with $X_{\min,i} > -1$,
then $\log \langle K, \mathcal{R}_n \rangle$ belongs to $L^2(P)$. -/
theorem memLp_log_dotProduct_compoundedReturn [IsFiniteMeasure P] {K : Fin m → ℝ}
    (hK : IsProbDist K) {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    MemLp (fun ω ↦ Real.log (K ⬝ᵥ compoundedReturn X n ω)) 2 P := by
  obtain ⟨c, M, hc_pos, _, hbounds⟩ := exists_pos_ae_bounds_compoundedReturn hK hXmin hX
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.log (K ⬝ᵥ compoundedReturn X n ω)) P :=
    (Real.measurable_log.comp_aemeasurable
      (aemeasurable_dotProduct_compoundedReturn K hXm)).aestronglyMeasurable
  refine MemLp.of_bound hmeas (max |Real.log c| |Real.log M|) ?_
  filter_upwards [hbounds] with ω ⟨_, hc_le, hle_M⟩
  have hy_pos : 0 < K ⬝ᵥ compoundedReturn X n ω := hc_pos.trans_le hc_le
  have hlog_low : Real.log c ≤ Real.log (K ⬝ᵥ compoundedReturn X n ω) :=
    Real.log_le_log hc_pos hc_le
  have hlog_upp : Real.log (K ⬝ᵥ compoundedReturn X n ω) ≤ Real.log M :=
    Real.log_le_log hy_pos hle_M
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|]
  · linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]

/-- Under a finite measure $P$, if $K$ is a simplex gain vector and the per-stage payoffs are
$P$-almost everywhere measurable and bounded in $[X_{\min,i}, X_{\max,i}]$ with $X_{\min,i} > -1$,
then $\log \langle K, \mathcal{R}_n \rangle$ is Bochner integrable. -/
theorem integrable_log_dotProduct_compoundedReturn [IsFiniteMeasure P] {K : Fin m → ℝ}
    (hK : IsProbDist K) {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    Integrable (fun ω ↦ Real.log (K ⬝ᵥ compoundedReturn X n ω)) P :=
  (memLp_log_dotProduct_compoundedReturn hK hXm hXmin hX).integrable one_le_two

/-- Under a finite measure $P$, if $K$ is a simplex gain vector and the per-stage payoffs are
$P$-almost everywhere measurable and bounded in $[X_{\min,i}, X_{\max,i}]$ with $X_{\min,i} > -1$,
then $(\log \langle K, \mathcal{R}_n \rangle)^2$ is Bochner integrable. -/
theorem integrable_sq_log_dotProduct_compoundedReturn [IsFiniteMeasure P] {K : Fin m → ℝ}
    (hK : IsProbDist K) {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    Integrable (fun ω ↦ (Real.log (K ⬝ᵥ compoundedReturn X n ω)) ^ 2) P :=
  (memLp_log_dotProduct_compoundedReturn hK hXm hXmin hX).integrable_sq

end MeasurabilityAndIntegrability

/-! ### Risk-sensitive objective function, second-moment expansion, and Kelly reduction -/

section RiskSensitiveObjective

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- Multi-stage risk-sensitive objective function
$$U_n^\rho(K; X) = \frac{1}{n} \int_\Omega \log\frac{V(n; K)}{V_0}\,\mathrm{d}P
  - \frac{\rho}{2n^2}\,\mathrm{var}_{P}\!\left(\log\frac{V(n; K)}{V_0}\right)$$
for initial wealth $V_0$, risk-aversion parameter $\rho \in \mathbb{R}$, decision horizon
$n \in \mathbb{N}$, feedback gain $K : \mathrm{Fin}\,m \to \mathbb{R}$, and payoff process $X$. -/
noncomputable def riskSensitiveObjective (P : Measure Ω) (V₀ ρ : ℝ) (n : ℕ)
    (K : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) : ℝ :=
  (1 / (n : ℝ)) * (∫ ω, Real.log (accountValue V₀ K X n ω / V₀) ∂P) -
    (ρ / (2 * (n : ℝ) ^ 2)) *
      variance (fun ω ↦ Real.log (accountValue V₀ K X n ω / V₀)) P

/-- Definitional formula for `riskSensitiveObjective`. -/
lemma riskSensitiveObjective_def (P : Measure Ω) (V₀ ρ : ℝ) (n : ℕ)
    (K : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) :
    riskSensitiveObjective P V₀ ρ n K X =
      (1 / (n : ℝ)) * (∫ ω, Real.log (accountValue V₀ K X n ω / V₀) ∂P) -
        (ρ / (2 * (n : ℝ) ^ 2)) *
          variance (fun ω ↦ Real.log (accountValue V₀ K X n ω / V₀)) P := rfl

/-- For strictly positive initial wealth $V_0 > 0$, the ratio $V(n; K) / V_0$ cancels $V_0$ and
`riskSensitiveObjective` depends only on the compounded gross return
$\langle K, \mathcal{R}_n \rangle$. -/
theorem riskSensitiveObjective_eq_of_pos_initial (P : Measure Ω) {V₀ : ℝ} (hV₀ : 0 < V₀)
    (ρ : ℝ) (n : ℕ) (K : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) :
    riskSensitiveObjective P V₀ ρ n K X =
      (1 / (n : ℝ)) * (∫ ω, Real.log (K ⬝ᵥ compoundedReturn X n ω) ∂P) -
        (ρ / (2 * (n : ℝ) ^ 2)) *
          variance (fun ω ↦ Real.log (K ⬝ᵥ compoundedReturn X n ω)) P := by
  simp_rw [riskSensitiveObjective_def, accountValue_div_initial hV₀.ne']

/-- Invariance of `riskSensitiveObjective` with respect to any two strictly positive initial
wealth levels $V_0, V_0' > 0$. -/
theorem riskSensitiveObjective_congr_initial (P : Measure Ω) {V₀ V₀' : ℝ}
    (hV₀ : 0 < V₀) (hV₀' : 0 < V₀') (ρ : ℝ) (n : ℕ) (K : Fin m → ℝ)
    (X : ℕ → Ω → Fin m → ℝ) :
    riskSensitiveObjective P V₀ ρ n K X = riskSensitiveObjective P V₀' ρ n K X := by
  rw [riskSensitiveObjective_eq_of_pos_initial P hV₀,
    riskSensitiveObjective_eq_of_pos_initial P hV₀']

/-- Second-moment reformulation of `riskSensitiveObjective` under a probability measure $P$,
strictly positive initial wealth $V_0 > 0$, and square-integrable log-return:
$$U_n^\rho(K; X) = \frac{1}{n}\,\mathbb{E}[\log\langle K, \mathcal{R}_n\rangle]
  - \frac{\rho}{2n^2}\,\mathbb{E}[(\log\langle K, \mathcal{R}_n\rangle)^2]
  + \frac{\rho}{2n^2}\left(\mathbb{E}[\log\langle K, \mathcal{R}_n\rangle]\right)^2.$$ -/
theorem riskSensitiveObjective_eq_integral_sub_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {V₀ : ℝ} (hV₀ : 0 < V₀) (ρ : ℝ) (n : ℕ) (K : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ)
    (hLp : MemLp (fun ω ↦ Real.log (K ⬝ᵥ compoundedReturn X n ω)) 2 P) :
    riskSensitiveObjective P V₀ ρ n K X =
      (1 / (n : ℝ)) * (∫ ω, Real.log (K ⬝ᵥ compoundedReturn X n ω) ∂P) -
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (∫ ω, (Real.log (K ⬝ᵥ compoundedReturn X n ω)) ^ 2 ∂P) +
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (∫ ω, Real.log (K ⬝ᵥ compoundedReturn X n ω) ∂P) ^ 2 := by
  rw [riskSensitiveObjective_eq_of_pos_initial P hV₀, variance_eq_sub hLp]
  change (1 / (n : ℝ)) * (∫ ω, Real.log (K ⬝ᵥ compoundedReturn X n ω) ∂P) -
    (ρ / (2 * (n : ℝ) ^ 2)) *
      ((∫ ω, (Real.log (K ⬝ᵥ compoundedReturn X n ω)) ^ 2 ∂P) -
        (∫ ω, Real.log (K ⬝ᵥ compoundedReturn X n ω) ∂P) ^ 2) = _
  ring

/-- Second-moment reformulation of `riskSensitiveObjective` for any simplex gain vector $K$ under
almost-everywhere measurable bounded stage payoffs with $X_{\min,i} > -1$. -/
theorem riskSensitiveObjective_eq_integral_sub_sq_of_bounded
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V₀ : ℝ} (hV₀ : 0 < V₀) (ρ : ℝ) {n : ℕ} {K : Fin m → ℝ} (hK : IsProbDist K)
    {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    riskSensitiveObjective P V₀ ρ n K X =
      (1 / (n : ℝ)) * (∫ ω, Real.log (K ⬝ᵥ compoundedReturn X n ω) ∂P) -
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (∫ ω, (Real.log (K ⬝ᵥ compoundedReturn X n ω)) ^ 2 ∂P) +
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (∫ ω, Real.log (K ⬝ᵥ compoundedReturn X n ω) ∂P) ^ 2 :=
  riskSensitiveObjective_eq_integral_sub_sq hV₀ ρ n K X
    (memLp_log_dotProduct_compoundedReturn hK hXm hXmin hX)

/-- At zero risk aversion ($\rho = 0$) and strictly positive initial wealth $V_0 > 0$,
`riskSensitiveObjective` reduces to $(1 / n)$ times the classical expected logarithmic growth
`ProbabilityTheory.expectedLogGrowth` of the $n$-stage compounded returns. -/
theorem riskSensitiveObjective_zero (P : Measure Ω) {V₀ : ℝ} (hV₀ : 0 < V₀) (n : ℕ)
    (K : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) :
    riskSensitiveObjective P V₀ 0 n K X =
      (1 / (n : ℝ)) * expectedLogGrowth P (fun i ω ↦ compoundedReturn X n ω i) K := by
  rw [riskSensitiveObjective_eq_of_pos_initial P hV₀, zero_div, zero_mul, sub_zero,
    expectedLogGrowth_def]
  simp_rw [portfolioLogGrowth_apply, ← dotProduct_compoundedReturn_eq_portfolioGrossReturn]

/-- At zero risk aversion ($\rho = 0$), under a finite measure $P$, strictly positive initial
wealth $V_0 > 0$, and almost everywhere measurable bounded payoffs with $X_{\min,i} > -1$, the
risk-sensitive objective $K \mapsto U_n^0(K; X)$ is concave on the unit simplex
`{K : Fin m → ℝ | IsProbDist K}`. -/
theorem concaveOn_riskSensitiveObjective_zero {P : Measure Ω} [IsFiniteMeasure P]
    {V₀ : ℝ} (hV₀ : 0 < V₀) {n : ℕ} {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    ConcaveOn ℝ {K : Fin m → ℝ | IsProbDist K}
      (fun K ↦ riskSensitiveObjective P V₀ 0 n K X) := by
  have heq : (fun K : Fin m → ℝ ↦ riskSensitiveObjective P V₀ 0 n K X) =
      (1 / (n : ℝ)) • expectedLogGrowth P (fun i ω ↦ compoundedReturn X n ω i) := by
    ext K
    simpa [Pi.smul_apply, smul_eq_mul] using riskSensitiveObjective_zero P hV₀ n K X
  rw [heq]
  refine ConcaveOn.smul (by positivity) (concaveOn_expectedLogGrowth ?_ ?_)
  · filter_upwards [ae_forall_lt_fin hX] with ω hω i
    exact compoundedReturn_pos fun k hk ↦ (hXmin i).trans_le (hω k hk i).1
  · intro K hK
    rw [integrableLogGrowth_iff]
    have hlog_eq : portfolioLogGrowth K (fun i ω ↦ compoundedReturn X n ω i) =
        fun ω ↦ Real.log (K ⬝ᵥ compoundedReturn X n ω) := by
      ext ω
      rw [portfolioLogGrowth_apply, ← dotProduct_compoundedReturn_eq_portfolioGrossReturn]
    rw [hlog_eq]
    exact integrable_log_dotProduct_compoundedReturn hK hXm hXmin hX

/-- Concavity of $K \mapsto U_n^0(K; X)$ phrased on the weight-vector range of
`Convexity.StdSimplex ℝ (Fin m)`. -/
theorem concaveOn_stdSimplex_riskSensitiveObjective_zero {P : Measure Ω} [IsFiniteMeasure P]
    {V₀ : ℝ} (hV₀ : 0 < V₀) {n : ℕ} {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    ConcaveOn ℝ (Set.range (fun s : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑s.weights))
      (fun K ↦ riskSensitiveObjective P V₀ 0 n K X) := by
  rw [← setOf_isProbDist_eq_range_weights]
  exact concaveOn_riskSensitiveObjective_zero hV₀ hXm hXmin hX

/-- A simplex feedback gain vector $K^* \in \mathcal{K}$ is globally optimal for the
risk-sensitive decision-making problem with parameters $(V_0, \rho, n, X)$ if $K^*$ lies in the
unit simplex and maximizes `riskSensitiveObjective P V₀ ρ n · X` over all $K \in \mathcal{K}$. -/
def IsRiskSensitiveOptimal (P : Measure Ω) (V₀ ρ : ℝ) (n : ℕ)
    (Kstar : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) : Prop :=
  IsProbDist Kstar ∧
    ∀ K : Fin m → ℝ, IsProbDist K →
      riskSensitiveObjective P V₀ ρ n K X ≤ riskSensitiveObjective P V₀ ρ n Kstar X

/-- Definitional unfolding of `IsRiskSensitiveOptimal`. -/
theorem isRiskSensitiveOptimal_def (P : Measure Ω) (V₀ ρ : ℝ) (n : ℕ)
    (Kstar : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) :
    IsRiskSensitiveOptimal P V₀ ρ n Kstar X =
      (IsProbDist Kstar ∧
        ∀ K : Fin m → ℝ, IsProbDist K →
          riskSensitiveObjective P V₀ ρ n K X ≤ riskSensitiveObjective P V₀ ρ n Kstar X) := rfl

/-- Characterization of `IsRiskSensitiveOptimal`. -/
@[simp, grind =]
theorem isRiskSensitiveOptimal_iff (P : Measure Ω) (V₀ ρ : ℝ) (n : ℕ)
    (Kstar : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) :
    IsRiskSensitiveOptimal P V₀ ρ n Kstar X ↔
      IsProbDist Kstar ∧
        ∀ K : Fin m → ℝ, IsProbDist K →
          riskSensitiveObjective P V₀ ρ n K X ≤ riskSensitiveObjective P V₀ ρ n Kstar X :=
  Iff.rfl

/-- Intended-domain non-vacuity witness: there exists a probability space with $m = 2$
alternatives (one riskless with payoff $0$ and one risky with payoffs in $\{-1/2, 1/2\}$),
decision horizon $n = 2$, initial wealth $V_0 = 100 > 0$, risk-aversion $\rho = 1/2 > 0$, and an
interior simplex policy $K = (1/2, 1/2)$ jointly satisfying all measurability, boundedness,
strict positivity, and $L^2$ log-return hypotheses of the risk-sensitive problem. -/
theorem exists_nontrivial_riskSensitiveProblem_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → Fin 2 → ℝ) (Xmin Xmax K : Fin 2 → ℝ),
      (∀ i, -1 < Xmin i ∧ Xmin i < 0 ∧ 0 < Xmax i ∧ Xmax i < 1) ∧
      (∀ k < 2, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P) ∧
      (∀ k < 2, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) ∧
      IsProbDist K ∧ (∀ i, 0 < K i) ∧
      MemLp (fun ω ↦ Real.log (K ⬝ᵥ compoundedReturn X 2 ω)) 2 P := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsProbabilityMeasure P := inferInstance
  let X : ℕ → Bool → Fin 2 → ℝ := fun _ b i ↦
    if i = 0 then 0 else if b then 1 / 2 else -1 / 2
  let Xmin : Fin 2 → ℝ := fun _ ↦ -1 / 2
  let Xmax : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let K : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hbounds_param : ∀ i, -1 < Xmin i ∧ Xmin i < 0 ∧ 0 < Xmax i ∧ Xmax i < 1 := by
    intro i; dsimp [Xmin, Xmax]; norm_num
  have hXm : ∀ k < 2, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P := fun _ _ _ ↦ by
    fun_prop
  have hX : ∀ k < 2, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i := by
    intro k _ i
    refine Eventually.of_forall fun ω ↦ ?_
    fin_cases i <;> cases ω <;> dsimp [X, Xmin, Xmax] <;> norm_num
  have hK : IsProbDist K := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by dsimp [K]; norm_num, ?_⟩
    simp [K]
  refine ⟨Bool, inferInstance, P, hP, X, Xmin, Xmax, K, hbounds_param, hXm, hX, hK,
    fun i ↦ by dsimp [K]; norm_num,
    memLp_log_dotProduct_compoundedReturn hK hXm (fun i ↦ (hbounds_param i).1) hX⟩

end RiskSensitiveObjective

end Papers.arxiv_2404_13371
